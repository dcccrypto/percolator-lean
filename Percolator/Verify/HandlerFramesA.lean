/-
  Percolator.Verify.HandlerFramesA
  Unified `Spec.ChainStepSummary` proofs for **Ops `0, 2, 4, 5, 6, 7, 8, 9`**
  (`InitDex`, `CreateMarket`, `UpdateOracle`, `InitPortfolio`,
   `DepositCollateral`, `WithdrawCollateral`, `DepositInsurance`, `WithdrawInsurance`)
  directly on compiled `Percolator.Program.handle*` + `commitTx` using `LeanSVM.Verify`
  (`CommitLift`, `InputCpiSpecs`, `SplTokenSpecs`, `SharePool`, `DoStep`, `MathSpecs`)
  and `Percolator.Verify.KernelSpecs`.

  Updated for the 100%-trade-fees-to-rewards ABI (`MktOff.size = 360`, `MktOff.rewardBps`
  deleted, `rewardAccrued = 304`, `rewardRecipient = 312`, `fundingCfg = 344`,
  `premiumEwma = 352`, 3-arg `checkFundingCfg`, 81/113/121 B `CreateMarket`).

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 warnings, 0 `maxHeartbeats`/`maxRecDepth` bumps,
  0 `bv_decide`, 0 `native_decide`, 0 `UserSecurity.*` references.
-/
import Percolator.Verify.KernelSpecs

namespace Percolator.Verify.HandlerFramesA

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SharePool
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Input
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Percolator.Verify.KernelSpecs

/-! ===========================================================================
    SECTION 1: SHARED `serializeTx` / `commitTx` FRAME & HELPER INFRASTRUCTURE
    =========================================================================== -/

private theorem ptr_add {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64)
    (hc : c.toNat = n := by rfl) : (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

private theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 4 x → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hNW fun x hx =>
    h x ⟨hx.1, by have : (4 : UInt64).toNat = 4 := rfl; have := hx.2; omega⟩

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
      s.readU32 (AccountView.dataPtr acc + 0) = 0 ∧ s' = s := by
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
  unfold Program.checkSysProg accKey; rw [bind_ok_iff]
  simp only [prog_pubkeyIsZero_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h0, rfl⟩; exact ⟨of_decide_eq_true h0, rfl⟩
  · rintro ⟨h0, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h0, rfl⟩

private theorem pureM_prog_checkFreshAccount (acc : AccountView) (progId exactLen : UInt64) :
    PureM (Program.checkFreshAccount acc progId exactLen) :=
  fun _ _ _ h => ((prog_checkFreshAccount_ok_iff _ _ _ _ _).mp h).2.2.2.2

private theorem pureM_prog_checkSysProg (sysProg : AccountView) :
    PureM (Program.checkSysProg sysProg) :=
  fun _ _ _ h => ((prog_checkSysProg_ok_iff _ _ _).mp h).2

private theorem writeU64_zero_byte (st : SvmState) (p : UInt64) (i : Nat) (hi : i < 8)
    (hp : p.toNat + 8 ≤ 2 ^ 64) : (st.writeU64 p 0).mem (p + UInt64.ofNat i) = 0 := by
  have hNe : ∀ a b : UInt64, a.toNat ≠ b.toNat → (a == b) = false :=
    fun a b h => beq_false_of_ne (fun e => h (congrArg UInt64.toNat e))
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8; dsimp only
  simp only [u64_add_assoc, show (2 : UInt64) + 1 = 3 from rfl, show (4 : UInt64) + 1 = 5 from rfl,
    show (4 : UInt64) + 2 = 6 from rfl, show (6 : UInt64) + 1 = 7 from rfl]
  have h1 := ptr_add (b := p) 1 1 (by omega); have h2 := ptr_add (b := p) 2 2 (by omega)
  have h3 := ptr_add (b := p) 3 3 (by omega); have h4 := ptr_add (b := p) 4 4 (by omega)
  have h5 := ptr_add (b := p) 5 5 (by omega); have h6 := ptr_add (b := p) 6 6 (by omega)
  have h7 := ptr_add (b := p) 7 7 (by omega)
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hNe p (p+7) (by omega), hNe p (p+6) (by omega), hNe p (p+5) (by omega),
        hNe p (p+4) (by omega), hNe p (p+3) (by omega), hNe p (p+2) (by omega), hNe p (p+1) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 1 = 1 from rfl, hNe (p+1) (p+7) (by omega), hNe (p+1) (p+6) (by omega), hNe (p+1) (p+5) (by omega),
        hNe (p+1) (p+4) (by omega), hNe (p+1) (p+3) (by omega), hNe (p+1) (p+2) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 2 = 2 from rfl, hNe (p+2) (p+7) (by omega), hNe (p+2) (p+6) (by omega), hNe (p+2) (p+5) (by omega),
        hNe (p+2) (p+4) (by omega), hNe (p+2) (p+3) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 3 = 3 from rfl, hNe (p+3) (p+7) (by omega), hNe (p+3) (p+6) (by omega), hNe (p+3) (p+5) (by omega),
        hNe (p+3) (p+4) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 4 = 4 from rfl, hNe (p+4) (p+7) (by omega), hNe (p+4) (p+6) (by omega), hNe (p+4) (p+5) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 5 = 5 from rfl, hNe (p+5) (p+7) (by omega), hNe (p+5) (p+6) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 6 = 6 from rfl, hNe (p+6) (p+7) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 7 = 7 from rfl, beq_self_eq_true]; rfl

private theorem zeroWordsLoop_zero_bytes (base off nWords : UInt64)
    (hNW : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hOffNW : off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (s s' : SvmState) (hok : Program.zeroWordsLoop base off nWords s = .ok () s') :
    ∀ x : UInt64, inSpanNat (base + off) (nWords.toNat * 8) x → s'.mem x = 0 := by
  suffices ∀ (k : Nat) (o nw : UInt64), nw.toNat = k →
      (base + o).toNat + nw.toNat * 8 ≤ 2 ^ 64 → o.toNat + nw.toNat * 8 < 2 ^ 64 →
      ∀ st st', Program.zeroWordsLoop base o nw st = .ok () st' →
      ∀ x : UInt64, inSpanNat (base + o) (nw.toNat * 8) x → st'.mem x = 0 from
    this nWords.toNat off nWords rfl hNW hOffNW s s' hok
  intro k; induction k with
  | zero => intro o nw hnw _ _ _ _ _ x hx; rw [hnw] at hx; unfold inSpanNat at hx; omega
  | succ k' ih =>
    intro o nw hnw hNW' hOffNW' st st' hok' x hx
    have hne : (nw == 0) = false := beq_false_of_ne (fun h => by rw [h] at hnw; cases hnw)
    unfold Program.zeroWordsLoop at hok'; simp only [hne] at hok'
    rcases (bind_ok_iff _ _ _ _ _).mp hok' with ⟨⟨⟩, s1, hst, hrec⟩
    rw [storeU64_ok_iff] at hst; subst s1
    have hnw1 : (nw - 1).toNat = k' := by
      rw [u64_sub_toNat_noWrap (by change 1 ≤ nw.toNat; omega)]; change nw.toNat - 1 = k'; omega
    have ho8 : (o + 8).toNat = o.toNat + 8 := ptr_add 8 8 (by omega)
    by_cases hFirst : x.toNat < (base + o).toNat + 8
    · have hOut : st'.mem x = (st.writeU64 (base + o) 0).mem x := by
        cases k' with
        | zero =>
          have h0' : (nw - 1 == 0) = true := beq_iff_eq.mpr (UInt64.toNat_inj.mp hnw1)
          unfold Program.zeroWordsLoop at hrec; simp only [h0', ↓reduceDIte, pure_ok_iff] at hrec; rw [hrec.2]
        | succ k'' =>
          have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
            rw [show base + (o + 8) = base + o + 8 from (u64_add_assoc base o 8).symm, ptr_add 8 8 (by omega)]
          exact zeroWordsLoop_writesWithin base (o + 8) (nw - 1) (by omega) (by omega)
            (st.writeU64 (base + o) 0) () st' hrec x (by unfold inSpanNat; omega)
      rw [hOut]
      have hOff : x = (base + o) + UInt64.ofNat (x.toNat - (base + o).toNat) :=
        UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (by unfold inSpanNat at hx; omega)]; unfold inSpanNat at hx; omega)
      rw [hOff]; exact writeU64_zero_byte st (base + o) _ (by unfold inSpanNat at hx; omega) (by omega)
    · have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
        unfold inSpanNat at hx
        rw [show base + (o + 8) = base + o + 8 from (u64_add_assoc base o 8).symm,
            ptr_add 8 8 (by have := x.toNat_lt; omega)]
      exact ih (o + 8) (nw - 1) hnw1 (by omega) (by omega) _ _ hrec x ⟨by omega, by unfold inSpanNat at hx; omega⟩

private theorem pubkeyCopy_ok_spec (dst src : Ptr) (s s' : SvmState)
    (hDstNW : dst.toNat + 32 ≤ 2 ^ 64) (hSrcNW : src.toNat + 32 ≤ 2 ^ 64)
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    s'.slot = s.slot ∧
    (spansDisjoint dst 32 src 32 → readPubkey s' dst = readPubkey s src) ∧
    (∀ x : UInt64, ¬ inSpanNat dst 32 x → s'.mem x = s.mem x) := by
  unfold pubkeyCopy at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, _, hl0, k0⟩; rcases (rawLoadU64_ok_iff ..).mp hl0 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, hs1, k1⟩; rw [rawStoreU64_ok_iff] at hs1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, _, hl1, k2⟩; rcases (rawLoadU64_ok_iff ..).mp hl1 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, s2, hs2, k3⟩; rw [rawStoreU64_ok_iff] at hs2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, _, hl2, k4⟩; rcases (rawLoadU64_ok_iff ..).mp hl2 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s3, hs3, k5⟩; rw [rawStoreU64_ok_iff] at hs3
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, _, hl3, k6⟩; rcases (rawLoadU64_ok_iff ..).mp hl3 with ⟨rfl, rfl⟩
  rw [rawStoreU64_ok_iff] at k6
  subst k6; subst hs3; subst hs2; subst hs1
  have hd8 := ptr_add (b := dst) 8 8 (by omega); have hd16 := ptr_add (b := dst) 16 16 (by omega); have hd24 := ptr_add (b := dst) 24 24 (by omega)
  have hs8 := ptr_add (b := src) 8 8 (by omega); have hs16 := ptr_add (b := src) 16 16 (by omega); have hs24 := ptr_add (b := src) 24 24 (by omega)
  have hRD : ∀ (a : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → (a.writeU64 p v).readU64 q = a.readU64 q :=
    fun a p q v hp hq hd => readU64_writeU64_disjoint_span a p q v hp hq (by unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; exact hd)
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun hDisj => ?_, fun x hx => ?_⟩
  · unfold spansDisjoint at hDisj; have : (32 : UInt64).toNat = 32 := rfl
    unfold readPubkey; congr 1
    · rw [hRD _ _ _ _ (by omega) (by omega) (by omega), hRD _ _ _ _ (by omega) (by omega) (by omega),
          hRD _ _ _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
    · rw [hRD _ _ _ _ (by omega) (by omega) (by omega), hRD _ _ _ _ (by omega) (by omega) (by omega),
          SvmState.readU64_writeU64_same, hRD _ _ _ _ (by omega) (by omega) (by omega)]
    · rw [hRD _ _ _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same,
          hRD _ _ _ _ (by omega) (by omega) (by omega), hRD _ _ _ _ (by omega) (by omega) (by omega)]
    · rw [SvmState.readU64_writeU64_same, hRD _ _ _ _ (by omega) (by omega) (by omega),
          hRD _ _ _ _ (by omega) (by omega) (by omega), hRD _ _ _ _ (by omega) (by omega) (by omega)]
  · unfold inSpanNat at hx
    have hO : ∀ (a : SvmState) (p v : UInt64), p.toNat + 8 ≤ 2 ^ 64 → (x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) →
        (a.writeU64 p v).mem x = a.mem x := fun a p v hp hxo =>
      mem_writeU64_outside_span a p x v hp (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
    rw [hO _ _ _ (by omega) (by omega), hO _ _ _ (by omega) (by omega), hO _ _ _ (by omega) (by omega), hO _ _ _ (by omega) (by omega)]

private theorem zeroWordsLoop_preserves_meta (base off nWords : UInt64) (s s' : SvmState)
    (hok : Program.zeroWordsLoop base off nWords s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    s'.slot = s.slot := by
  suffices ∀ (k : Nat) (o nw : UInt64), nw.toNat = k →
      ∀ st st', Program.zeroWordsLoop base o nw st = .ok () st' →
      st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧
      st'.callerProgramId = st.callerProgramId ∧ st'.txDataAllocated = st.txDataAllocated ∧
      st'.slot = st.slot from this nWords.toNat off nWords rfl s s' hok
  intro k; induction k with
  | zero =>
    intro o nw hnw st st' h
    have hz : (nw == 0) = true := beq_iff_eq.mpr (UInt64.toNat_inj.mp hnw)
    unfold Program.zeroWordsLoop at h; simp only [hz, ↓reduceDIte, pure_ok_iff] at h
    rw [h.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ k' ih =>
    intro o nw hnw st st' h
    have hne : (nw == 0) = false := beq_false_of_ne (fun h0 => by rw [h0] at hnw; cases hnw)
    unfold Program.zeroWordsLoop at h; simp only [hne] at h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, s1, hst, hrec⟩; rw [storeU64_ok_iff] at hst; subst s1
    have hnw1 : (nw - 1).toNat = k' := by
      rw [u64_sub_toNat_noWrap (by change 1 ≤ nw.toNat; omega)]; change nw.toNat - 1 = k'; omega
    exact ih (o + 8) (nw - 1) hnw1 (st.writeU64 (base + o) 0) st' hrec

private theorem w64_meta {s s' : SvmState} {p v : UInt64} (h : s' = s.writeU64 p v) :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem w32_meta {s s' : SvmState} {p : UInt64} {v : UInt32} (h : s' = s.writeU32 p v) :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem w8_meta {s s' : SvmState} {p : UInt64} {v : UInt8} (h : s' = s.writeU8 p v) :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem w64_mem_out {s s' : SvmState} {p v : UInt64} (x : UInt64) (h : s' = s.writeU64 p v)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hx : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) : s'.mem x = s.mem x := by
  subst h; exact mem_writeU64_outside_span s p x v hp (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)

private theorem w32_mem_out {s s' : SvmState} {p : UInt64} {v : UInt32} (x : UInt64) (h : s' = s.writeU32 p v)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hx : x.toNat < p.toNat ∨ p.toNat + 4 ≤ x.toNat) : s'.mem x = s.mem x := by
  subst h; exact mem_writeU32_outside s p x v hp (by unfold inSpan; have : (4 : UInt64).toNat = 4 := rfl; omega)

private theorem w8_mem_out {s s' : SvmState} {p : UInt64} {v : UInt8} (x : UInt64) (h : s' = s.writeU8 p v)
    (hx : x.toNat ≠ p.toNat) : s'.mem x = s.mem x := by
  subst h; exact mem_writeU8_ne s p x v (fun he => hx (congrArg UInt64.toNat he))

private theorem w64_mem_out_off {s s' : SvmState} {base c v : UInt64} {len : Nat} (x : UInt64)
    (h : s' = s.writeU64 (base + c) v) (hNW : base.toNat + len ≤ 2 ^ 64) (hFit : c.toNat + 8 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have hc := u64_add_toNat_noWrap (a := base) (b := c) (by omega)
  exact w64_mem_out x h (by omega) (by omega)

private theorem w32_mem_out_off {s s' : SvmState} {base c : UInt64} {v : UInt32} {len : Nat} (x : UInt64)
    (h : s' = s.writeU32 (base + c) v) (hNW : base.toNat + len ≤ 2 ^ 64) (hFit : c.toNat + 4 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have hc := u64_add_toNat_noWrap (a := base) (b := c) (by omega)
  exact w32_mem_out x h (by omega) (by omega)

private theorem w8_mem_out_off {s s' : SvmState} {base c : UInt64} {v : UInt8} {len : Nat} (x : UInt64)
    (h : s' = s.writeU8 (base + c) v) (hNW : base.toNat + len ≤ 2 ^ 64) (hFit : c.toNat + 1 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have hc := u64_add_toNat_noWrap (a := base) (b := c) (by omega)
  exact w8_mem_out x h (by omega)

private theorem not_inSpanNat_of_bounds {p x : UInt64} {n lo hi : Nat}
    (h1 : lo ≤ p.toNat) (h2 : p.toNat + n ≤ hi) (hx : x.toNat < lo ∨ hi ≤ x.toNat) :
    ¬ inSpanNat p n x := by
  intro h; unfold inSpanNat at h; omega

private theorem ite_pure_ok_iff {c : Prop} [Decidable c] {m : SolanaM Unit} {s s1 : SvmState} :
    (if c then m else pure ()) s = .ok () s1 ↔ (c ∧ m s = .ok () s1) ∨ (¬ c ∧ s1 = s) :=
  do_when_ok_iff c m () s s1

private theorem do_if_then2_jp_ok {c : Prop} [Decidable c] {m1 m2 : SolanaM Unit} {jp : Unit → SolanaM Unit}
    {s s' : SvmState}
    (h : (if c then (do m1; let __r ← m2; jp __r) else jp ()) s = .ok () s') :
    ∃ s1, (if c then (do m1; m2) else pure ()) s = .ok () s1 ∧ jp () s1 = .ok () s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, s1, h1, h2⟩
    rcases (bind_ok_iff _ _ _ _ _).mp h2 with ⟨⟨⟩, s2, h2a, h2b⟩
    exact ⟨s2, (bind_ok_iff _ _ _ _ _).mpr ⟨(), s1, h1, h2a⟩, h2b⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

private theorem serializeTx_stackSp (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) :
    (serializeTx c metas signers ix progId).stackSp = STACK_MEM_HI := rfl

/-! #### 1.1 `dirtyWithNew`, Untouched-Account Lift, & Unified `mkEmptyEventsSummary` -/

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
  have hNW : p.toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr]; exact hI.2.1
  have hP40 := ptr_add (b := p) 40 40 (by omega)
  have hInJ : inSlotFull p (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    rw [hOr]; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hP40] at hx; omega
  apply hMem x (by unfold inSpanNat at hx; rw [hP40] at hx; have hL : ACC_MEM_LO.toNat ≤ p.toNat := hI.1; omega)
  intro i hi hndi hDirtyI
  exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj
    (fun hEq => by subst hEq; exact hNotDirty (hkj ▸ hDirtyI)) hndi hnd hInJ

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
  cases hC : c.accts k with
  | some a => exact commitTx_unchanged_of_not_dirty_some c metas signers ix progId sPost DirtyKeys hB hMem (fun h => hClean (Or.inl h)) hC
  | none =>
    have hRO : metaIsWritable metas k = false := by
      cases hw : metaIsWritable metas k with | false => rfl | true => exact absurd (Or.inr ⟨hC, hw⟩) hClean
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
    have hSz0 := commitTx_none_implies_dataLen_zero_of_header_preserved c metas signers ix progId sPost hB hC hPost
      fun j hj hkj hnd x hx => by
        have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
        have hP80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hI.2.1; omega)
        have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
          unfold inSpan at hx; unfold inSlotFull inSpanNat; rw [hP80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega
        apply hMem x (by unfold inSlotFull inSpanNat at hInJ; have := hI.1; omega)
        intro i hi hndi hDirtyI
        exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj
          (fun hEq => by subst hEq; exact hNotDirty (hkj ▸ hDirtyI)) hndi hnd hInJ
    omega

/-- **Unified `ChainStepSummary` Builder (`mkEmptyEventsSummary`)** for the 100%-rewards ABI:
    reduces ALL `ChainStepSummary` + market-lifecycle obligations strictly to `DirtyKeys`. -/
private theorem mkEmptyEventsSummary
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
    (hDexCons : ChainDexConserved df c → ChainDexConserved df (commitTx c metas signers sPost))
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
      ChainReceiptsBounded df mKey c →
      c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDex a1 = df.dexKey → 0 < (acctMktTotalInsShares a1).toNat →
      (acctMktInsurance a1).toNat * (acctMktTotalInsShares a2).toNat ≤
        (acctMktInsurance a2).toNat * (acctMktTotalInsShares a1).toNat)
    (hNoBk : ∀ mKey a1 a2, DirtyKeys mKey →
      c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      ChainMktNoBankruptcyNoAdl df.percProgId a1 → ChainMktAdlProRataInv df.percProgId a1 →
      ChainMktNoBankruptcyNoAdl df.percProgId a2)
    (hAdlPr : ∀ mKey a1 a2, DirtyKeys mKey →
      c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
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
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) :=
  ⟨{
    dexConservedPres := hDexCons
    receiptsBoundedPres := hRecPres
    dirtyKeys := dirtyWithNew c metas DirtyKeys
    untouchedPres := fun _ hClean =>
      commitTx_eq_of_not_dirtyWithNew c metas signers ix df.percProgId sPost DirtyKeys hB hMem hClean
    dexBirthFrozen := fun a1 a2 h1 h2 hLive => by
      by_cases hd : DirtyKeys df.dexKey
      · exact hDexFrz hd a1 a2 h1 h2 hLive
      · rw [commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1] at h2
        cases h2; exact ⟨hLive, fun _ _ => rfl⟩
    mktBirthFrozen := fun mKey a1 a2 h1 h2 hL1 hL2 => by
      by_cases hd : DirtyKeys mKey
      · exact hMktFrz mKey a1 a2 hd h1 h2 hL1 hL2
      · rw [commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1] at h2
        cases h2; exact fun _ _ => rfl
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
    insNavMonotone := fun mKey a1 a2 hRec h1 h2 hL1 hL2 hDex hPos => by
      by_cases hd : DirtyKeys mKey
      · exact hInsNav mKey a1 a2 hd hRec h1 h2 hL1 hL2 hDex hPos
      · rw [commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1] at h2
        cases h2; exact Nat.le_refl _
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hNoBk1 hAdl1 => by
      by_cases hd : DirtyKeys mKey
      · exact hNoBk mKey a1 a2 hd h1 h2 hNoBk1 hAdl1
      · rw [commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1] at h2
        cases h2; exact hNoBk1
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 hNoBk1 hAdl1 => by
      by_cases hd : DirtyKeys mKey
      · exact hAdlPr mKey a1 a2 hd h1 h2 hNoBk1 hAdl1
      · rw [commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1] at h2
        cases h2; exact hAdl1
    mktValueConserved := fun mKey a1 a2 h1 h2 hL1 hL2 hDex _ _ => by
      by_cases hd : DirtyKeys mKey
      · exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, hMktVal mKey a1 a2 hd h1 h2 hL1 hL2 hDex⟩
      · rw [commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1] at h2
        cases h2; exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
    pflBoundedEvent := fun u pKey hOk => by
      by_cases hd : DirtyKeys pKey
      · exact hPflEv u pKey hd hOk
      · rcases hOk with ⟨a1, h1, hLive, hDex, hOwn⟩
        exact ⟨.noop, ⟨a1, a1, h1,
          commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1,
          hLive, hLive, hDex, hOwn, rfl, rfl, allLegsBytesEq_refl a1⟩⟩
  }, rfl, rfl,
    fun m a1 h1 hL1 => by
      by_cases hd : DirtyKeys m
      · obtain ⟨a2, h2, hLC, _⟩ := hMktLife m a1 hd h1 hL1; exact ⟨a2, h2, hLC⟩
      · exact ⟨a1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1, Or.inl hL1⟩,
    fun m a1 a2 h1 h2 hL1 hL2 hD1 hD2 => by
      by_cases hd : DirtyKeys m
      · obtain ⟨a2', h2', _, hDef⟩ := hMktLife m a1 hd h1 hL1; rw [h2'] at h2; cases h2; exact hD2 (hDef hL2 hD1)
      · rw [commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1] at h2
        cases h2; exact hD2 hD1,
    fun m a2 hNone h2 hL2 => by
      by_cases hd : DirtyKeys m
      · exact hNoNoneMkt m a2 hd hNone h2 hL2
      · have h1 := commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h2 (by rw [hL2.2.1]; decide)
        rw [hNone] at h1; cases h1⟩

/-- One-line `SharePool`-backed `ChainAllReceiptsBounded` preservation when no dirty key is a
    live `InsReceipt` post-tx nor a live/closed `Market` pre- or post-tx (Ops `0, 5, 6, 7`). -/
private theorem receiptsBounded_of_dirty_no_ins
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
    (hNoDirtyIns : ∀ rKey a2, DirtyKeys rKey → (commitTx c metas signers sPost).accts rKey = some a2 →
      ¬ isLiveInsAcct df.percProgId a2)
    (hNoDirtyMktPre : ∀ mKey a1, DirtyKeys mKey → c.accts mKey = some a1 →
      ¬ (isLiveMktAcct df.percProgId a1 ∨ isClosedAcct df.percProgId a1))
    (hNoDirtyMktPost : ∀ mKey a2, DirtyKeys mKey → (commitTx c metas signers sPost).accts mKey = some a2 →
      ¬ isLiveMktAcct df.percProgId a2)
    (hAll : ChainAllReceiptsBounded df c) :
    ChainAllReceiptsBounded df (commitTx c metas signers sPost) := fun mKey =>
  receiptPoolBounded_of_pool_shares_mono (hAll mKey)
    (fun rKey r2 hr2 hRec =>
      commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
        (fun hd => hNoDirtyIns rKey r2 hd hr2 hRec.1) hr2 (by rw [hRec.1.2.1]; decide))
    (fun m2 hm2 hLiveM2 =>
      ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
        (fun hd => hNoDirtyMktPost mKey m2 hd hm2 hLiveM2) hm2 (by rw [hLiveM2.2.1]; decide), hLiveM2, Nat.le_refl _⟩)
    (fun m1 hm1 hLC1 =>
      ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
        (fun hd => hNoDirtyMktPre mKey m1 hd hm1 hLC1) hm1, hLC1⟩)

/-! #### 1.2 `serializeTx` Non-Dup Slot Geometry & Checked Account Bridges -/

private theorem slot_exists_some_of_size_pos
    {c : Chain} {k : Pubkey} (hPos : 0 < (c.acctOrEmpty k).data.size) :
    ∃ a : ChainAcct, c.accts k = some a ∧ c.acctOrEmpty k = a := by
  cases h : c.accts k with
  | none => exfalso; unfold Chain.acctOrEmpty at hPos; rw [h] at hPos; exact Nat.lt_irrefl 0 hPos
  | some a => exact ⟨a, rfl, by unfold Chain.acctOrEmpty; rw [h]⟩

private theorem slot_nonDup_data_spanValid
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {len : UInt64} (hSz : (c.acctOrEmpty (metas[i]'hi).key).data.size = len.toNat) :
    SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) len := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact ⟨by have := hI.1; omega, by have := hI.2.1; rw [hSz] at this; omega⟩

private theorem slot_data_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {n : Nat} (hn : n ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (x : UInt64) (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) n x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega

private theorem slot_data_span_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (x : UInt64) (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + off) w x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  have hOff := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) (b := off) (by have := hI.2.1; omega)
  unfold inSpan at hx; unfold inSlotFull inSpanNat; omega

private theorem slot_lamports_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (x : UInt64) (hx : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accLamportsOffset) 8 x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have h72 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) ABI.accLamportsOffset 72 (by have := hI.2.1; omega)
  unfold inSpan at hx; unfold inSlotFull inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega

private theorem slot_owner_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (x : UInt64) (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 40) 32 x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 40 40 (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega

private theorem slot_dataLen_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (x : UInt64) (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 80) 8 x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 80 80 (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega

private theorem slot_realloc_data_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (n : Nat) (hn : n ≤ ABI.maxPermittedDataIncrease.toNat)
    (x : UInt64) (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) n x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega

private theorem slot_checked_live4
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {exactLen : UInt64} {magic : UInt32} (hLenGe4 : 4 ≤ exactLen.toNat)
    (hChk : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
        exactLen magic (serializeTx c metas signers ix progId) = .ok () (serializeTx c metas signers ix progId)) :
    ∃ a : ChainAcct, c.accts (metas[i]'hi).key = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ acctMagic a = magic := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp hChk with ⟨hOwn, hLen, hMag, _⟩
  have hPid := serializeTx_progId_eq c metas signers ix progId hB
  have hLt := hB.2.1 (metas[i]'hi) (List.getElem_mem hi)
  have hSz : (c.acctOrEmpty (metas[i]'hi).key).data.size = exactLen.toNat := by
    have h1 := congrArg UInt64.toNat (hI.2.2.2.2.2.2.1.symm.trans hLen)
    have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  obtain ⟨a, ha, hOr⟩ := slot_exists_some_of_size_pos (k := (metas[i]'hi).key) (by rw [hSz]; omega)
  have hR0 := serializeTx_slot_readU32 c metas signers ix progId hB hi hnd 0 (by omega)
  rw [hOr] at hR0; rw [show UInt64.ofNat 0 = 0 from rfl] at hR0
  refine ⟨a, ha, ?_, by rw [← hOr]; exact hSz, ?_⟩
  · rw [← hOr, ← hI.2.2.2.2.1]; unfold accOwner at hOwn; exact hOwn.trans hPid
  · unfold acctMagic; rw [← hR0, hMag]

private theorem slot_checked_fresh4
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {exactLen : UInt64} (hLenGe4 : 4 ≤ exactLen.toNat)
    (hChk : Program.checkFreshAccount (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
        exactLen (serializeTx c metas signers ix progId) = .ok () (serializeTx c metas signers ix progId)) :
    metaIsWritable metas (metas[i]'hi).key = true ∧
    ∃ a : ChainAcct, c.accts (metas[i]'hi).key = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ acctMagic a = 0 := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  rcases (prog_checkFreshAccount_ok_iff _ _ _ _ _).mp hChk with ⟨hW, hOwn, hLen, hMag, _⟩
  have hPid := serializeTx_progId_eq c metas signers ix progId hB
  have hLt := hB.2.1 (metas[i]'hi) (List.getElem_mem hi)
  have hSz : (c.acctOrEmpty (metas[i]'hi).key).data.size = exactLen.toNat := by
    have h1 := congrArg UInt64.toNat (hI.2.2.2.2.2.2.1.symm.trans hLen)
    have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  obtain ⟨a, ha, hOr⟩ := slot_exists_some_of_size_pos (k := (metas[i]'hi).key) (by rw [hSz]; omega)
  have hR0 := serializeTx_slot_readU32 c metas signers ix progId hB hi hnd 0 (by omega)
  rw [hOr] at hR0; rw [show UInt64.ofNat 0 = 0 from rfl] at hR0
  refine ⟨metaIsWritable_of_slot_writable c metas signers ix progId hB hi hnd hW,
    a, ha, ?_, by rw [← hOr]; exact hSz, ?_⟩
  · rw [← hOr, ← hI.2.2.2.2.1]; unfold accOwner at hOwn; exact hOwn.trans hPid
  · unfold acctMagic; rw [← hR0, hMag]

private theorem slot_byte_eq_of_mem_agree
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {k : Pubkey} {a aPost : ChainAcct} {j : Nat}
    (hB : AgaveTxBounds c metas signers ix) (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hOld : c.accts k = some a)
    (hPostByte : ∀ i : Nat, i < a.data.size →
      byteArrayRead aPost.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    {i : Nat} (hi : i < a.data.size)
    (hMemEq : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) =
      (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i)) :
    byteArrayRead aPost.data i = byteArrayRead a.data i := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hPre := serializeTx_slot_readU8 c metas signers ix progId hB hj hnd i (by rw [hOr]; exact hi)
  rw [hOr] at hPre; rw [hPostByte i hi, hMemEq]; exact hPre

private theorem readU64_zero_of_zero_bytes {s : SvmState} {p : Ptr}
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hz : ∀ x : UInt64, inSpanNat p 8 x → s.mem x = 0) :
    s.readU64 p = 0 := by
  have hE : s.readU64 p = SvmState.empty.readU64 p := readU64_eq_of_mem_agree hp (fun x hx => hz x hx)
  rw [hE]; simp only [SvmState.readU64, SvmState.readU32, SvmState.empty]; decide

private theorem not_live_of_magic0 (progId : Pubkey) {a : ChainAcct} (h : acctMagic a = 0) :
    ¬ isLiveDexAcct progId a ∧ ¬ isLiveMktAcct progId a ∧
    ¬ isLivePflAcct progId a ∧ ¬ isLiveInsAcct progId a ∧ ¬ isClosedAcct progId a :=
  ⟨fun hL => absurd (h.symm.trans hL.2.2) (by decide),
   fun hL => absurd (h.symm.trans hL.2.2) (by decide),
   fun hL => absurd (h.symm.trans hL.2.2) (by decide),
   fun hL => absurd (h.symm.trans hL.2.2) (by decide),
   fun hL => absurd (h.symm.trans hL.2.2) (by decide)⟩

private theorem not_live_of_size0 (progId : Pubkey) {a : ChainAcct} (h : a.data.size = 0) :
    ¬ isLiveDexAcct progId a ∧ ¬ isLiveMktAcct progId a ∧
    ¬ isLivePflAcct progId a ∧ ¬ isLiveInsAcct progId a ∧
    ¬ isClosedAcct progId a ∧ ¬ a.isInitSplTokenV1 :=
  ⟨fun hD => by have := hD.2.1; rw [h] at this; exact absurd this (by decide),
   fun hM => by have := hM.2.1; rw [h] at this; exact absurd this (by decide),
   fun hP => by have := hP.2.1; rw [h] at this; exact absurd this (by decide),
   fun hI => by have := hI.2.1; rw [h] at this; exact absurd this (by decide),
   fun hC => by have := hC.2.1; rw [h] at this; exact absurd this (by decide),
   fun hS => by have := hS.2.1; rw [h] at this; exact absurd this (by decide)⟩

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
    (hDL : (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165) :
    (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hEq : UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := hI.2.2.2.2.2.2.1.symm.trans hDL
  have hLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have h1 := congrArg UInt64.toNat hEq
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1; exact h1

private theorem slot_hdr_agree_of_memOut
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hHdr : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 40) 48 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 40) 32 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
    (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 80) 8 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 40 40 (by have := hI.2.1; omega)
  have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 80 80 (by have := hI.2.1; omega)
  exact ⟨fun x hx => hHdr x (by unfold inSpanNat at hx ⊢; omega),
         fun x hx => hHdr x (by unfold inSpanNat at hx ⊢; omega)⟩

/-! ===========================================================================
    SECTION 2: COMPACT CPI SPECS (`systemTransfer`, `tokenTransferChecked*`)
               (Vault-creation CPIs in Op 0 use `LeanSVM.Verify.SplTokenSpecs`!)
    =========================================================================== -/

private theorem memReadBytes_eq_of_mem_eq (m1 m2 : UInt64 → UInt8) (p : UInt64) (n : Nat)
    (hNW : p.toNat + n ≤ 2 ^ 64) (h : ∀ x : UInt64, inSpanNat p n x → m1 x = m2 x) :
    memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold memReadBytes
    have h0 : m1 p = m2 p := h p ⟨Nat.le_refl _, by omega⟩
    cases k with
    | zero => simp [memReadBytes, h0]
    | succ k' =>
      have h1 := ptr_add (b := p) 1 1 (by omega)
      rw [h0, ih (p + 1) (by omega) (fun x hx => h x (by unfold inSpanNat at hx ⊢; omega))]

private theorem memReadBytes_add (mem : UInt64 → UInt8) (p : UInt64) :
    ∀ n m : Nat, memReadBytes mem p (n + m) = memReadBytes mem p n ++ memReadBytes mem (p + UInt64.ofNat n) m
  | 0, m => by simp [memReadBytes]
  | n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [memReadBytes, List.cons_append, memReadBytes_add mem (p + 1) n m]
    congr 2; rw [u64_add_assoc]; congr 1
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega

private theorem byte_of_u32 (b0 b1 b2 b3 : UInt8) :
    let v : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    v.toUInt8 = b0 ∧ (v >>> 8).toUInt8 = b1 ∧ (v >>> 16).toUInt8 = b2 ∧ (v >>> 24).toUInt8 = b3 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 8 + i < 24 by omega, show 8 + i < 32 by omega, show ¬ (8 + i < 8) by omega]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega, show 16 + i < 32 by omega,
          BitVec.getLsbD_of_ge b0.toBitVec (16 + i) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (16 + i - 8) (by omega)]
  · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega, show 24 + i < 32 by omega,
          BitVec.getLsbD_of_ge b0.toBitVec (24 + i) (by omega), BitVec.getLsbD_of_ge b1.toBitVec (24 + i - 8) (by omega),
          BitVec.getLsbD_of_ge b2.toBitVec (24 + i - 16) (by omega)]

private theorem memReadBytes_4_eq_u32 (mem : UInt64 → UInt8) (p : UInt64) :
    memReadBytes mem p 4 = u32ToLeBytes (memReadU32 mem p) := by
  have hb := byte_of_u32 (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3))
  simp only [memReadBytes, u32ToLeBytes, memReadU32, u64_add_assoc]; rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]; rfl

private theorem memReadBytes_8_eq_u64 (mem : UInt64 → UInt8) (p : UInt64) :
    memReadBytes mem p 8 = u64ToLeBytes (memReadU64 mem p) := by
  have h32 : ∀ lo hi : UInt32, (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toUInt32 = lo ∧
      ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32).toUInt32 = hi := fun lo hi =>
    ⟨UInt32.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i h => by simp [h]),
     UInt32.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i h => by simp [h, show ¬ (32 + i < 32) by omega, show 32 + i < 64 by omega])⟩
  have hs : ∀ v : UInt64,
      v.toUInt8 = v.toUInt32.toUInt8 ∧ (v >>> 8).toUInt8 = (v.toUInt32 >>> 8).toUInt8 ∧
      (v >>> 16).toUInt8 = (v.toUInt32 >>> 16).toUInt8 ∧ (v >>> 24).toUInt8 = (v.toUInt32 >>> 24).toUInt8 ∧
      (v >>> 32).toUInt8 = (v >>> 32).toUInt32.toUInt8 ∧ (v >>> 40).toUInt8 = ((v >>> 32).toUInt32 >>> 8).toUInt8 ∧
      (v >>> 48).toUInt8 = ((v >>> 32).toUInt32 >>> 16).toUInt8 ∧ (v >>> 56).toUInt8 = ((v >>> 32).toUInt32 >>> 24).toUInt8 := fun v => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
            show 32 + (8 + i) = 40 + i by omega, show 32 + (16 + i) = 48 + i by omega, show 32 + (24 + i) = 56 + i by omega])
  have hS := hs (memReadU64 mem p); have hH := h32 (memReadU32 mem p) (memReadU32 mem (p + 4))
  have hbL := byte_of_u32 (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3))
  have hbH := byte_of_u32 (mem (p + 4)) (mem (p + 5)) (mem (p + 6)) (mem (p + 7))
  simp only [memReadBytes, u64ToLeBytes, u64_add_assoc]
  rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2,
      show memReadU64 mem p = (memReadU32 mem p).toUInt64 ||| ((memReadU32 mem (p + 4)).toUInt64 <<< 32) from rfl, hH.1, hH.2]
  simp only [memReadU32, u64_add_assoc, show (4 : UInt64) + 1 = 5 from rfl,
    show (4 : UInt64) + 2 = 6 from rfl, show (4 : UInt64) + 3 = 7 from rfl] at hbL hbH ⊢
  rw [hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, hbH.1, hbH.2.1, hbH.2.2.1, hbH.2.2.2]; rfl

private theorem memReadBytes_32_eq_pubkey (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 32 = pubkeyToBytes (readPubkey s p) := by
  have h1 := memReadBytes_add s.mem p 8 24; have h2 := memReadBytes_add s.mem (p + 8) 8 16
  have h3 := memReadBytes_add s.mem (p + 16) 8 8
  simp only [show (8 : Nat) + 24 = 32 from rfl, show (8 : Nat) + 16 = 24 from rfl, show (8 : Nat) + 8 = 16 from rfl,
    show UInt64.ofNat 8 = 8 from rfl, u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl,
    show (16 : UInt64) + 8 = 24 from rfl] at h1 h2 h3
  rw [h1, h2, h3, memReadBytes_8_eq_u64, memReadBytes_8_eq_u64, memReadBytes_8_eq_u64, memReadBytes_8_eq_u64]
  simp only [pubkeyToBytes, readPubkey, memReadU64_eq_readU64, List.append_assoc]

private theorem writeMeta_slot {m : Ptr} {acc : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m acc w sg s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl

private theorem writeAccountInfo_slot {p : Ptr} {acc : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p acc s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl

private theorem writeInstruction_slot {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl

/-- General `defaultCpiHandler` SPL Token v1 `TransferChecked` (op 12) spec covering BOTH
    non-native & native wSOL AND both `delOpt = 0` & `delOpt = 1`! -/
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
      exact ⟨hOv, hS', hD', fun hDel0 x hx1 hx2 _ _ =>
        (defaultCpiHandler_splTransferChecked_delZero_frame mem mem' inv src mint dst auth rest
          hProg hLen hOp hInfos hOk hDel0 hNN (by omega) hDstDNW).2 x hx1 hx2⟩
    · rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
      have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by rw [hw0, hw1, hw2, hw3]; decide
      have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
          memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
          memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by rw [hw0, hw1, hw2, hw3]; decide
      have hLen1 : ¬ (inv.dataLen < 1) := fun h => by
        have := UInt64.lt_iff_toNat_lt.mp h; have := UInt64.le_iff_toNat_le.mp hLen
        have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
      have hLen10 : ¬ (inv.dataLen < 10) := fun h => by
        have := UInt64.lt_iff_toNat_lt.mp h; have := UInt64.le_iff_toNat_le.mp hLen; omega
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
                have hNatT : (memReadU32 mem (src.dataPtr + 109) != 0) = true := bne_iff_ne.mpr hNN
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
                    have hDstEq : dstAmt = memReadU64 mem (dst.dataPtr + 64) := by
                      show memReadU64 m1 (dst.dataPtr + 64) = _
                      have hSD8 : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 := by
                        unfold spansDisjoint at hDisjSD ⊢; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
                      rw [memReadU64_writeU64_disjoint m0 _ _ _ (by omega) hDstDNW hSD8]
                      show memReadU64 m0 (dst.dataPtr + 64) = _
                      by_cases hD : isDel = true
                      · have hm0 : m0 = (let newDel := memReadU64 mem (src.dataPtr + 121) - amt; let md := memWriteU64 mem (src.dataPtr + 121) newDel; if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md) := by simp [m0, hD]
                        rw [hm0]; dsimp only
                        have hS72 : (src.dataPtr + 72).toNat = (src.dataPtr + 64).toNat + 8 := by
                          rw [show src.dataPtr + 72 = (src.dataPtr + 64) + 8 by rw [u64_add_assoc]; rfl, ptr_add 8 8 (by omega)]
                        have hS121 : (src.dataPtr + 121).toNat = (src.dataPtr + 64).toNat + 57 := by
                          rw [show src.dataPtr + 121 = (src.dataPtr + 64) + 57 by rw [u64_add_assoc]; rfl, ptr_add 57 57 (by omega)]
                        have hDisj121 : spansDisjoint (src.dataPtr + 121) 8 (dst.dataPtr + 64) 8 := by
                          unfold spansDisjoint at hDisjSD ⊢; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
                        have hMd := memReadU64_writeU64_disjoint mem (src.dataPtr + 121) (dst.dataPtr + 64) (memReadU64 mem (src.dataPtr + 121) - amt) (by omega) hDstDNW hDisj121
                        by_cases hz : (memReadU64 mem (src.dataPtr + 121) - amt == 0) = true
                        · simp only [hz, ↓reduceIte]
                          rw [memReadU64_eq_readU64 (s := { SvmState.empty with mem := memZeroBytes _ (src.dataPtr + 72) 36 }),
                              readU64_eq_of_mem_agree (s1 := { SvmState.empty with mem := memZeroBytes _ (src.dataPtr + 72) 36 })
                              (s2 := { SvmState.empty with mem := memWriteU64 mem (src.dataPtr + 121) (memReadU64 mem (src.dataPtr + 121) - amt) }) hDstDNW
                              (fun x hx => memZeroBytes_outside _ _ x 36 (by omega) (by unfold inSpanNat at hx ⊢; unfold spansDisjoint at hDisjSD; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))]
                          exact hMd
                        · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact hMd
                      · simp [m0, hD]
                    have hNoOvNat : (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 := by
                      have hGe : ¬ (dstAmt + amt < dstAmt) := hOv
                      rw [hDstEq] at hGe
                      exact Classical.byContradiction fun hNotLt => by
                        have hGe2 : 2 ^ 64 ≤ (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat := Nat.le_of_not_lt hNotLt
                        have hAdd : (memReadU64 mem (dst.dataPtr + 64) + amt).toNat = (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat - 2 ^ 64 := by
                          rw [UInt64.toNat_add, Nat.mod_eq_sub_mod hGe2, Nat.mod_eq_of_lt (by have := (memReadU64 mem (dst.dataPtr + 64)).toNat_lt; have := amt.toNat_lt; omega)]
                        exact hGe (UInt64.lt_iff_toNat_lt.mpr (by rw [hAdd]; have := amt.toNat_lt; omega))
                    have hSD8 : spansDisjoint (dst.dataPtr + 64) 8 (src.dataPtr + 64) 8 := by
                      unfold spansDisjoint at hDisjSD ⊢; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
                    refine ⟨hNoOvNat, ?_, ?_, fun hDel0 x hx1 hx2 hx3 hx4 => ?_⟩
                    · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW (by omega) hDisjDL_SD,
                          memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW (by omega) hDisjSL_SD,
                          memReadU64_writeU64_disjoint m1 _ _ _ hDstDNW (by omega) hSD8, memReadU64_writeU64_same]
                    · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW hDstDNW hDisjDL_DD,
                          memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW hDstDNW hDisjSL_DD,
                          memReadU64_writeU64_same, hDstEq]
                    · have hDelF : isDel = false := by simp [isDel, hDel0]
                      rw [memWriteU64_outside _ _ x _ hDstLNW hx4, memWriteU64_outside _ _ x _ hSrcLNW hx3]
                      change memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt) x = mem x
                      rw [memWriteU64_outside _ _ x _ hDstDNW hx2]
                      change memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt) x = mem x
                      rw [memWriteU64_outside _ _ x _ (by omega) hx1]
                      change m0 x = mem x; simp [m0, hDelF]
  refine ⟨hW0, hW2, hS3, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hAuth, hAmtLe,
    hNatSpec.1, hNatSpec.2.1, hNatSpec.2.2.1, hGenFrame, fun hDel0 =>
      ⟨hAuth.resolve_right (by rw [hDel0]; decide), hNatSpec.2.2.2 hDel0⟩⟩

private def decodeOneCpiInfo (mem : UInt64 → UInt8) (p : UInt64) : CpiAccountInfo :=
  { infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
    dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24),
    ownerPtr := memReadU64 mem (p + 32), isSigner := mem (p + 48) != 0, isWritable := mem (p + 49) != 0 }

private theorem signedBySeeds_of_cpi_nonSigner {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {idx : Nat} {info : CpiAccountInfo} (hF : info.isSigner = false)
    (hS : cpiCalleeIsSigner mem inv idx info = true) :
    cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = true := by
  unfold cpiCalleeIsSigner at hS
  by_cases h0 : (inv.metasLen == 0 || inv.metasPtr == 0) = true
  · simp [h0] at hS
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, hF, Bool.false_or] at hS
    cases hm : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none => simp [hm] at hS
    | some m => simp only [hm, Bool.and_eq_true] at hS; exact hS.2

/-- Shared inner body mirror of `CPI.tokenTransferChecked` & `CPI.tokenTransferCheckedSigned`. -/
private def mirrorExecXfer (tokProg : AccountView) (accs4Ptr : Ptr) (amount : UInt64)
    (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0; let mint ← loadU64 accs4Ptr 8
  let dest ← loadU64 accs4Ptr 16; let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344; let metas := buf + 40; let infos := buf + 104; let data := buf + 328
  storeU8 data 0 12; storeU64 data 1 amount; storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0; CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0; CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source; CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest; CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

private theorem cpi_execXfer_ok
    (tokProg src mint dst auth : AccountView) (accs4Ptr amt signersPtr : UInt64) (dec : UInt8)
    (s0 sAcc sPost : SvmState)
    (hSpLo : 344 ≤ sAcc.stackSp.toNat) (hSpHi : sAcc.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : sAcc.cpiHandler = defaultCpiHandler)
    (hCaller : sAcc.callerProgramId = s0.callerProgramId) (hSlot : sAcc.slot = s0.slot)
    (hA0 : sAcc.readU64 accs4Ptr = src) (hA1 : sAcc.readU64 (accs4Ptr + 8) = mint)
    (hA2 : sAcc.readU64 (accs4Ptr + 16) = dst) (hA3 : sAcc.readU64 (accs4Ptr + 24) = auth)
    (hOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sAcc.mem x = s0.mem x)
    (hTok : accKey s0 tokProg = splTokenProgId) (hSrcNeDst : accKey s0 src ≠ accKey s0 dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 253 < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 253 < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hAuthOk : ACC_MEM_LO.toNat ≤ auth.toNat ∧ auth.toNat + 88 < 2 ^ 64)
    (hDisj : src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat)
    (hOk : mirrorExecXfer tokProg accs4Ptr amt dec signersPtr sAcc = .ok () sPost) :
    let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
    let buf := sAcc.stackSp - 344
    sPost.cpiHandler = defaultCpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
    StackStep sAcc sPost 344 ∧
    accOwner s0 src = splTokenProgId ∧ accOwner s0 dst = splTokenProgId ∧
    s0.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s0.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s0.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    (s0.mem (auth + ABI.accIsSignerOffset) ≠ 0 ∨
      ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat buf 344 x → sPrep.mem x = sAcc.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr auth) signersPtr signersLen = true) ∧
    (readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth ∨ s0.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    amt.toNat ≤ (s0.readU64 (AccountView.dataPtr src + 64)).toNat ∧
    (s0.readU64 (AccountView.dataPtr dst + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    sPost.readU64 (AccountView.dataPtr src + 64) = s0.readU64 (AccountView.dataPtr src + 64) - amt ∧
    sPost.readU64 (AccountView.dataPtr dst + 64) = s0.readU64 (AccountView.dataPtr dst + 64) + amt ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x → ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      sPost.mem x = s0.mem x) ∧
    (s0.readU32 (AccountView.dataPtr src + 72) = 0 →
      readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr src + 64) 8 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
        ¬ inSpan (src + ABI.accLamportsOffset) 8 x → ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
        sPost.mem x = s0.mem x) := by
  unfold mirrorExecXfer at hOk
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  rw [u64_add_0, hA0, hA1, hA2, hA3] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨b, s1, hAl, hOk⟩
  rw [stackAlloc_ok_iff, show ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 by decide] at hAl
  rcases hAl with ⟨hbEq, rfl⟩
  have hbNat : b.toNat = sAcc.stackSp.toNat - 344 := by rw [hbEq]; exact u64_sub_toNat_noWrap (by change 344 ≤ sAcc.stackSp.toNat; omega)
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hbHi : b.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD0, hD0, hOk⟩; rw [storeU8_ok_iff] at hD0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD1, hD1, hOk⟩; rw [storeU64_ok_iff] at hD1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sD2, hD2, hOk⟩; rw [storeU8_ok_iff] at hD2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM0, hM0, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM2, hM2, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sM3, hM3, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI0, hI0, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI2, hI2, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sI3, hI3, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, sPost', hSys, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hEqP⟩; subst hEqP; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
    show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
  have hP : ∀ c : UInt64, c.toNat ≤ 344 → (b + c).toNat = b.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [ptr_add (b := b) 40 40 (by omega)]; omega) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [ptr_add (b := b) 56 56 (by omega)]; omega) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [ptr_add (b := b) 72 72 (by omega)]; omega) hM2
  have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [ptr_add (b := b) 88 88 (by omega)]; omega) hM3
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by rw [ptr_add (b := b) 104 104 (by omega)]; omega) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by rw [ptr_add (b := b) 160 160 (by omega)]; omega) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (by rw [ptr_add (b := b) 216 216 (by omega)]; omega) hI2
  have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (by rw [ptr_add (b := b) 272 272 (by omega)]; omega) hI3
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 → ¬ inSpanNat b 344 x → ¬ inSpanNat (b + c) len x :=
    fun c len x hcl hx hin => hx ⟨by have := hin.1; rw [hP c (by omega)] at this; omega, by have := hin.2; rw [hP c (by omega)] at this; omega⟩
  have hWData : ∀ x, ¬ inSpanNat (b + 328) 10 x → sD2.mem x = sAcc.mem x := fun x hx => by
    have h328 := ptr_add (b := b) 328 328 (by omega)
    have h329 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [ptr_add 1 1 (by omega), h328]
    have h337 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [ptr_add 9 9 (by omega), h328]
    rw [w8_mem_out x hD2 (fun he => hx ⟨by rw [he, h337]; omega, by rw [he, h337]; omega⟩),
        w64_mem_out x hD1 (by omega) (by unfold inSpanNat at hx; omega),
        w8_mem_out x hD0 (by rw [u64_add_0]; intro he; exact hx ⟨by rw [he]; omega, by rw [he]; omega⟩)]
  have hPrepOut : ∀ x, ¬ inSpanNat b 344 x → sPrep.mem x = sAcc.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx), hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx), hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx), hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx), hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
  have hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx =>
    (hPrepOut x (by unfold inSpanNat; omega)).trans (hOutAcc x hx)
  have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
      (∀ x, ¬ inSpanNat (b + c) len x → st2.mem x = st1.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = s0.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = s0.mem x) := fun _ _ c _ hcl h1 h2 x hx => by
    rw [h1 x fun hin => by unfold inSpanNat at hin; rw [hP c (by omega)] at hin; omega]; exact h2 x hx
  have hAbvM3 := hStepAbv _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2 (hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
    (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2 (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2
      (fun x hx => (hWData x (by unfold inSpanNat; rw [ptr_add (b := b) 328 328 (by omega)]; omega)).trans (hOutAcc x hx)))))
  have hAbvI0 := hStepAbv _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM3
  have hAbvI1 := hStepAbv _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
  have hAbvI2 := hStepAbv _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAbvI1
  have hPrepMeta : sPrep.stackSp = b ∧ sPrep.cpiHandler = defaultCpiHandler ∧
      sPrep.callerProgramId = s0.callerProgramId ∧ sPrep.slot = s0.slot :=
    ⟨by rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, (w8_meta hD2).1, (w64_meta hD1).1, (w8_meta hD0).1],
     by rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1, (w8_meta hD2).2.1, (w64_meta hD1).2.1, (w8_meta hD0).2.1]; exact hCpi,
     by rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1, (w8_meta hD2).2.2.1, (w64_meta hD1).2.2.1, (w8_meta hD0).2.2.1]; exact hCaller,
     by rw [writeInstruction_slot hIx, writeAccountInfo_slot hI3, writeAccountInfo_slot hI2, writeAccountInfo_slot hI1, writeAccountInfo_slot hI0, writeMeta_slot hM3, writeMeta_slot hM2, writeMeta_slot hM1, writeMeta_slot hM0, (w8_meta hD2).2.2.2, (w64_meta hD1).2.2.2, (w8_meta hD0).2.2.2]; exact hSlot⟩
  obtain ⟨_, _, _, propMem, hCall, hSpP, hCpiP, hCallerP, hSlotP, hMemP⟩ := sysInvokeSignedC_ok0_elim b (b + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep sPost hSys
  rw [hPrepMeta.2.1] at hCall
  let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep.callerProgramId sPrep.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := by change memReadU64 sPrep.mem b = _; rw [memReadU64_eq_readU64]; exact hS_Ix.2.2.2.2.1
  have hInvData : inv.dataPtr = b + 328 := by change memReadU64 sPrep.mem (b + 24) = _; rw [memReadU64_eq_readU64]; exact hS_Ix.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 10 := by change memReadU64 sPrep.mem (b + 32) = _; rw [memReadU64_eq_readU64]; exact hS_Ix.2.2.2.2.2.2.2.2.1
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 → c2.toNat + l2 ≤ 344 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) → ∀ x, inSpanNat (b + c1) l1 x → ¬ inSpanNat (b + c2) l2 x :=
    fun c1 l1 c2 l2 _ _ hd x hx hin => by unfold inSpanNat at hx hin; rw [hP c1 (by omega)] at hx; rw [hP c2 (by omega)] at hin; omega
  have hDataEq : ∀ x, inSpanNat (b + 328) 10 x → sPrep.mem x = sD2.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [ptr_add (b := b) 328 328 (by omega)] at hx; omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
  have h328 := ptr_add (b := b) 328 328 (by omega)
  have h329 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [ptr_add 1 1 (by omega), h328]
  have h337 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [ptr_add 9 9 (by omega), h328]
  have hOp12 : sPrep.mem inv.dataPtr = 12 := by
    rw [hInvData, hDataEq _ ⟨Nat.le_refl _, by omega⟩, w8_mem_out _ hD2 (by omega),
        w64_mem_out _ hD1 (by omega) (by omega), hD0, u64_add_0, mem_writeU8_same]
  have hAmt : memReadU64 sPrep.mem (inv.dataPtr + 1) = amt := by
    rw [hInvData, memReadU64_eq_readU64, readU64_eq_of_mem_agree (s2 := sD1) (by omega) (fun x hx => by
      rw [hDataEq x (by unfold inSpanNat at hx ⊢; omega), w8_mem_out x hD2 (by unfold inSpanNat at hx; omega)]),
      hD1, SvmState.readU64_writeU64_same]
  have hMkInfo : ∀ (stI : SvmState) (c : UInt64) (acc : AccountView), c.toNat + 56 ≤ 328 →
      (∀ x, inSpanNat (b + c) 51 x → sPrep.mem x = stI.mem x) →
      stI.readU64 (b + c) = AccountView.keyPtr acc →
      stI.readU64 (b + c + 8) = acc + ABI.accLamportsOffset →
      stI.readU64 (b + c + 16) = s0.readU64 (acc + ABI.accDataLenOffset) →
      stI.readU64 (b + c + 24) = AccountView.dataPtr acc →
      stI.readU64 (b + c + 32) = AccountView.ownerPtr acc →
      stI.mem (b + c + 48) = s0.mem (acc + ABI.accIsSignerOffset) →
      stI.mem (b + c + 49) = s0.mem (acc + ABI.accIsWritableOffset) →
      decodeOneCpiInfo sPrep.mem (b + c) =
        ({ infoPtr := b + c, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
           dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc, ownerPtr := AccountView.ownerPtr acc,
           isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } : CpiAccountInfo) := by
    intro stI c acc hc hEq h0 h8 h16 h24 h32 h48 h49
    have hbc := hP c (by omega)
    have hR : ∀ o : UInt64, o.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (b + c + o) = stI.readU64 (b + c + o) := fun o ho => by
      have hbo := u64_add_toNat_noWrap (a := b + c) (b := o) (by omega)
      rw [memReadU64_eq_readU64]; exact readU64_eq_of_mem_agree (by omega) fun x hx => hEq x (by unfold inSpanNat at hx ⊢; omega)
    unfold decodeOneCpiInfo
    rw [show memReadU64 sPrep.mem (b + c) = stI.readU64 (b + c) from by simpa [u64_add_0] using hR 0 (by decide),
        hR 8 (by decide), hR 16 (by decide), hR 24 (by decide), hR 32 (by decide),
        hEq _ (by unfold inSpanNat; rw [ptr_add 48 48 (by omega)]; omega),
        hEq _ (by unfold inSpanNat; rw [ptr_add 49 49 (by omega)]; omega),
        h0, h8, h16, h24, h32, h48, h49]
  have hAccH : ∀ (st : SvmState) (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st.mem x = s0.mem x) →
      st.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset) ∧
      st.mem (acc + ABI.accIsSignerOffset) = s0.mem (acc + ABI.accIsSignerOffset) ∧
      st.mem (acc + ABI.accIsWritableOffset) = s0.mem (acc + ABI.accIsWritableOffset) := fun st acc hL hNW hA =>
    ⟨readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by omega)]; omega) (fun x hx => hA x (by unfold inSpanNat at hx; rw [ptr_add ABI.accDataLenOffset 80 (by omega)] at hx; omega)),
     hA _ (by rw [ptr_add ABI.accIsSignerOffset 1 (by omega)]; omega),
     hA _ (by rw [ptr_add ABI.accIsWritableOffset 2 (by omega)]; omega)⟩
  have hH0 := hAccH sM3 src hSrcOk.1 (by omega) hAbvM3
  have hH2 := hAccH sI1 dst hDstOk.1 (by omega) hAbvI1
  have hH3 := hAccH sI2 auth hAuthOk.1 (by omega) hAbvI2
  let i0 : CpiAccountInfo :=
    { infoPtr := b + 104, keyPtr := AccountView.keyPtr src, lamportsPtr := src + ABI.accLamportsOffset,
      dataLen := s0.readU64 (src + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr src, ownerPtr := AccountView.ownerPtr src,
      isSigner := s0.mem (src + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (src + ABI.accIsWritableOffset) != 0 }
  let i1 : CpiAccountInfo := decodeOneCpiInfo sPrep.mem (b + 160)
  let i2 : CpiAccountInfo :=
    { infoPtr := b + 216, keyPtr := AccountView.keyPtr dst, lamportsPtr := dst + ABI.accLamportsOffset,
      dataLen := s0.readU64 (dst + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr dst, ownerPtr := AccountView.ownerPtr dst,
      isSigner := s0.mem (dst + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (dst + ABI.accIsWritableOffset) != 0 }
  let i3 : CpiAccountInfo :=
    { infoPtr := b + 272, keyPtr := AccountView.keyPtr auth, lamportsPtr := auth + ABI.accLamportsOffset,
      dataLen := s0.readU64 (auth + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr auth, ownerPtr := AccountView.ownerPtr auth,
      isSigner := s0.mem (auth + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (auth + ABI.accIsWritableOffset) != 0 }
  have hInfos : inv.infos = [i0, i1, i2, i3] := by
    have hD : inv.infos = [decodeOneCpiInfo sPrep.mem (b + 104), decodeOneCpiInfo sPrep.mem (b + 160),
        decodeOneCpiInfo sPrep.mem (b + 216), decodeOneCpiInfo sPrep.mem (b + 272)] := by
      show decodeCpiInfos sPrep.mem (b + 104) 4 = _
      simp only [decodeCpiInfos, decodeOneCpiInfo, u64_add_assoc, show (104 : UInt64) + 56 = 160 from rfl,
        show (160 : UInt64) + 56 = 216 from rfl, show (216 : UInt64) + 56 = 272 from rfl]
    rw [hD, hMkInfo sI0 104 src (by decide) (fun x hx => by
          rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [ptr_add (b := b) 104 104 (by omega)] at hx; omega),
              hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
              hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
              hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
          hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hH0.1) hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
          (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hH0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hH0.2.2),
        hMkInfo sI2 216 dst (by decide) (fun x hx => by
          rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [ptr_add (b := b) 216 216 (by omega)] at hx; omega),
              hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
          hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hH2.1) hS_I2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.1
          (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hH2.2.1) (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hH2.2.2),
        hMkInfo sI3 272 auth (by decide) (fun x hx =>
          hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [ptr_add (b := b) 272 272 (by omega)] at hx; omega))
          hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.1.trans hH3.1) hS_I3.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.1
          (hS_I3.2.2.2.2.2.2.2.2.2.1.trans hH3.2.1) (hS_I3.2.2.2.2.2.2.2.2.2.2.1.trans hH3.2.2)]
  have hPkAbv : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sPrep p = readPubkey s0 p :=
    fun p hL hNW => readPubkey_eq_of_mem_agree hNW fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hU64Abv : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → sPrep.readU64 p = s0.readU64 p :=
    fun p hL hNW => readU64_eq_of_mem_agree hNW fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hU32Abv : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 → sPrep.readU32 p = s0.readU32 p :=
    fun p hL hNW => readU32_eq_of_mem_agree hNW fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hSD := dataPtr_toNat_of_lt (a := src) (by omega); have hDD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hS64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by rw [ptr_add 64 64 (by omega), hSD]
  have hD64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by rw [ptr_add 64 64 (by omega), hDD]
  have hS72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by rw [ptr_add 72 72 (by omega), hSD]
  have hS32 : (AccountView.dataPtr src + 32).toNat = src.toNat + 120 := by rw [ptr_add 32 32 (by omega), hSD]
  have hSL := ptr_add (b := src) ABI.accLamportsOffset 72 (by omega)
  have hDL := ptr_add (b := dst) ABI.accLamportsOffset 72 (by omega)
  have hProgSpl : isSplTokenV1Inv sPrep.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey sPrep inv, hInvProg]
    exact (hPkAbv _ (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)).trans hTok
  have hNotSelf : memEq32 sPrep.mem i0.keyPtr i2.keyPtr = false := by
    cases h : memEq32 sPrep.mem i0.keyPtr i2.keyPtr with
    | false => rfl
    | true =>
      have hEq := (memEq32_iff_readPubkey sPrep _ _).mp h
      rw [hPkAbv _ (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega),
          hPkAbv _ (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)] at hEq
      exact absurd hEq hSrcNeDst
  have hSpD : ∀ a b : UInt64, ∀ wa wb : UInt64, a.toNat + wa.toNat ≤ b.toNat ∨ b.toNat + wb.toNat ≤ a.toNat → spansDisjoint a wa b wb :=
    fun _ _ _ _ h => h
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
  rcases defaultCpiHandler_splTransferChecked_both_ok sPrep.mem propMem inv i0 i1 i2 i3 []
      hProgSpl (by rw [hInvDLen]; decide) hOp12 hInfos hNotSelf
      (by change (AccountView.dataPtr src + 64).toNat + 65 ≤ _; omega)
      (by change (AccountView.dataPtr dst + 64).toNat + 8 ≤ _; omega)
      (by change (src + ABI.accLamportsOffset).toNat + 8 ≤ _; omega)
      (by change (dst + ABI.accLamportsOffset).toNat + 8 ≤ _; omega)
      (by change spansDisjoint (AccountView.dataPtr src + 64) 65 (AccountView.dataPtr dst + 64) 8; exact hSpD _ _ _ _ (by omega))
      (by change spansDisjoint (src + ABI.accLamportsOffset) 8 (AccountView.dataPtr src + 64) 8; exact hSpD _ _ _ _ (by omega))
      (by change spansDisjoint (src + ABI.accLamportsOffset) 8 (AccountView.dataPtr dst + 64) 8; exact hSpD _ _ _ _ (by omega))
      (by change spansDisjoint (dst + ABI.accLamportsOffset) 8 (AccountView.dataPtr src + 64) 8; exact hSpD _ _ _ _ (by omega))
      (by change spansDisjoint (dst + ABI.accLamportsOffset) 8 (AccountView.dataPtr dst + 64) 8; exact hSpD _ _ _ _ (by omega)) hCall with
    ⟨hW0, hW2, hS3, hSOwn, hDOwn, hSSz, hDSz, hAuth, hAmtLe, hDstNoOv, hSPost, hDPost, hGenFr, hDel0Fr⟩
  rw [hAmt] at hAmtLe hDstNoOv hSPost hDPost
  have hW0M := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 i0 hW0
  have hW2M := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 2 i2 hW2
  have hBalPost : ∀ (info : CpiAccountInfo) (acc : AccountView), info ∈ inv.infos →
      cpiMetaAllowsWrite sPrep.mem inv info = true → memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true →
      info.dataLen = 165 → info.dataPtr = AccountView.dataPtr acc → acc.toNat + 253 < 2 ^ 64 →
      sPost.readU64 (AccountView.dataPtr acc + 64) = memReadU64 propMem (AccountView.dataPtr acc + 64) := by
    intro info acc hMem hWm hOw hLen hDP hAccNW
    have hDN := dataPtr_toNat_of_lt (a := acc) (by omega)
    have hD64N := ptr_add (b := AccountView.dataPtr acc) 64 64 (by omega)
    rw [readU64_eq_of_mem_agree (s2 := { SvmState.empty with mem := propMem }) (by omega) fun x hx => by
      rw [hMemP x]
      have hIn : x - info.dataPtr < info.dataLen := by
        rw [hDP, hLen]; unfold inSpanNat at hx
        exact UInt64.lt_iff_toNat_lt.mpr (by rw [u64_sub_toNat_noWrap (by omega)]; have : (165 : UInt64).toNat = 165 := rfl; omega)
      rw [cpiAddrWritable_of_owned_data sPrep.mem propMem inv info x hMem hWm hOw (by rw [hLen]; decide) hIn]; rfl]; rfl
  have hWrtOf : ∀ (idx : Nat) (acc : AccountView) (info : CpiAccountInfo),
      info.isWritable = (s0.mem (acc + ABI.accIsWritableOffset) != 0) →
      cpiCalleeIsWritable sPrep.mem inv idx info = true → s0.mem (acc + ABI.accIsWritableOffset) ≠ 0 := by
    intro idx acc info hIW hW; unfold cpiCalleeIsWritable at hW
    cases hF : info.isWritable with
    | false => simp [hF] at hW
    | true => rw [hIW] at hF; exact bne_iff_ne.mp hF
  have hSigOr : s0.mem (auth + ABI.accIsSignerOffset) ≠ 0 ∨
      ∃ sPrep' : SvmState, (∀ x : UInt64, ¬ inSpanNat (sAcc.stackSp - 344) 344 x → sPrep'.mem x = sAcc.mem x) ∧
        cpiSignedBySeeds sPrep'.mem s0.callerProgramId (AccountView.keyPtr auth) signersPtr (if signersPtr == 0 then 0 else 1) = true := by
    by_cases hSg : s0.mem (auth + ABI.accIsSignerOffset) = 0
    · right; refine ⟨sPrep, by rw [← hbEq]; exact hPrepOut, ?_⟩
      have hSd := signedBySeeds_of_cpi_nonSigner (mem := sPrep.mem) (inv := inv) (idx := 3) (info := i3) (by simp [i3, hSg]) hS3
      change cpiSignedBySeeds sPrep.mem sPrep.callerProgramId (AccountView.keyPtr auth) signersPtr (if signersPtr == 0 then 0 else 1) = true at hSd
      rw [hPrepMeta.2.2.1] at hSd; exact hSd
    · exact Or.inl hSg
  have hOwnerEq : ∀ acc : AccountView, ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      memEq32 sPrep.mem (AccountView.ownerPtr acc) inv.progKeyPtr = true → accOwner s0 acc = splTokenProgId := by
    intro acc hL hNW hEq
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hEq
    rw [hInvProg, hPkAbv _ (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega),
        hPkAbv _ (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)] at h1
    exact h1.trans hTok
  have hBalS := hU64Abv (AccountView.dataPtr src + 64) (by omega) (by omega)
  have hBalD := hU64Abv (AccountView.dataPtr dst + 64) (by omega) (by omega)
  have hDelEq := hU32Abv (AccountView.dataPtr src + 72) (by omega) (by omega)
  have hAuth0 : readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth ∨ s0.readU32 (AccountView.dataPtr src + 72) = 1 :=
    hAuth.imp (fun h => by
      have h1 := (memEq32_iff_readPubkey sPrep _ _).mp h
      dsimp only [i0, i3] at h1
      rw [hPkAbv _ (by omega) (by omega), hPkAbv _ (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)] at h1; exact h1)
      (fun h => hDelEq.symm.trans h)
  refine ⟨hCpiP.trans hPrepMeta.2.1, hCallerP.trans hPrepMeta.2.2.1, hSlotP.trans hPrepMeta.2.2.2,
    by unfold StackStep; rw [hSpP, hPrepMeta.1, hbNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    hOwnerEq src hSrcOk.1 (by omega) hSOwn, hOwnerEq dst hDstOk.1 (by omega) hDOwn, hSSz, hDSz,
    hWrtOf 0 src i0 rfl hW0, hWrtOf 2 dst i2 rfl hW2, hSigOr, hAuth0,
    by rw [← hBalS]; exact hAmtLe, by rw [← hBalD]; exact hDstNoOv,
    by rw [hBalPost i0 src (by rw [hInfos]; simp) hW0M hSOwn hSSz rfl hSrcOk.2, hSPost, memReadU64_eq_readU64, hBalS],
    by rw [hBalPost i2 dst (by rw [hInfos]; simp) hW2M hDOwn hDSz rfl hDstOk.2, hDPost, memReadU64_eq_readU64, hBalD],
    fun x hx h1 h2 h3 h4 => by rw [hMemP x, hGenFr x h1 h2 h3 h4, ite_self]; exact hAbv x hx,
    fun hDel0 => by
      have ⟨hOwnA, hFr0⟩ := hDel0Fr (hDelEq.trans hDel0)
      have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hOwnA
      dsimp only [i0, i3] at h1
      rw [hPkAbv _ (by omega) (by omega), hPkAbv _ (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)] at h1
      exact ⟨h1, fun x hx h1' h2' h3' h4' => by rw [hMemP x, hFr0 x h1' h2' h3' h4', ite_self]; exact hAbv x hx⟩⟩

/-- General `defaultCpiHandler` spec for unsigned `CPI.tokenTransferChecked` (Ops `6`, `8`). -/
private theorem cpi_tokenTransferChecked_ok
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s s' : SvmState)
    (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : accKey s tokProg = splTokenProgId) (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 253 < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 253 < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hAuthOk : ACC_MEM_LO.toNat ≤ auth.toNat ∧ auth.toNat + 88 < 2 ^ 64)
    (hDisj : src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat)
    (hOk : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    StackStep s s' 376 ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    s.mem (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    (readPubkey s (AccountView.dataPtr src + 32) = accKey s auth ∨ s.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    amt.toNat ≤ (s.readU64 (AccountView.dataPtr src + 64)).toNat ∧
    (s.readU64 (AccountView.dataPtr dst + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) + amt ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x → ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) ∧
    (s.readU32 (AccountView.dataPtr src + 72) = 0 →
      readPubkey s (AccountView.dataPtr src + 32) = accKey s auth ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr src + 64) 8 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
        ¬ inSpan (src + ABI.accLamportsOffset) 8 x → ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
        s'.mem x = s.mem x) := by
  have hDef : CPI.tokenTransferChecked tokProg src mint dst auth amt dec =
      (do let a ← stackAlloc 32; storeU64 a 0 src; storeU64 a 8 mint; storeU64 a 16 dst
          storeU64 a 24 auth; mirrorExecXfer tokProg a amt dec 0) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, _, hAl, hOk⟩
  rw [stackAlloc_ok_iff, show ((32 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 32 by decide] at hAl; rcases hAl with ⟨haEq, rfl⟩
  have haNat : a.toNat = s.stackSp.toNat - 32 := by rw [haEq]; exact u64_sub_toNat_noWrap (by change 32 ≤ s.stackSp.toNat; omega)
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s1, h1, hOk⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, h2, hOk⟩; rw [storeU64_ok_iff] at h2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, h3, hOk⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA, h4, hExec⟩; rw [storeU64_ok_iff] at h4
  have hsA : sA = writePubkey { s with stackSp := a } a ⟨src, mint, dst, auth⟩ := by rw [h4, h3, h2, h1, u64_add_0]; rfl
  have hR := readPubkey_writePubkey_same { s with stackSp := a } a ⟨src, mint, dst, auth⟩ (by omega)
  unfold readPubkey at hR; injection hR with r0 r1 r2 r3
  rcases cpi_execXfer_ok tokProg src mint dst auth a amt 0 dec s sA s' (by rw [hsA]; change 344 ≤ a.toNat; omega)
      (by rw [hsA]; change a.toNat ≤ _; omega) (by rw [hsA]; exact hCpi) (by rw [hsA]; rfl) (by rw [hsA]; rfl)
      (by rw [hsA]; exact r0) (by rw [hsA]; exact r1) (by rw [hsA]; exact r2) (by rw [hsA]; exact r3)
      (fun x hx => by rw [hsA]; exact mem_writePubkey_outside_span _ a x _ (by omega) (by unfold inSpan; have : (32 : UInt64).toNat = 32 := rfl; omega))
      hTok hSrcNeDst hSrcOk hDstOk hTokOk hAuthOk hDisj hExec with
    ⟨c1, c2, c3, hSt, c4, c5, c6, c7, c8, c9, hSigOr, c10, c11, c12, c13, c14, c15, c16⟩
  have hSig : s.mem (auth + ABI.accIsSignerOffset) ≠ 0 := by
    rcases hSigOr with hs | ⟨_, _, hSeed⟩
    · exact hs
    · simp only [beq_self_eq_true, ↓reduceIte, cpiSignedBySeeds_eq_false_of_zero] at hSeed; cases hSeed
  have hSt1 : StackStep s sA 32 := by unfold StackStep; rw [hsA]; change s.stackSp.toNat - 32 ≤ a.toNat ∧ a.toNat ≤ s.stackSp.toNat; omega
  have hStAll : StackStep s s' 376 := by have h := hSt1.trans hSt; exact ⟨by have := h.1; omega, h.2⟩
  exact ⟨c1, c2, c3, hStAll, c4, c5, c6, c7, c8, c9, hSig, c10, c11, c12, c13, c14, c15, c16⟩

/-- General `defaultCpiHandler` spec for 3-seed PDA-signed `CPI.tokenTransferCheckedSigned` (Ops `7`, `9`). -/
private theorem cpi_tokenTransferCheckedSigned_ok
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hSpLo : 449 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : accKey s tokProg = splTokenProgId) (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 253 < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 253 < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hPdaOk : ACC_MEM_LO.toNat ≤ pda.toNat ∧ pda.toNat + 88 < 2 ^ 64)
    (hKeyOk : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat ∧ keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDisj : src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    StackStep s s' 448 ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    (s.mem (pda + ABI.accIsSignerOffset) ≠ 0 ∨
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) s.callerProgramId = pubkeyToBytes (accKey s pda)) ∧
    (readPubkey s (AccountView.dataPtr src + 32) = accKey s pda ∨ s.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    amt.toNat ≤ (s.readU64 (AccountView.dataPtr src + 64)).toNat ∧
    (s.readU64 (AccountView.dataPtr dst + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) + amt ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x → ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) ∧
    (s.readU32 (AccountView.dataPtr src + 72) = 0 →
      readPubkey s (AccountView.dataPtr src + 32) = accKey s pda ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr src + 64) 8 x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
        ¬ inSpan (src + ABI.accLamportsOffset) 8 x → ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
        s'.mem x = s.mem x) := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
      (do let a ← stackAlloc 104
          storeU64 a 0 src; storeU64 a 8 mint; storeU64 a 16 dst; storeU64 a 24 pda
          storeU32 (a + 32) 0 tagU32; storeU8 (a + 32) 4 bump
          storeU64 (a + 40) 0 (a + 32); storeU64 (a + 40) 8 4
          storeU64 (a + 40) 16 keySeedPtr; storeU64 (a + 40) 24 32
          storeU64 (a + 40) 32 (a + 32 + 4); storeU64 (a + 40) 40 1
          storeU64 (a + 88) 0 (a + 40); storeU64 (a + 88) 8 3
          mirrorExecXfer tokProg a amt dec (a + 88)) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, _, hAl, hOk⟩
  rw [stackAlloc_ok_iff, show ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 by decide] at hAl; rcases hAl with ⟨haEq, rfl⟩
  have haNat : a.toNat = s.stackSp.toNat - 104 := by rw [haEq]; exact u64_sub_toNat_noWrap (by change 104 ≤ s.stackSp.toNat; omega)
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have haNW : a.toNat + 104 ≤ STACK_MEM_HI.toNat := by omega
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s1, h1, hOk⟩; rw [storeU64_ok_iff] at h1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, h2, hOk⟩; rw [storeU64_ok_iff] at h2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, h3, hOk⟩; rw [storeU64_ok_iff] at h3
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, h4, hOk⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s5, h5, hOk⟩; rw [storeU32_ok_iff] at h5
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s6, h6, hOk⟩; rw [storeU8_ok_iff] at h6
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s7, h7, hOk⟩; rw [storeU64_ok_iff] at h7
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s8, h8, hOk⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s9, h9, hOk⟩; rw [storeU64_ok_iff] at h9
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s10, h10, hOk⟩; rw [storeU64_ok_iff] at h10
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s11, h11, hOk⟩; rw [storeU64_ok_iff] at h11
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s12, h12, hOk⟩; rw [storeU64_ok_iff] at h12
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s13, h13, hOk⟩; rw [storeU64_ok_iff] at h13
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA, h14, hExec⟩; rw [storeU64_ok_iff] at h14
  simp only [u64_add_0, u64_add_assoc, show (32 : UInt64) + 4 = 36 from rfl, show (40 : UInt64) + 8 = 48 from rfl,
    show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 24 = 64 from rfl,
    show (40 : UInt64) + 32 = 72 from rfl, show (40 : UInt64) + 40 = 80 from rfl,
    show (88 : UInt64) + 8 = 96 from rfl] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hO : ∀ c : UInt64, c.toNat ≤ 104 → (a + c).toNat = a.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hD : ∀ (st : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 104 → q.toNat + 8 ≤ 104 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → (st.writeU64 (a + q) v).readU64 (a + p) = st.readU64 (a + p) :=
    fun st p q v hp hq hd => readU64_writeU64_disjoint_span st _ _ v (by rw [hO q (by omega)]; omega) (by rw [hO p (by omega)]; omega)
      (by unfold spansDisjoint; rw [hO p (by omega), hO q (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hS6_st : ∀ x : UInt64, x.toNat < a.toNat + 40 → sA.mem x = s6.mem x := fun x hx => by
    have hM : ∀ (st : SvmState) (q v : UInt64), 40 ≤ q.toNat → q.toNat + 8 ≤ 104 → (st.writeU64 (a + q) v).mem x = st.mem x :=
      fun st q v hq1 hq2 => mem_writeU64_outside_span st _ x v (by rw [hO q (by omega)]; omega) (by unfold inSpan; rw [hO q (by omega)]; omega)
    rw [h14, hM _ 96 _ (by decide) (by decide), h13, hM _ 88 _ (by decide) (by decide),
        h12, hM _ 80 _ (by decide) (by decide), h11, hM _ 72 _ (by decide) (by decide),
        h10, hM _ 64 _ (by decide) (by decide), h9, hM _ 56 _ (by decide) (by decide),
        h8, hM _ 48 _ (by decide) (by decide), h7, hM _ 40 _ (by decide) (by decide)]
  have hS4_st : ∀ x : UInt64, x.toNat < a.toNat + 32 → sA.mem x = s4.mem x := fun x hx => by
    rw [hS6_st x (by omega), w8_mem_out x h6 (by rw [hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega),
        w32_mem_out x h5 (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (Or.inl (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega))]
  have hs4 : s4 = writePubkey { s with stackSp := a } a ⟨src, mint, dst, pda⟩ := by rw [h4, h3, h2, h1]; rfl
  have hR4 := readPubkey_writePubkey_same { s with stackSp := a } a ⟨src, mint, dst, pda⟩ (by omega)
  unfold readPubkey at hR4; injection hR4 with r0 r1 r2 r3
  have hR_le32 : ∀ c : UInt64, c.toNat + 8 ≤ 32 → sA.readU64 (a + c) = s4.readU64 (a + c) := fun c hc =>
    readU64_eq_of_mem_agree (by rw [hO c (by omega)]; omega) fun x hx => hS4_st x (by unfold inSpanNat at hx; rw [hO c (by omega)] at hx; omega)
  have hOutA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s.mem x := fun x hx => by
    have hxO : x.toNat < a.toNat ∨ a.toNat + 104 ≤ x.toNat := Or.inr (by omega)
    rw [w64_mem_out_off x h14 (by omega) (by decide) hxO, w64_mem_out_off x h13 (by omega) (by decide) hxO,
        w64_mem_out_off x h12 (by omega) (by decide) hxO, w64_mem_out_off x h11 (by omega) (by decide) hxO,
        w64_mem_out_off x h10 (by omega) (by decide) hxO, w64_mem_out_off x h9 (by omega) (by decide) hxO,
        w64_mem_out_off x h8 (by omega) (by decide) hxO, w64_mem_out_off x h7 (by omega) (by decide) hxO,
        w8_mem_out_off x h6 (by omega) (by decide) hxO, w32_mem_out_off x h5 (by omega) (by decide) hxO,
        hs4, mem_writePubkey_outside_span _ a x _ (by omega) (by unfold inSpan; have : (32 : UInt64).toNat = 32 := rfl; omega)]
  have hAMeta : sA.stackSp = a ∧ sA.cpiHandler = defaultCpiHandler ∧ sA.callerProgramId = s.callerProgramId ∧ sA.slot = s.slot :=
    ⟨by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, hs4]; rfl,
     by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, hs4]; exact hCpi,
     by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, hs4]; rfl,
     by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, hs4]; rfl⟩
  rcases cpi_execXfer_ok tokProg src mint dst pda a amt (a + 88) dec s sA s'
      (by rw [hAMeta.1]; omega) (by rw [hAMeta.1]; omega) hAMeta.2.1 hAMeta.2.2.1 hAMeta.2.2.2
      (by simpa [u64_add_0, hs4] using (hR_le32 0 (by decide)).trans (by rw [u64_add_0, hs4]; exact r0))
      (by rw [hR_le32 8 (by decide), hs4]; exact r1)
      (by rw [hR_le32 16 (by decide), hs4]; exact r2)
      (by rw [hR_le32 24 (by decide), hs4]; exact r3)
      hOutA hTok hSrcNeDst hSrcOk hDstOk hTokOk hPdaOk hDisj hExec with
    ⟨c1, c2, c3, hSt, c4, c5, c6, c7, c8, c9, hSigOr, c10, c11, c12, c13, c14, c15, c16⟩
  have hSt1 : StackStep s sA 104 := by unfold StackStep; rw [hAMeta.1, haNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
  have hStAll : StackStep s s' 448 := by have h := hSt1.trans hSt; exact ⟨by have := h.1; omega, h.2⟩
  refine ⟨c1, c2, c3, hStAll, c4, c5, c6, c7, c8, c9, ?_, c10, c11, c12, c13, c14, c15, c16⟩
  rcases hSigOr with hS | ⟨sPrep, hPrepOut, hSeeds⟩
  · exact Or.inl hS
  · right
    have hGeA : ∀ x : UInt64, a.toNat ≤ x.toNat → sPrep.mem x = sA.mem x := fun x hx =>
      hPrepOut x (by unfold inSpanNat; rw [hAMeta.1, u64_sub_toNat_noWrap (by change 344 ≤ a.toNat; omega)]; have : (344 : UInt64).toNat = 344 := rfl; omega)
    have hNe : ∀ c : UInt64, c.toNat ≤ 88 → a + c ≠ 0 := fun c hc h => by
      have := congrArg UInt64.toNat h; rw [hO c (by omega)] at this; change a.toNat + c.toNat = 0 at this; omega
    have hSeedNe : keySeedPtr ≠ 0 := fun h => by
      have := congrArg UInt64.toNat h; have : 0 < ACC_MEM_LO.toNat := (by decide); have : (0 : UInt64).toNat = 0 := rfl; omega
    have hRPrep : ∀ c : UInt64, c.toNat + 8 ≤ 104 → memReadU64 sPrep.mem (a + c) = sA.readU64 (a + c) := fun c hc => by
      rw [memReadU64_eq_readU64]; exact readU64_eq_of_mem_agree (by rw [hO c (by omega)]; omega) fun x hx => hGeA x (by unfold inSpanNat at hx; rw [hO c (by omega)] at hx; omega)
    have hPda88 := hNe 88 (by decide)
    simp only [beq_false_of_ne hPda88, Bool.false_eq_true, ↓reduceIte] at hSeeds
    unfold cpiSignedBySeeds cpiSignedBySeedsLoop at hSeeds
    simp only [show ((1 : UInt64) == 0) = false by decide, show decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false by decide,
      beq_false_of_ne hPda88, Bool.false_or, show (1 : UInt64).toNat = 1 from rfl, cpiSignedBySeedsLoop] at hSeeds
    have hF1 : memReadU64 sPrep.mem (a + 88) = a + 40 := by
      rw [hRPrep 88 (by decide), h14, hD _ 88 96 _ (by decide) (by decide) (by decide), h13, SvmState.readU64_writeU64_same]
    have hF2 : memReadU64 sPrep.mem (a + 88 + 8) = 3 := by
      rw [u64_add_assoc, show (88 : UInt64) + 8 = 96 from rfl, hRPrep 96 (by decide), h14, SvmState.readU64_writeU64_same]
    simp only [hF1, hF2, show decide ((3 : UInt64) > MAX_PDA_SEEDS) = false by decide,
      show ((3 : UInt64) != 0) = true by decide, beq_false_of_ne (hNe 40 (by decide)), Bool.true_and, Bool.false_or, Bool.or_false] at hSeeds
    by_cases hPL : (s.callerProgramId.length != 32) = true
    · simp [hPL] at hSeeds
    · simp only [hPL, Bool.false_eq_true, ↓reduceIte, show (3 : UInt64).toNat = 3 from rfl] at hSeeds
      have hG0 : memReadU64 sPrep.mem (a + 40) = a + 32 := by
        rw [hRPrep 40 (by decide), h14, hD _ 40 96 _ (by decide) (by decide) (by decide), h13, hD _ 40 88 _ (by decide) (by decide) (by decide),
            h12, hD _ 40 80 _ (by decide) (by decide) (by decide), h11, hD _ 40 72 _ (by decide) (by decide) (by decide),
            h10, hD _ 40 64 _ (by decide) (by decide) (by decide), h9, hD _ 40 56 _ (by decide) (by decide) (by decide),
            h8, hD _ 40 48 _ (by decide) (by decide) (by decide), h7, SvmState.readU64_writeU64_same]
      have hG1 : memReadU64 sPrep.mem (a + 40 + 8) = 4 := by
        rw [u64_add_assoc, show (40 : UInt64) + 8 = 48 from rfl, hRPrep 48 (by decide),
            h14, hD _ 48 96 _ (by decide) (by decide) (by decide), h13, hD _ 48 88 _ (by decide) (by decide) (by decide),
            h12, hD _ 48 80 _ (by decide) (by decide) (by decide), h11, hD _ 48 72 _ (by decide) (by decide) (by decide),
            h10, hD _ 48 64 _ (by decide) (by decide) (by decide), h9, hD _ 48 56 _ (by decide) (by decide) (by decide),
            h8, SvmState.readU64_writeU64_same]
      have hG2 : memReadU64 sPrep.mem (a + 40 + 16) = keySeedPtr := by
        rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hRPrep 56 (by decide),
            h14, hD _ 56 96 _ (by decide) (by decide) (by decide), h13, hD _ 56 88 _ (by decide) (by decide) (by decide),
            h12, hD _ 56 80 _ (by decide) (by decide) (by decide), h11, hD _ 56 72 _ (by decide) (by decide) (by decide),
            h10, hD _ 56 64 _ (by decide) (by decide) (by decide), h9, SvmState.readU64_writeU64_same]
      have hG3 : memReadU64 sPrep.mem (a + 40 + 16 + 8) = 32 := by
        rw [u64_add_assoc, u64_add_assoc, show (40 : UInt64) + (16 + 8) = 64 from rfl, hRPrep 64 (by decide),
            h14, hD _ 64 96 _ (by decide) (by decide) (by decide), h13, hD _ 64 88 _ (by decide) (by decide) (by decide),
            h12, hD _ 64 80 _ (by decide) (by decide) (by decide), h11, hD _ 64 72 _ (by decide) (by decide) (by decide),
            h10, SvmState.readU64_writeU64_same]
      have hG4 : memReadU64 sPrep.mem (a + 40 + 16 + 16) = a + 36 := by
        rw [u64_add_assoc, u64_add_assoc, show (40 : UInt64) + (16 + 16) = 72 from rfl, hRPrep 72 (by decide),
            h14, hD _ 72 96 _ (by decide) (by decide) (by decide), h13, hD _ 72 88 _ (by decide) (by decide) (by decide),
            h12, hD _ 72 80 _ (by decide) (by decide) (by decide), h11, SvmState.readU64_writeU64_same]
      have hG5 : memReadU64 sPrep.mem (a + 40 + 16 + 16 + 8) = 1 := by
        rw [u64_add_assoc, u64_add_assoc, u64_add_assoc, show (40 : UInt64) + (16 + (16 + 8)) = 80 from rfl, hRPrep 80 (by decide),
            h14, hD _ 80 96 _ (by decide) (by decide) (by decide), h13, hD _ 80 88 _ (by decide) (by decide) (by decide),
            h12, SvmState.readU64_writeU64_same]
      have hDec : decodeSignerSeedGroup sPrep.mem (a + 40) 3 =
          some (memReadBytes sPrep.mem (a + 32) 4 ++ (memReadBytes sPrep.mem keySeedPtr 32 ++ memReadBytes sPrep.mem (a + 36) 1)) := by
        simp only [decodeSignerSeedGroup, hG0, hG1, hG2, hG3, hG4, hG5,
          show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
          show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show ((4 : UInt64) != 0) = true by decide,
          show ((32 : UInt64) != 0) = true by decide, show ((1 : UInt64) != 0) = true by decide,
          beq_false_of_ne (hNe 32 (by decide)), beq_false_of_ne hSeedNe, beq_false_of_ne (hNe 36 (by decide)),
          Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl, List.append_nil]
      rw [hDec] at hSeeds; dsimp only at hSeeds
      have hTag : memReadU32 sPrep.mem (a + 32) = tagU32 := by
        show sPrep.readU32 (a + 32) = tagU32
        rw [readU32_eq_of_mem_agree (s2 := s5) (by rw [hO 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (fun x hx => by
              unfold inSpanNat at hx; rw [hO 32 (by decide)] at hx; have : (32 : UInt64).toNat = 32 := rfl
              rw [hGeA x (by omega), hS6_st x (by omega), w8_mem_out x h6 (by rw [hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega)]),
            h5, readU32_writeU32_same]
      have hBmp : sPrep.mem (a + 36) = bump := by
        rw [hGeA _ (by rw [hO 36 (by decide)]; omega), hS6_st _ (by rw [hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega), h6, mem_writeU8_same]
      have hAbvP : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx => (hGeA x (by omega)).trans (hOutA x hx)
      rw [beq_iff_eq, memReadBytes_4_eq_u32, hTag, memReadBytes_32_eq_pubkey, memReadBytes_32_eq_pubkey,
          readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbvP x (by unfold inSpanNat at hx; omega)),
          readPubkey_eq_of_mem_agree (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
            (fun x hx => hAbvP x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))] at hSeeds
      simp only [memReadBytes, hBmp] at hSeeds
      unfold pdaDerive pda3SeedsBytes accKey; simpa only [List.append_assoc] using hSeeds

/-- Compact `defaultCpiHandler` spec for `CPI.systemTransfer` (optional rent top-up in Op 0). -/
private theorem cpi_systemTransfer_ok
    (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) (s s' : SvmState)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSys : accKey s sysProg = Pubkey.zero)
    (hSysOk : ACC_MEM_LO.toNat ≤ sysProg.toNat ∧ sysProg.toNat + 88 < 2 ^ 64)
    (hFromOk : ACC_MEM_LO.toNat ≤ fromAcc.toNat ∧ fromAcc.toNat + 88 < 2 ^ 64)
    (hToOk : ACC_MEM_LO.toNat ≤ toAcc.toNat ∧ toAcc.toNat + 88 < 2 ^ 64)
    (hDisj : fromAcc.toNat + 88 ≤ toAcc.toNat ∨ toAcc.toNat + 88 ≤ fromAcc.toNat)
    (hOk : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    StackStep s s' 200 ∧
    s.readU64 (fromAcc + ABI.accDataLenOffset) = 0 ∧ accOwner s fromAcc = Pubkey.zero ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (fromAcc + ABI.accLamportsOffset) 8 x → ¬ inSpan (toAcc + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold CPI.systemTransfer at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨buf, _, hAl, hOk⟩
  rw [stackAlloc_ok_iff, show ((200 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 200 by decide] at hAl; rcases hAl with ⟨hbEq, rfl⟩
  have hbNat : buf.toNat = s.stackSp.toNat - 200 := by rw [hbEq]; exact u64_sub_toNat_noWrap (by change 200 ≤ s.stackSp.toNat; omega)
  have hbHi : buf.toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  have hO : ∀ c : UInt64, c.toNat ≤ 200 → (buf + c).toNat = buf.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, d1, hd1, hOk⟩; rw [storeU32_ok_iff] at hd1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, d2, hd2, hOk⟩; rw [storeU64_ok_iff] at hd2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, m1, hm1, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, m2, hm2, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, a1, ha1, hOk⟩; rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, a2, ha2, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sMid, hix, hOk⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, sSys, hSysCall, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst hs'; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hO40 := ptr_add (b := buf) 40 40 (by omega); have hO56 := ptr_add (b := buf) 56 56 (by omega)
  have hO72 := ptr_add (b := buf) 72 72 (by omega); have hO80 := ptr_add (b := buf) 80 80 (by omega)
  have hO88 := ptr_add (b := buf) 88 88 (by omega); have hO104 := ptr_add (b := buf) 104 104 (by omega)
  have hO128 := ptr_add (b := buf) 128 128 (by omega); have hO136 := ptr_add (b := buf) 136 136 (by omega)
  have hO184 := ptr_add (b := buf) 184 184 (by omega); have hO188 := ptr_add (b := buf) 188 188 (by omega)
  have wm1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm1
  have wm2 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl]; omega) hm2
  have wa1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha1
  have wa2 := writeAccountInfo_ok_spec _ _ _ _ (by rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl]; omega) ha2
  have wix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hix
  have hMidMeta : sMid.stackSp = buf ∧ sMid.cpiHandler = defaultCpiHandler ∧ sMid.callerProgramId = s.callerProgramId ∧ sMid.slot = s.slot :=
    ⟨by rw [wix.1, wa2.1, wa1.1, wm2.1, wm1.1, (w64_meta hd2).1, (w32_meta hd1).1],
     by rw [wix.2.1, wa2.2.1, wa1.2.1, wm2.2.1, wm1.2.1, (w64_meta hd2).2.1, (w32_meta hd1).2.1]; exact hCpi,
     by rw [wix.2.2.1, wa2.2.2.1, wa1.2.2.1, wm2.2.2.1, wm1.2.2.1, (w64_meta hd2).2.2.1, (w32_meta hd1).2.2.1],
     by rw [writeInstruction_slot hix, writeAccountInfo_slot ha2, writeAccountInfo_slot ha1, writeMeta_slot hm2, writeMeta_slot hm1, (w64_meta hd2).2.2.2, (w32_meta hd1).2.2.2]⟩
  have hd1' : d1 = { s with stackSp := buf }.writeU32 (buf + 184) 2 := by rw [hd1, u64_add_0]
  have hd2' : d2 = d1.writeU64 (buf + 188) lamports := by rw [hd2, u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl]
  have hBufLtAcc : buf.toNat + 200 < ACC_MEM_LO.toNat := Nat.lt_of_le_of_lt hbHi hStackLt
  have hBufLt64 : buf.toNat + 200 < 2 ^ 64 := Nat.lt_of_le_of_lt hbHi hStackLt64
  have hOutBuf : ∀ (p : UInt64) (n : Nat) (x : UInt64), p.toNat + n ≤ buf.toNat + 200 → ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat p n x :=
    fun _ _ _ hpn hx hin => Nat.not_lt_of_ge (Nat.le_trans hpn (Nat.le_trans (Nat.le_of_lt hBufLtAcc) hx)) hin.2
  have hAccM2 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → m2.mem x = s.mem x := fun x hx =>
    (wm2.2.2.2.2.2.2.2 x (hOutBuf _ 10 x (by rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hO56]; exact Nat.add_le_add_left (show 56 + 10 ≤ 200 by decide) buf.toNat) hx)).trans
    ((wm1.2.2.2.2.2.2.2 x (hOutBuf _ 10 x (by rw [hO40]; exact Nat.add_le_add_left (show 40 + 10 ≤ 200 by decide) buf.toNat) hx)).trans
    ((w64_mem_out x hd2' (Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [hO188]; exact Nat.add_le_add_left (show 188 + 8 ≤ 200 by decide) buf.toNat) hBufLt64))
        (Or.inr (Nat.le_trans (by rw [hO188]; exact Nat.add_le_add_left (show 188 + 8 ≤ 200 by decide) buf.toNat) (Nat.le_trans (Nat.le_of_lt hBufLtAcc) hx)))).trans
     (w32_mem_out (s := { s with stackSp := buf }) x hd1' (Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [hO184]; exact Nat.add_le_add_left (show 184 + 4 ≤ 200 by decide) buf.toNat) hBufLt64))
        (Or.inr (Nat.le_trans (by rw [hO184]; exact Nat.add_le_add_left (show 184 + 4 ≤ 200 by decide) buf.toNat) (Nat.le_trans (Nat.le_of_lt hBufLtAcc) hx))))))
  have hMidOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
    (wix.2.2.2.2.2.2.2.2.2 x (hOutBuf _ 40 x (Nat.add_le_add_left (show 40 ≤ 200 by decide) buf.toNat) hx)).trans
    ((wa2.2.2.2.2.2.2.2.2.2.2.2 x (hOutBuf _ 51 x (by rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hO128]; exact Nat.add_le_add_left (show 128 + 51 ≤ 200 by decide) buf.toNat) hx)).trans
    ((wa1.2.2.2.2.2.2.2.2.2.2.2 x (hOutBuf _ 51 x (by rw [hO72]; exact Nat.add_le_add_left (show 72 + 51 ≤ 200 by decide) buf.toNat) hx)).trans (hAccM2 x hx)))
  obtain ⟨_, _, _, propMem, hCall, hSpP, hCpiP, hCallerP, hSlotP, hMemP⟩ := sysInvokeSignedC_ok0_elim buf (buf + 72) 2 0 0 sMid s' hSysCall
  rw [hMidMeta.2.1] at hCall
  let inv := decodeCpiInvocation sMid.mem buf (buf + 72) 2 0 0 sMid.callerProgramId sMid.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by change memReadU64 sMid.mem buf = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.1
  have hInvData : inv.dataPtr = buf + 184 := by change memReadU64 sMid.mem (buf + 24) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 12 := by change memReadU64 sMid.mem (buf + 32) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.2.1
  have hInvOp : memReadU32 sMid.mem inv.dataPtr = 2 := by
    have hOut184 : ∀ (p : UInt64) (n : Nat) (x : UInt64), p.toNat + n ≤ buf.toNat + 184 → inSpanNat (buf + 184) 4 x → ¬ inSpanNat p n x :=
      fun _ _ _ hpn hx hin => Nat.not_lt_of_ge (Nat.le_trans hpn (hO184 ▸ hx.1)) hin.2
    rw [hInvData, memReadU32_eq_readU32, readU32_eq_of_mem_agree (s2 := d1) (by omega) (fun x hx =>
      (wix.2.2.2.2.2.2.2.2.2 x (hOut184 _ 40 x (Nat.add_le_add_left (show 40 ≤ 184 by decide) buf.toNat) hx)).trans
      ((wa2.2.2.2.2.2.2.2.2.2.2.2 x (hOut184 _ 51 x (by rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hO128]; exact Nat.add_le_add_left (show 128 + 51 ≤ 184 by decide) buf.toNat) hx)).trans
      ((wa1.2.2.2.2.2.2.2.2.2.2.2 x (hOut184 _ 51 x (by rw [hO72]; exact Nat.add_le_add_left (show 72 + 51 ≤ 184 by decide) buf.toNat) hx)).trans
      ((wm2.2.2.2.2.2.2.2 x (hOut184 _ 10 x (by rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hO56]; exact Nat.add_le_add_left (show 56 + 10 ≤ 184 by decide) buf.toNat) hx)).trans
      ((wm1.2.2.2.2.2.2.2 x (hOut184 _ 10 x (by rw [hO40]; exact Nat.add_le_add_left (show 40 + 10 ≤ 184 by decide) buf.toNat) hx)).trans
       (w64_mem_out x hd2' (Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [hO188]; exact Nat.add_le_add_left (show 188 + 8 ≤ 200 by decide) buf.toNat) hBufLt64))
         (Or.inl (by rw [hO188]; have := hx.2; rw [hO184] at this; omega)))))))),
      hd1', readU32_writeU32_same]
  have hIsSys : isSystemProgInv sMid.mem inv := by
    rw [isSystemProgInv_iff_readPubkey, hInvProg,
        readPubkey_eq_of_mem_agree (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))]
    exact hSys
  let i0 := decodeOneCpiInfo sMid.mem (buf + 72)
  let i1 := decodeOneCpiInfo sMid.mem (buf + 72 + 56)
  have hInfos : inv.infos = [i0, i1] := rfl
  have hMidA1 : ∀ p : UInt64, buf.toNat + 72 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 123 → sMid.readU64 p = a1.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_mem_agree (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hp2 (Nat.add_le_add_left (show 123 ≤ 200 by decide) buf.toNat)) hBufLt64)) fun x hx =>
      (wix.2.2.2.2.2.2.2.2.2 x (fun hin => Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left (show 40 ≤ 72 by decide) buf.toNat) (Nat.le_trans hp1 hx.1)) hin.2)).trans
      (wa2.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => Nat.not_lt_of_ge (by
        have h1 := hin.1; rw [u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl, hO128] at h1
        exact Nat.le_trans (Nat.le_trans hp2 (Nat.add_le_add_left (show 123 ≤ 128 by decide) buf.toNat)) h1) hx.2))
  have hi0Lam : i0.lamportsPtr = fromAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [u64_add_assoc, show (72 : UInt64) + 8 = 80 from rfl, hO80]; exact Nat.add_le_add_left (show 72 ≤ 80 by decide) _) (by rw [u64_add_assoc, show (72 : UInt64) + 8 = 80 from rfl, hO80]; exact Nat.add_le_add_left (show 80 + 8 ≤ 123 by decide) _), wa1.2.2.2.2.2.1]
  have hi0DL : i0.dataLen = s.readU64 (fromAcc + ABI.accDataLenOffset) := by
    have hDL : m2.readU64 (fromAcc + ABI.accDataLenOffset) = s.readU64 (fromAcc + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by omega)]; omega)
        (fun x hx => hAccM2 x (by unfold inSpanNat at hx; rw [ptr_add ABI.accDataLenOffset 80 (by omega)] at hx; omega))
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [u64_add_assoc, show (72 : UInt64) + 16 = 88 from rfl, hO88]; exact Nat.add_le_add_left (show 72 ≤ 88 by decide) _) (by rw [u64_add_assoc, show (72 : UInt64) + 16 = 88 from rfl, hO88]; exact Nat.add_le_add_left (show 88 + 8 ≤ 123 by decide) _), wa1.2.2.2.2.2.2.1, hDL]
  have hi0Own : i0.ownerPtr = AccountView.ownerPtr fromAcc := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [u64_add_assoc, show (72 : UInt64) + 32 = 104 from rfl, hO104]; exact Nat.add_le_add_left (show 72 ≤ 104 by decide) _) (by rw [u64_add_assoc, show (72 : UInt64) + 32 = 104 from rfl, hO104]; exact Nat.add_le_add_left (show 104 + 8 ≤ 123 by decide) _), wa1.2.2.2.2.2.2.2.2.1]
  have hi1Lam : i1.lamportsPtr = toAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _
    have h136 : (buf + 72 + 56 + 8).toNat = buf.toNat + 136 := by rw [u64_add_assoc, u64_add_assoc, show (72 : UInt64) + (56 + 8) = 136 from rfl, hO136]
    rw [memReadU64_eq_readU64, readU64_eq_of_mem_agree (s2 := a2) (Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [h136]; exact Nat.add_le_add_left (show 136 + 8 ≤ 200 by decide) buf.toNat) hBufLt64)) (fun x hx =>
      wix.2.2.2.2.2.2.2.2.2 x (fun hin => Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left (show 40 ≤ 136 by decide) buf.toNat) (h136 ▸ hx.1)) hin.2)), wa2.2.2.2.2.2.1]
  have hFL := ptr_add (b := fromAcc) ABI.accLamportsOffset 72 (by omega)
  have hTL := ptr_add (b := toAcc) ABI.accLamportsOffset 72 (by omega)
  rcases defaultCpiHandler_systemTransfer_frame_ok sMid.mem propMem inv i0 i1 [] hIsSys (by rw [hInvDLen]; decide) hInvOp hInfos
      (by rw [hi0Lam, hi1Lam]; unfold spansDisjoint; rw [hFL, hTL]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj with h | h <;> omega)
      (by rw [hi0Lam, hFL]; omega) (by rw [hi1Lam, hTL]; omega) hCall with ⟨_, _, _, hDL0, hOwn0, _, _, _, _, hFrame⟩
  have hFromOwn : accOwner s fromAcc = Pubkey.zero := by
    have h1 := (memIsZero32_iff_readPubkey sMid i0.ownerPtr).mp hOwn0
    rw [hi0Own, readPubkey_eq_of_mem_agree (s2 := s) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)
      (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [ownerPtr_toNat_of_lt (by omega)] at hx; omega))] at h1; exact h1
  exact ⟨hCpiP.trans hMidMeta.2.1, hCallerP.trans hMidMeta.2.2.1, hSlotP.trans hMidMeta.2.2.2,
    by unfold StackStep; rw [hSpP, hMidMeta.1, hbNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    hi0DL.symm.trans hDL0, hFromOwn, fun x hx hNF hNT => by
      rw [hMemP x, hFrame x (fun h => h.elim (fun h1 => hNF (hi0Lam ▸ h1)) (fun h2 => hNT (hi1Lam ▸ h2))), ite_self]; exact hMidOutAcc x hx⟩

/-! ===========================================================================
    SECTION 3: NON-SPL HANDLER SUMMARIES (Ops `5, 4, 2, 0`)
    =========================================================================== -/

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
  have h2 : 2 < metas.length := by omega
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key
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
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hdV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hfV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz])
  have hCall := bind_loadU64_ok hCall
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s1, hs1, hCall⟩; rw [storeU64_ok_iff] at hs1
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s2, hs2, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s3, hs3, hCall⟩; rw [storeU32_ok_iff] at hs3
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s4, hs4, hCall⟩; rw [storeU8_ok_iff] at hs4
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s5, hs5, hCall⟩; rw [storeU64_ok_iff] at hs5
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s6, hs6, hs7⟩
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  have hP0D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hP1D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hFD : fData.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 := hP1D
  have hFNW : fData.toNat + 976 ≤ 2 ^ 64 := by
    have hS : PflOff.size.toNat = 976 := rfl; have h2 := hfV.2; change fData.toNat + PflOff.size.toNat < 2 ^ 64 at h2; omega
  have hZW := zeroWordsLoop_writesWithin fData 0 (PflOff.size >>> 3)
    (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); omega) (by decide) s1 () s2 hs2
  have hPC6 := pubkeyCopy_ok_spec _ _ s5 s6 (by rw [ptr_add (b := fData) PflOff.dex 24 (by omega)]; omega)
    (by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.2.1; omega) hs6
  have hPC7 := pubkeyCopy_ok_spec _ _ s6 sPost (by rw [ptr_add (b := fData) PflOff.owner 56 (by omega)]; omega)
    (by rw [keyPtr_toNat_of_lt (by have := hI2.2.1; omega)]; have := hI2.2.1; omega) hs7
  have hD80 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.nextPortfolioId 80 (by have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega)
  have hMemOut : ∀ x : UInt64,
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextPortfolioId) 8 x →
      ¬ inSpanNat fData 976 x → sPost.mem x = sPre.mem x := fun x hND hNF => by
    have hxO : x.toNat < fData.toNat ∨ fData.toNat + 976 ≤ x.toNat := by unfold inSpanNat at hNF; omega
    rw [hPC7.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := fData) PflOff.owner 56 (by omega)]; omega) (by rw [ptr_add (b := fData) PflOff.owner 56 (by omega)]; omega) hxO),
        hPC6.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := fData) PflOff.dex 24 (by omega)]; omega) (by rw [ptr_add (b := fData) PflOff.dex 24 (by omega)]; omega) hxO),
        w64_mem_out_off x hs5 hFNW (by decide) hxO, w8_mem_out_off x hs4 hFNW (by decide) hxO,
        w32_mem_out_off x hs3 hFNW (by decide) hxO,
        hZW x (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); rw [this]; exact hNF),
        hs1, mem_writeU64_outside_span _ _ x _ (by rw [hD80]; have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega) hND]
  have hOut1_of_0 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty k0).data.size x → ¬ inSpanNat fData 976 x := fun x hx hin =>
    inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
      (slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin) hx
  have hOut0_of_1 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty k1).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextPortfolioId) 8 x := fun x hx hin =>
    inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0
      (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin) hx
  have hHdr0 := slot_hdr_agree_of_memOut hB h0 hnd0 fun x hx =>
    hMemOut x (by unfold inSpanNat at hx; unfold inSpan; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; rw [hD80, hP0D]; omega)
      (hOut1_of_0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; omega))
  have hHdr1 := slot_hdr_agree_of_memOut hB h1 hnd1 fun x hx =>
    hMemOut x (hOut0_of_1 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)] at hx; omega))
      (by unfold inSpanNat at hx ⊢; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)] at hx; omega)
  obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, hdPByte, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hWrt0 hHdr0.1 hHdr0.2
  obtain ⟨fPost, hfPost, hfPOwn, hfPSz, _, _, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 fPre hB hfPre 1 h1 rfl hnd1 hWrt1 hHdr1.1 hHdr1.2
  have hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 80 ∨ 88 ≤ i) → byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    apply slot_byte_eq_of_mem_agree hB h0 rfl hnd0 hdPre hdPByte hi
    have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (k := i) (by rw [hdSz] at hi; have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega)
    exact hMemOut _ (by unfold inSpan; rw [hD80, hAi]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (hOut1_of_0 _ (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (Nat.le_refl _) _ ⟨by change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat ≤ _; rw [hAi]; omega, by change _ < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + _; rw [hAi, hOr0]; omega⟩))
  have hdPostLive : isLiveDexAcct df.percProgId dPost :=
    ⟨hdPOwn.trans hdOwn, hdPSz.trans hdSz, by
      unfold acctMagic; rw [Spec.byteArrayReadU32_eq_of_bytes fun j hj => hdByteEq (0 + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by omega))]; exact hdMag⟩
  have hNotLiveF := not_live_of_magic0 df.percProgId hfMag
  have hdNotMkt : ¬ isLiveMktAcct df.percProgId dPost := fun h => absurd (hdPostLive.2.2.symm.trans h.2.2) (by decide)
  have hdNotIns : ¬ isLiveInsAcct df.percProgId dPost := fun h => absurd (hdPostLive.2.2.symm.trans h.2.2) (by decide)
  have hfNotMkt : ¬ isLiveMktAcct df.percProgId fPost := fun h => by have := h.2.1; rw [hfPSz, hfSz] at this; exact absurd this (by decide)
  have hfNotIns : ¬ isLiveInsAcct df.percProgId fPost := fun h => by have := h.2.1; rw [hfPSz, hfSz] at this; exact absurd this (by decide)
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x _ hNo =>
    hMemOut x (fun hin => hNo 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hNo 1 h1 hnd1 (Or.inr rfl) (slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (fun hCons => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdLive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      have hvNotD : ¬ DirtyKeys df.vaultTokKey := by
        rintro (h | h)
        · rw [h, hdPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hdSz] at this; exact absurd this (by decide)
        · rw [h, hfPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hfSz] at this; exact absurd this (by decide)
      have hvPost := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotD hvA
      by_cases hEq : df.dexKey = k0
      · rw [hEq, hdPre] at hdA; cases hdA
        have hEqB : ∀ off : Nat, off + 8 ≤ 128 → 88 ≤ off → byteArrayReadU64 dPost.data off = byteArrayReadU64 dPre.data off :=
          fun off hfit hout => Spec.byteArrayReadU64_eq_of_bytes fun j hj => hdByteEq (off + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inr (by omega))
        have hEqPk : ∀ off : Nat, off + 32 ≤ 80 → byteArrayReadPubkey dPost.data off = byteArrayReadPubkey dPre.data off :=
          fun off hfit => Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hdByteEq (off + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by omega))
        exact ⟨hVT, dPost, vA, by rw [hEq]; exact hdPost, hdPostLive, by unfold acctDexQuoteMint; rw [hEqPk _ (by decide)]; exact hQM,
          by unfold acctDexVaultPda; rw [hEqPk _ (by decide)]; exact hVP,
          by unfold acctDexFourBuckets acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards acctDexVaultBalance
             rw [hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide)]; exact h4B,
          hvPost, hvSpl, hvM, hvO, hvD, by unfold acctDexVaultBalance; rw [hEqB _ (by decide) (by decide)]; exact hLe⟩
      · have hdNotD : ¬ DirtyKeys df.dexKey := by
          rintro (h | h); exact hEq h; rw [h, hfPre] at hdA; cases hdA; exact hNotLiveF.1 hdLive
        exact ⟨hVT, dA, vA, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotD hdA,
          hdLive, hQM, hVP, h4B, hvPost, hvSpl, hvM, hvO, hvD, hLe⟩)
    (receiptsBounded_of_dirty_no_ins df c metas signers ix sPost DirtyKeys hB hMem
      (fun _ _ hd h2 hL => hd.elim (fun h => by rw [h, hdPost] at h2; cases h2; exact hdNotIns hL) (fun h => by rw [h, hfPost] at h2; cases h2; exact hfNotIns hL))
      (fun _ _ hd h1 hM =>
        hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; exact hM.elim (fun h => absurd (hdMag.symm.trans h.2.2) (by decide)) (fun h => absurd (hdMag.symm.trans h.2.2) (by decide)))
          (fun h => by rw [h, hfPre] at h1; cases h1; exact hM.elim hNotLiveF.2.1 hNotLiveF.2.2.2.2))
      (fun _ _ hd h2 hL => hd.elim (fun h => by rw [h, hdPost] at h2; cases h2; exact hdNotMkt hL) (fun h => by rw [h, hfPost] at h2; cases h2; exact hfNotMkt hL)))
    (fun hd a1 a2 h1 h2 hL1 => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2
        exact ⟨hdPostLive, fun i hi => hdByteEq i (by unfold DexBirthFrozenOff at hi; rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by unfold DexBirthFrozenOff at hi; omega))⟩
      · rw [h, hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.1)
    (fun _ _ _ hd h1 _ hL1 _ => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.1)
    (fun _ _ hd h1 hC => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hC.2.2) (by decide)
      · rw [h, hfPre] at h1; cases h1; exact absurd hC hNotLiveF.2.2.2.2)
    (fun _ _ hd h1 hL _ => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL.2.2) (by decide)
      · rw [h, hfPre] at h1; cases h1; exact absurd hL hNotLiveF.2.2.1)
    (fun _ _ hd h1 hL _ => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL.2.2) (by decide)
      · rw [h, hfPre] at h1; cases h1; exact absurd hL hNotLiveF.2.2.2.1)
    (fun _ _ _ hd _ h1 _ hL1 _ _ _ => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.1)
    (fun _ _ _ hd _ h2 _ _ hL2 => hd.elim (fun h => by rw [h, hdPost] at h2; cases h2; exact absurd hL2 hdNotMkt) (fun h => by rw [h, hfPost] at h2; cases h2; exact absurd hL2 hfNotMkt))
    (fun _ _ _ hd _ h2 _ _ hL2 => hd.elim (fun h => by rw [h, hdPost] at h2; cases h2; exact absurd hL2 hdNotMkt) (fun h => by rw [h, hfPost] at h2; cases h2; exact absurd hL2 hfNotMkt))
    (fun _ _ _ hd h1 _ hL1 _ _ => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.1)
    (fun _ _ hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, _, _⟩
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.2.1)
    (fun _ _ hd h1 hL1 => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.1)
    (fun _ _ hd hNone _ => hd.elim (fun h => by rw [h, hdPre] at hNone; cases hNone) (fun h => by rw [h, hfPre] at hNone; cases hNone))

/-! #### 3.2 Op 4 (`UpdateOracle`) — Compiled `ChainStepSummary` (360 B `Market`, 3-arg `checkFundingCfg`) -/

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
  have hS : MktOff.size.toNat = 360 := rfl
  have hOff : ∀ c : UInt64, c.toNat ≤ 360 → (mData + c).toNat = mData.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by have := hm.2; omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases h with h | h | h | h | h | h | ⟨_, rfl⟩
  · unfold inSpan at h; rw [hOff MktOff.markPrice (by decide), h8] at h; have : MktOff.markPrice.toNat = 80 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpan at h; rw [hOff MktOff.lastOracleSlot (by decide), h8] at h; have : MktOff.lastOracleSlot.toNat = 88 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpan at h; rw [hOff MktOff.lastRampSlot (by decide), h8] at h; have : MktOff.lastRampSlot.toNat = 120 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpan at h; rw [hOff MktOff.kLong (by decide), h8] at h; have : MktOff.kLong.toNat = 256 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpan at h; rw [hOff MktOff.kShort (by decide), h8] at h; have : MktOff.kShort.toNat = 264 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpan at h; rw [hOff MktOff.premiumEwma (by decide), h8] at h; have : MktOff.premiumEwma.toNat = 352 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpanNat; rw [hOff MktOff.deficitMode (by decide)]; have : MktOff.deficitMode.toNat = 5 := rfl; exact ⟨by omega, by omega⟩

private theorem updateOracleWriteSet_not_at {mData : UInt64} {isEmpty : Bool}
    (hm : MktPtrValid mData) (i : Nat) (hi : i < 360)
    (hOut : ¬ (80 ≤ i ∧ i < 96) ∧ ¬ (120 ≤ i ∧ i < 128) ∧ ¬ (256 ≤ i ∧ i < 272) ∧ ¬ (352 ≤ i ∧ i < 360))
    (hDef : isEmpty = true → i ≠ 5) :
    ¬ UpdateOracleWriteSet mData isEmpty (mData + UInt64.ofNat i) := by
  have hS : MktOff.size.toNat = 360 := rfl
  have hAi := u64_add_ofNat_toNat_noWrap (a := mData) (k := i) (by have := hm.2; omega)
  have hOff : ∀ c : UInt64, c.toNat ≤ 360 → (mData + c).toNat = mData.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by have := hm.2; omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rintro (h | h | h | h | h | h | ⟨hE, hEq⟩)
  · unfold inSpan at h; rw [hOff MktOff.markPrice (by decide), hAi, h8] at h; have : MktOff.markPrice.toNat = 80 := rfl; omega
  · unfold inSpan at h; rw [hOff MktOff.lastOracleSlot (by decide), hAi, h8] at h; have : MktOff.lastOracleSlot.toNat = 88 := rfl; omega
  · unfold inSpan at h; rw [hOff MktOff.lastRampSlot (by decide), hAi, h8] at h; have : MktOff.lastRampSlot.toNat = 120 := rfl; omega
  · unfold inSpan at h; rw [hOff MktOff.kLong (by decide), hAi, h8] at h; have : MktOff.kLong.toNat = 256 := rfl; omega
  · unfold inSpan at h; rw [hOff MktOff.kShort (by decide), hAi, h8] at h; have : MktOff.kShort.toNat = 264 := rfl; omega
  · unfold inSpan at h; rw [hOff MktOff.premiumEwma (by decide), hAi, h8] at h; have : MktOff.premiumEwma.toNat = 352 := rfl; omega
  · have hN := congrArg UInt64.toNat hEq; rw [hAi, hOff MktOff.deficitMode (by decide)] at hN
    have : MktOff.deficitMode.toNat = 5 := rfl; exact hDef hE (by omega)

private theorem updateOracle_tail_spec (mData : Ptr) (isEmpty : Bool)
    (curSlot newPrice oldPrice oiL oiS rL rS effFundE6 : UInt64) (effFundSign : UInt8)
    (s1 sPost : SvmState) (hm : MktPtrValid mData) (hSp1 : StackRoom s1 160)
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
  let W := MemStackOr (UpdateOracleWriteSet mData isEmpty)
  have hK : ∀ (o v : UInt64) (st st' : SvmState), (o = MktOff.kLong ∨ o = MktOff.kShort) →
      (Program.addU64At mData o v st = .ok () st' ∨ Program.subU64At mData o v st = .ok () st') →
      memEqOutside st'.mem st.mem W ∧ st'.stackSp = st.stackSp := fun o v st st' ho h => by
    have hNW : (mData + o).toNat + 8 ≤ 2 ^ 64 := by
      rcases ho with rfl | rfl
      · exact (hm.off_noWrap (off := MktOff.kLong) (w := 8) (by decide) (by decide)).2.1
      · exact (hm.off_noWrap (off := MktOff.kShort) (w := 8) (by decide) (by decide)).2.1
    have hIn : ∀ x, inSpan (mData + o) 8 x → W x := fun x hx =>
      Or.inr (by rcases ho with rfl | rfl; exact Or.inr (Or.inr (Or.inr (Or.inl hx))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
    rcases h with hA | hS
    · rcases (prog_addU64At_ok_iff mData o v st st').mp hA with ⟨_, rfl⟩
      exact ⟨fun x hx => mem_writeU64_outside_span _ _ x _ hNW (fun hin => hx (hIn x hin)), rfl⟩
    · rcases (prog_subU64At_ok_iff mData o v st st').mp hS with ⟨_, rfl⟩
      exact ⟨fun x hx => mem_writeU64_outside_span _ _ x _ hNW (fun hin => hx (hIn x hin)), rfl⟩
  have hMD : ∀ (a b d q : UInt64) (st st' : SvmState), StackRoom st 8 →
      (Math.mulDiv64 a b d st = .ok q st' ∨ Math.mulDiv64Ceil a b d st = .ok q st') →
      memEqOutside st'.mem st.mem W ∧ StackStep st st' 8 := fun a b d q st st' hSp h => by
    rcases h with h1 | h2
    · have ⟨_, _, _, _, hSt, hFr, _, _⟩ := mulDiv64_full_spec a b d q st st' hSp h1
      exact ⟨memEqOutside_weaken hFr (fun _ h => Or.inl h), hSt⟩
    · have ⟨_, _, _, _, _, hSt, hFr, _, _⟩ := mulDiv64Ceil_full_spec a b d q st st' hSp h2
      exact ⟨memEqOutside_weaken hFr (fun _ h => Or.inl h), hSt⟩
  have hFinal : ∀ (s4 : SvmState),
      (do storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s4 = .ok () sPost →
      memEqOutside sPost.mem s4.mem W := fun s4 hF => by
    rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, s5, hs5, hF⟩; rw [storeU64_ok_iff] at hs5
    rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, s6, hs6, hF⟩; rw [storeU64_ok_iff] at hs6
    rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, _, hLd, hLog⟩; rw [loadU64_ok_iff] at hLd; rw [hLd.2] at hLog
    have ⟨hL, _⟩ := log64_spec _ _ _ _ _ s6 sPost hLog
    intro x hx; rw [hL, hs6, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastOracleSlot) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        hs5, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.markPrice) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inl h)))]
  have hSubAdd : ∀ (oSub oAdd aSub bSub dSub aAdd bAdd : UInt64) (usePure : Bool) (st : SvmState)
      (k : SolanaM Unit), (oSub = MktOff.kLong ∨ oSub = MktOff.kShort) → (oAdd = MktOff.kLong ∨ oAdd = MktOff.kShort) →
      StackRoom st 24 →
      (do let dkS ← if usePure then pure bSub else Math.mulDiv64Ceil aSub bSub dSub
          Program.subU64At mData oSub dkS; Program.addU64At mData oAdd (← Math.mulDiv64 aAdd bAdd ADL_ONE); k) st = .ok () sPost →
      ∃ st', memEqOutside st'.mem st.mem W ∧ StackStep st st' 16 ∧ k st' = .ok () sPost := by
    intro oSub oAdd aSub bSub dSub aAdd bAdd usePure st k hoS hoA hSp hR
    have h1 : ∃ dkS sA, memEqOutside sA.mem st.mem W ∧ StackStep st sA 8 ∧
        (do Program.subU64At mData oSub dkS; Program.addU64At mData oAdd (← Math.mulDiv64 aAdd bAdd ADL_ONE); k) sA = .ok () sPost := by
      cases usePure
      · simp only [Bool.false_eq_true, ↓reduceIte] at hR
        rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkS, sA, hC, hRest⟩
        have ⟨hW, hSt⟩ := hMD aSub bSub dSub dkS st sA (hSp.mono (by omega)) (Or.inr hC)
        exact ⟨dkS, sA, hW, hSt, hRest⟩
      · simp only [↓reduceIte] at hR
        rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkS, sA, hP, hRest⟩; rw [pure_ok_iff] at hP; rw [hP.2] at hRest
        exact ⟨dkS, st, memEqOutside_refl _ _, StackStep.refl st 8, hRest⟩
    rcases h1 with ⟨dkS, sA, hWA, hStA, hRest⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨_, sB, hS, hRest⟩
    have ⟨hWB, hSpB⟩ := hK oSub dkS sA sB hoS (Or.inr hS)
    have hRoomB : StackRoom sB 8 := by have := hStA.room_after (need := 8) (hSp.mono (by omega)); unfold StackRoom at this ⊢; rw [hSpB]; exact this
    rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨dkA, sC, hM, hRest⟩
    have ⟨hWC, hStC⟩ := hMD aAdd bAdd ADL_ONE dkA sB sC hRoomB (Or.inl hM)
    rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨_, sD, hA, hRest⟩
    have ⟨hWD, hSpD⟩ := hK oAdd dkA sC sD hoA (Or.inl hA)
    have hStB : StackStep st sB 8 := by unfold StackStep at hStA ⊢; rw [hSpB]; exact hStA
    have hStD : StackStep st sD 16 := by have := hStB.trans hStC; unfold StackStep at this ⊢; rw [hSpD]; exact this
    exact ⟨sD, memEqOutside_trans hWD (memEqOutside_trans hWC (memEqOutside_trans hWB hWA)), hStD, hRest⟩
  have hFund : ∀ (adlL adlS : UInt64) (s3 : SvmState), StackRoom s3 40 →
      (do if effFundE6 > 0 then
            if effFundSign == 0 then
              let dkL ← if rL == 0 then pure effFundE6 else Math.mulDiv64Ceil oiL effFundE6 rL
              Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS effFundE6 ADL_ONE)
            else
              let dkS ← if rS == 0 then pure effFundE6 else Math.mulDiv64Ceil oiS effFundE6 rS
              Program.subU64At mData MktOff.kShort dkS; Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL effFundE6 ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s3 = .ok () sPost →
      memEqOutside sPost.mem s3.mem W := fun adlL adlS s3 hSp3 hR => by
    by_cases hPos : effFundE6 > 0
    · simp only [hPos, ↓reduceIte] at hR
      by_cases hSgn : (effFundSign == 0) = true
      · simp only [hSgn, ↓reduceIte] at hR
        obtain ⟨s4, hW4, _, hF⟩ := hSubAdd MktOff.kLong MktOff.kShort oiL effFundE6 rL adlS effFundE6 (rL == 0) s3 _ (Or.inl rfl) (Or.inr rfl) (hSp3.mono (by omega)) hR
        exact memEqOutside_trans (hFinal s4 hF) hW4
      · simp only [hSgn, Bool.false_eq_true, ↓reduceIte] at hR
        obtain ⟨s4, hW4, _, hF⟩ := hSubAdd MktOff.kShort MktOff.kLong oiS effFundE6 rS adlL effFundE6 (rS == 0) s3 _ (Or.inr rfl) (Or.inl rfl) (hSp3.mono (by omega)) hR
        exact memEqOutside_trans (hFinal s4 hF) hW4
    · simp only [hPos, ↓reduceIte] at hR; exact hFinal s3 hR
  have hAfterNot : ∀ (s2 : SvmState), StackRoom s2 120 →
      (do let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
          let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
          if newPrice > oldPrice then
            Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diff ADL_ONE)
            let dkS ← if rS == 0 then pure diff else Math.mulDiv64Ceil oiS diff rS
            Program.subU64At mData MktOff.kShort dkS
          else if oldPrice > newPrice then
            let dkL ← if rL == 0 then pure diff else Math.mulDiv64Ceil oiL diff rL
            Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diff ADL_ONE)
          if effFundE6 > 0 then
            if effFundSign == 0 then
              let dkL ← if rL == 0 then pure effFundE6 else Math.mulDiv64Ceil oiL effFundE6 rL
              Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS effFundE6 ADL_ONE)
            else
              let dkS ← if rS == 0 then pure effFundE6 else Math.mulDiv64Ceil oiS effFundE6 rS
              Program.subU64At mData MktOff.kShort dkS; Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL effFundE6 ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s2 = .ok () sPost →
      memEqOutside sPost.mem s2.mem W := fun s2 hSp2 hR => by
    have hR := bind_loadU64_ok hR
    have hR := bind_loadU64_ok hR
    by_cases hGt : newPrice > oldPrice
    · simp only [hGt, ↓reduceIte] at hR
      rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkL, s2a, hM1, hR⟩
      have ⟨hW2a, hSt2a⟩ := hMD _ _ ADL_ONE dkL s2 s2a (hSp2.mono (by omega)) (Or.inl hM1)
      rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨_, s2b, hA1, hR⟩
      have ⟨hW2b, hSp2b⟩ := hK MktOff.kLong dkL s2a s2b (Or.inl rfl) (Or.inl hA1)
      have hRoom2b : StackRoom s2b 100 := by have := hSt2a.room_after (need := 100) (hSp2.mono (by omega)); unfold StackRoom at this ⊢; rw [hSp2b]; exact this
      have h2c : ∃ dkS s2c, memEqOutside s2c.mem s2b.mem W ∧ StackStep s2b s2c 8 ∧
          (do Program.subU64At mData MktOff.kShort dkS
              if effFundE6 > 0 then
                if effFundSign == 0 then
                  let dkL ← if rL == 0 then pure effFundE6 else Math.mulDiv64Ceil oiL effFundE6 rL
                  Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 (s2.readU64 (mData + MktOff.adlShort)) effFundE6 ADL_ONE)
                else
                  let dkS ← if rS == 0 then pure effFundE6 else Math.mulDiv64Ceil oiS effFundE6 rS
                  Program.subU64At mData MktOff.kShort dkS; Program.addU64At mData MktOff.kLong (← Math.mulDiv64 (s2.readU64 (mData + MktOff.adlLong)) effFundE6 ADL_ONE)
              storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
              log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s2c = .ok () sPost := by
        split at hR
        · next hRS =>
          rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkS, s2c, hP, hR⟩; rw [pure_ok_iff] at hP; rw [hP.2] at hR
          exact ⟨dkS, s2b, memEqOutside_refl _ _, StackStep.refl s2b 8, by simp only [hRS, ↓reduceIte]; exact hR⟩
        · next hRS =>
          rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkS, s2c, hC1, hR⟩
          have ⟨hW, hSt⟩ := hMD _ _ rS dkS s2b s2c (hRoom2b.mono (by omega)) (Or.inr hC1)
          exact ⟨dkS, s2c, hW, hSt, by simp only [hRS]; exact hR⟩
      rcases h2c with ⟨dkS, s2c, hW2c, hSt2c, hR⟩
      rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨_, s3, hS1, hR⟩
      have ⟨hW3, hSp3⟩ := hK MktOff.kShort dkS s2c s3 (Or.inr rfl) (Or.inr hS1)
      have hRoom3 : StackRoom s3 40 := by have := hSt2c.room_after (need := 40) (hRoom2b.mono (by omega)); unfold StackRoom at this ⊢; rw [hSp3]; exact this
      exact memEqOutside_trans (hFund _ _ s3 hRoom3 hR) (memEqOutside_trans hW3 (memEqOutside_trans hW2c (memEqOutside_trans hW2b hW2a)))
    · simp only [hGt, ↓reduceIte] at hR
      by_cases hLt : oldPrice > newPrice
      · simp only [hLt, ↓reduceIte] at hR
        obtain ⟨s3, hW3, hSt3, hR⟩ := hSubAdd MktOff.kLong MktOff.kShort oiL (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) rL
          (s2.readU64 (mData + MktOff.adlShort)) (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) (rL == 0) s2 _ (Or.inl rfl) (Or.inr rfl) (hSp2.mono (by omega)) hR
        exact memEqOutside_trans (hFund _ _ s3 (hSt3.room_after (need := 40) (hSp2.mono (by omega))) hR) hW3
      · simp only [hLt, ↓reduceIte] at hR; exact hFund _ _ s2 (hSp2.mono (by omega)) hR
  by_cases hOi : (if oiL > oiS then oiL else oiS) > 0
  · simp only [hOi, ↓reduceIte] at hOk
    rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨curNot, s2a, hMul, hOk⟩
    have ⟨hW2a, hSt2a⟩ := hMD _ _ POS_SCALE curNot s1 s2a (hSp1.mono (by omega)) (Or.inr hMul)
    exact memEqOutside_trans (hAfterNot s2a (hSt2a.room_after (need := 120) (hSp1.mono (by omega))) (bind_require_ok hOk).2) hW2a
  · simp only [hOi, ↓reduceIte] at hOk; exact hAfterNot s1 (hSp1.mono (by omega)) hOk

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
  have hSp0 : StackRoom sPre 256 := ⟨by change 256 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  unfold Program.handleUpdateOracle at hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨mkt, oracleAuth, ixS, pid⟩, s0, hP, hCall⟩
  rcases hv.parseStrict2_ok hP with ⟨rfl, hLen2, rfl, rfl, rfl, rfl, hnd0, _⟩
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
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
  have hCall := bind_loadU8_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨curSlot, sCk, hCk, hCall⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sCk (hSp0.mono (by omega)) hCk
  have hRoomCk : StackRoom sCk 215 := hStCk.room_after (need := 215) (hSp0.mono (by omega))
  have hCall := bind_loadU64_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU8_ok hCall
  have hCall := bind_loadU64_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let isEmpty := (sCk.readU64 (mData + MktOff.oiLong) == 0 && sCk.readU64 (mData + MktOff.oiShort) == 0 &&
                  sCk.readU64 (mData + MktOff.rawBasisLong) == 0 && sCk.readU64 (mData + MktOff.rawBasisShort) == 0)
  have hMPre : ∀ off : UInt64, off.toNat + 8 ≤ 360 → sCk.readU64 (mData + off) = byteArrayReadU64 mPre.data off.toNat := fun off ho => by
    have hS : MktOff.size.toNat = 360 := rfl
    have hNW := (hm.off_noWrap (off := off) (w := 8) (by omega) (by decide)).2.1
    have hOff := (hm.off_noWrap (off := off) (w := 8) (by omega) (by decide)).1
    have hEq := readU64_eq_of_mem_agree (s1 := sCk) (s2 := sPre) hNW fun x hx =>
      hAccCk x (by unfold inSpanNat at hx; have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); have := hm.1; omega)
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 off.toNat (by rw [hOr0, hmSz]; omega)
    rw [hOr0, UInt64.ofNat_toNat] at hPre; exact hEq.trans hPre
  have hBranch : memEqOutside sPost.mem sCk.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) ∧
      (isEmpty = true → sPost.readU8 (mData + MktOff.deficitMode) = 0 ∨ sPost.readU8 (mData + MktOff.deficitMode) = sPre.readU8 (mData + MktOff.deficitMode)) := by
    let W := MemStackOr (UpdateOracleWriteSet mData isEmpty)
    by_cases hE : isEmpty = true
    · have hE' := hE; dsimp only [isEmpty, mData, specs] at hE'
      simp only [hE', ↓reduceIte] at hCall
      have ⟨_, hCall⟩ := bind_require_ok hCall
      rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, s1, hs1, hCall⟩; rw [storeU64_ok_iff] at hs1
      have hCall := bind_loadU64_ok hCall
      rcases do_if_jp_ok hCall with ⟨s2, hs2, hCall⟩
      rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, s3, hs3, hTail⟩; rw [storeU64_ok_iff] at hs3
      have hS1 : memEqOutside s1.mem sCk.mem W ∧ s1.stackSp = sCk.stackSp :=
        ⟨fun x hx => by rw [hs1]; exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
         (w64_meta hs1).1⟩
      have hS2 : memEqOutside s2.mem s1.mem W ∧ s2.stackSp = s1.stackSp ∧
          (s2.readU8 (mData + MktOff.deficitMode) = 0 ∨ s2.readU8 (mData + MktOff.deficitMode) = sPre.readU8 (mData + MktOff.deficitMode)) := by
        rcases ite_pure_ok_iff.mp hs2 with ⟨_, hW⟩ | ⟨_, rfl⟩
        · rw [storeU8_ok_iff] at hW
          refine ⟨fun x hx => by rw [hW]; exact mem_writeU8_ne _ _ x _ (fun he => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hE, he⟩)))))))),
            (w8_meta hW).1, Or.inl (by rw [hW, readU8_writeU8_same])⟩
        · refine ⟨memEqOutside_refl _ _, rfl, Or.inr ?_⟩
          have hD5 := (hm.off_noWrap (off := MktOff.deficitMode) (w := 1) (by decide) (by decide)).1
          have h120 := (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).1
          change s2.mem _ = sPre.mem _
          rw [hs1, mem_writeU64_outside_span _ _ _ _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1
                (by unfold inSpan; rw [hD5, h120]; have : MktOff.deficitMode.toNat = 5 := rfl; have : MktOff.lastRampSlot.toNat = 120 := rfl; omega),
              hAccCk _ (by change ¬ ((AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.deficitMode).toNat < STACK_MEM_HI.toNat); rw [hD5]; have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); have := hm.1; omega)]
      have hS3 : memEqOutside s3.mem s2.mem W ∧ s3.stackSp = s2.stackSp :=
        ⟨fun x hx => by rw [hs3]; exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
         (w64_meta hs3).1⟩
      have hRoom3 : StackRoom s3 160 := by unfold StackRoom; rw [hS3.2, hS2.2.1, hS1.2]; exact hRoomCk.mono (by omega)
      have hTailM := updateOracle_tail_spec mData isEmpty _ _ _ _ _ _ _ _ _ s3 sPost hm hRoom3 hTail
      refine ⟨memEqOutside_trans hTailM (memEqOutside_trans hS3.1 (memEqOutside_trans hS2.1 hS1.1)), fun _ => ?_⟩
      have hD5 := (hm.off_noWrap (off := MktOff.deficitMode) (w := 1) (by decide) (by decide)).1
      have h352 := (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).1
      have hTailM0 := updateOracle_tail_spec mData false _ _ _ _ _ _ _ _ _ s3 sPost hm hRoom3 hTail
      have hEqD : sPost.readU8 (mData + MktOff.deficitMode) = s2.readU8 (mData + MktOff.deficitMode) := by
        change sPost.mem _ = s2.mem _
        rw [hTailM0 _ (by rintro (hSt | hW); · rw [hD5] at hSt; have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); have := hm.1; omega
                          · exact updateOracleWriteSet_not_at (isEmpty := false) hm 5 (by decide) (by omega) (fun h => by cases h) hW),
            hs3, mem_writeU64_outside_span _ _ _ _ (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).2.1
              (by unfold inSpan; rw [hD5, h352]; have : MktOff.deficitMode.toNat = 5 := rfl; have : MktOff.premiumEwma.toNat = 352 := rfl; omega)]
      rw [hEqD]; exact hS2.2.2
    · have hE' := hE; dsimp only [isEmpty, mData, specs] at hE'
      rw [ite_eq_right_iff.mpr (fun h => absurd h hE')] at hCall
      have hCall := bind_loadU64_ok hCall
      rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨maxAllowed, s1, hMul, hCall⟩
      have ⟨_, _, _, _, hSt1, hFr1, _, _⟩ := mulDiv64_full_spec _ _ BPS_DEN maxAllowed sCk s1 (hRoomCk.mono (by omega)) hMul
      have hRoom1 : StackRoom s1 200 := hSt1.room_after (need := 200) (hRoomCk.mono (by omega))
      have hCall := bind_loadU64_ok hCall
      have hRest : memEqOutside sPost.mem s1.mem W := by
        by_cases hCfg : (s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.fundingCfg) != 0) = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd hCfg h)] at hCall
          have ⟨_, hCall⟩ := bind_require_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
          have hCall := bind_loadU64_ok hCall
          rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, s1c, hChkF, hCall⟩
          have ⟨hs1c, _⟩ := kernel_checkFundingCfg_spec _ _ _ s1 s1c hChkF; subst s1c
          have hCall := bind_loadU64_ok hCall
          have hCall := bind_loadU64_ok hCall
          rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨fs, fe, nextPrem⟩, s1f, hComp, hCall⟩
          have ⟨hAccF, hStF, _, _⟩ := kernel_computeBuiltInFunding_spec _ _ _ _ _ fs fe nextPrem s1 s1f (hRoom1.mono (by omega)) hComp
          rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, s2, hs2, hCall⟩; rw [storeU64_ok_iff] at hs2
          have hRoom2 : StackRoom s2 168 := by have := hStF.room_after (need := 168) (hRoom1.mono (by omega)); unfold StackRoom at this ⊢; rw [(w64_meta hs2).1]; exact this
          have hW2 : memEqOutside s2.mem s1.mem W := fun x hx => by
            rw [hs2, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
                hAccF x (fun h => hx (Or.inl h))]
          rcases do_if_jp_ok hCall with ⟨s3, hs3, hTail⟩
          have hS3 : memEqOutside s3.mem s2.mem W ∧ s3.stackSp = s2.stackSp := by
            rcases ite_pure_ok_iff.mp hs3 with ⟨_, hW⟩ | ⟨_, rfl⟩
            · rw [storeU64_ok_iff] at hW
              exact ⟨fun x hx => by rw [hW]; exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                     (w64_meta hW).1⟩
            · exact ⟨memEqOutside_refl _ _, rfl⟩
          have hRoom3 : StackRoom s3 160 := by unfold StackRoom; rw [hS3.2]; exact hRoom2.mono (by omega)
          exact memEqOutside_trans (updateOracle_tail_spec mData isEmpty _ _ _ _ _ _ _ _ _ s3 sPost hm hRoom3 hTail) (memEqOutside_trans hS3.1 hW2)
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hCfg)] at hCall
          rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
          have ⟨_, hCall⟩ := bind_require_ok hCall
          rcases do_if_jp_ok hCall with ⟨s3, hs3, hTail⟩
          have hS3 : memEqOutside s3.mem s1.mem W ∧ s3.stackSp = s1.stackSp := by
            rcases ite_pure_ok_iff.mp hs3 with ⟨_, hW⟩ | ⟨_, rfl⟩
            · rw [storeU64_ok_iff] at hW
              exact ⟨fun x hx => by rw [hW]; exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                     (w64_meta hW).1⟩
            · exact ⟨memEqOutside_refl _ _, rfl⟩
          have hRoom3 : StackRoom s3 160 := by unfold StackRoom; rw [hS3.2]; exact hRoom1.mono (by omega)
          exact memEqOutside_trans (updateOracle_tail_spec mData isEmpty _ _ _ _ _ _ _ _ _ s3 sPost hm hRoom3 hTail) hS3.1
      exact ⟨memEqOutside_trans hRest (memEqOutside_weaken hFr1 (fun _ h => Or.inl h)), fun h => absurd h hE⟩
  rcases hBranch with ⟨hPostMem, hDefEmpty⟩
  have hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ UpdateOracleWriteSet mData isEmpty x → sPost.mem x = sPre.mem x := fun x hx hNW => by
    have hNotSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); omega
    rw [hPostMem x (fun h => h.elim hNotSt hNW), hAccCk x hNotSt]
  have hP0D : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hMD : mData.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := hP0D
  have hHdr0 := slot_hdr_agree_of_memOut hB h0 hnd0 fun x hx =>
    hMemOut x (by unfold inSpanNat at hx; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; have := hI0.1; omega)
      (fun h => by have hs := updateOracleWriteSet_sub_mkt hm h; unfold inSpanNat at hx hs; rw [hMD] at hs; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; omega)
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 mPre hB hmPre 0 h0 rfl hnd0 hWrt0 hHdr0.1 hHdr0.2
  have hmByteEq : ∀ i : Nat, i < 360 →
      (¬ (80 ≤ i ∧ i < 96) ∧ ¬ (120 ≤ i ∧ i < 128) ∧ ¬ (256 ≤ i ∧ i < 272) ∧ ¬ (352 ≤ i ∧ i < 360)) →
      (isEmpty = true → i ≠ 5) → byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hout hdef => by
    apply slot_byte_eq_of_mem_agree hB h0 rfl hnd0 hmPre hmPByte (by rw [hmSz]; exact hi)
    have hAi := u64_add_ofNat_toNat_noWrap (a := mData) (k := i) (by have : MktOff.size.toNat = 360 := rfl; have h2 := hm.2; change mData.toNat + MktOff.size.toNat < 2 ^ 64 at h2; omega)
    exact hMemOut _ (by change ACC_MEM_LO.toNat ≤ (mData + UInt64.ofNat i).toNat; rw [hAi, hMD]; have := hI0.1; omega)
      (updateOracleWriteSet_not_at hm i hi hout hdef)
  have hmPostU64 : ∀ off : Nat, off + 8 ≤ 360 →
      (∀ j < 8, ¬ (80 ≤ off + j ∧ off + j < 96) ∧ ¬ (120 ≤ off + j ∧ off + j < 128) ∧ ¬ (256 ≤ off + j ∧ off + j < 272) ∧ ¬ (352 ≤ off + j ∧ off + j < 360) ∧ off + j ≠ 5) →
      byteArrayReadU64 mPost.data off = byteArrayReadU64 mPre.data off := fun off hfit h =>
    Spec.byteArrayReadU64_eq_of_bytes fun j hj => hmByteEq (off + j) (by omega) ⟨(h j hj).1, (h j hj).2.1, (h j hj).2.2.1, (h j hj).2.2.2.1⟩ (fun _ => (h j hj).2.2.2.2)
  have hmPostLive : isLiveMktAcct df.percProgId mPost :=
    ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, by
      unfold acctMagic; rw [Spec.byteArrayReadU32_eq_of_bytes fun j hj => hmByteEq (0 + j) (by omega) (by omega) (fun _ => by omega)]; exact hmMag⟩
  have hmPostDef0 : acctMktDeficitMode mPre = 0 → acctMktDeficitMode mPost = 0 := fun hD0 => by
    by_cases hE : isEmpty = true
    · unfold acctMktDeficitMode
      rw [hmPByte MktOff.deficitMode.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.deficitMode.toNat = MktOff.deficitMode from rfl]
      rcases hDefEmpty hE with h0 | hEq
      · exact h0
      · have hPre := serializeTx_slot_readU8 c metas signers ix df.percProgId hB h0 hnd0 MktOff.deficitMode.toNat (by rw [hOr0, hmSz]; decide)
        rw [hOr0, show UInt64.ofNat MktOff.deficitMode.toNat = MktOff.deficitMode from rfl] at hPre
        exact hEq.trans (hPre.trans hD0)
    · exact (hmByteEq MktOff.deficitMode.toNat (by decide) (by have : MktOff.deficitMode.toNat = 5 := rfl; omega) (fun h => absurd h hE)).trans hD0
  have hmNotDex : ¬ isLiveDexAcct df.percProgId mPre := fun h => absurd (hmMag.symm.trans h.2.2) (by decide)
  have hmNotPfl : ¬ isLivePflAcct df.percProgId mPre := fun h => absurd (hmMag.symm.trans h.2.2) (by decide)
  have hmNotInsPre : ¬ isLiveInsAcct df.percProgId mPre := fun h => absurd (hmMag.symm.trans h.2.2) (by decide)
  have hmNotInsPost : ¬ isLiveInsAcct df.percProgId mPost := fun h => absurd (hmPostLive.2.2.symm.trans h.2.2) (by decide)
  have hmNotCl : ¬ isClosedAcct df.percProgId mPre := fun h => absurd (hmMag.symm.trans h.2.2) (by decide)
  have hPostTotSh : acctMktTotalInsShares mPost = acctMktTotalInsShares mPre := hmPostU64 200 (by decide) (fun j hj => by omega)
  have hPostIns : acctMktInsurance mPost = acctMktInsurance mPre := hmPostU64 184 (by decide) (fun j hj => by omega)
  have hPostOiL : acctMktOiLong mPost = acctMktOiLong mPre := hmPostU64 208 (by decide) (fun j hj => by omega)
  have hPostOiS : acctMktOiShort mPost = acctMktOiShort mPre := hmPostU64 216 (by decide) (fun j hj => by omega)
  have hPostRL : acctMktRawBasisLong mPost = acctMktRawBasisLong mPre := hmPostU64 224 (by decide) (fun j hj => by omega)
  have hPostRS : acctMktRawBasisShort mPost = acctMktRawBasisShort mPre := hmPostU64 232 (by decide) (fun j hj => by omega)
  have hPostAL : acctMktAdlLong mPost = acctMktAdlLong mPre := hmPostU64 240 (by decide) (fun j hj => by omega)
  have hPostAS : acctMktAdlShort mPost = acctMktAdlShort mPre := hmPostU64 248 (by decide) (fun j hj => by omega)
  have hPostRP : acctMktRealizedPool mPost = acctMktRealizedPool mPre := hmPostU64 176 (by decide) (fun j hj => by omega)
  have hPostPP : acctMktTotalPosPnl mPost = acctMktTotalPosPnl mPre := hmPostU64 192 (by decide) (fun j hj => by omega)
  let DirtyKeys : Pubkey → Prop := fun k => k = k0
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    hMemOut x hx fun hin => hNo 0 h0 hnd0 rfl (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hmSz]; exact Nat.le_refl _) x (updateOracleWriteSet_sub_mkt hm hin))
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (fun hCons => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdLive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      have hdNotD : ¬ DirtyKeys df.dexKey := fun h => by rw [h, hmPre] at hdA; cases hdA; exact hmNotDex hdLive
      have hvNotD : ¬ DirtyKeys df.vaultTokKey := fun h => by rw [h, hmPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hmSz] at this; exact absurd this (by decide)
      exact ⟨hVT, dA, vA, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotD hdA,
        hdLive, hQM, hVP, h4B, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotD hvA,
        hvSpl, hvM, hvO, hvD, hLe⟩)
    (fun hAll mKey =>
      receiptPoolBounded_of_pool_shares_mono (hAll mKey)
        (fun rKey r2 hr2 hRec => commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
          (fun hEq => by subst hEq; rw [hmPost] at hr2; cases hr2; exact hmNotInsPost hRec.1) hr2 (by rw [hRec.1.2.1]; decide))
        (fun m2 hm2 hLM2 => by
          by_cases hEq : mKey = k0
          · subst hEq; rw [hmPost] at hm2; cases hm2; exact ⟨mPre, hmPre, ⟨hmOwn, hmSz, hmMag⟩, by rw [hPostTotSh]; exact Nat.le_refl _⟩
          · exact ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hEq hm2 (by rw [hLM2.2.1]; decide), hLM2, Nat.le_refl _⟩)
        (fun m1 hm1 hLC1 => by
          by_cases hEq : mKey = k0
          · subst hEq; exact ⟨mPost, hmPost, Or.inl hmPostLive⟩
          · exact ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hEq hm1, hLC1⟩))
    (fun hd a1 _ h1 _ hL => by rw [hd, hmPre] at h1; cases h1; exact absurd hL hmNotDex)
    (fun mKey a1 a2 hd h1 h2 _ _ i hi => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      unfold MktBirthFrozenOff at hi; exact hmByteEq i (by omega) (by omega) (fun _ => by omega))
    (fun k a1 hd h1 hC => by subst hd; rw [hmPre] at h1; cases h1; exact absurd hC hmNotCl)
    (fun pKey a1 hd h1 hL _ => by subst hd; rw [hmPre] at h1; cases h1; exact absurd hL hmNotPfl)
    (fun rKey a1 hd h1 hL _ => by subst hd; rw [hmPre] at h1; cases h1; exact absurd hL hmNotInsPre)
    (fun mKey a1 a2 hd _ h1 h2 _ _ _ _ => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; rw [hPostIns, hPostTotSh]; exact Nat.le_refl _)
    (fun mKey a1 a2 hd h1 h2 hNoBk1 _ _ => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      have h1' := hNoBk1 ⟨hmOwn, hmSz, hmMag⟩
      refine ⟨fun hD0 => ?_, by rw [hPostRL, hPostOiL, hPostAL]; exact h1'.2.1, by rw [hPostRS, hPostOiS, hPostAS]; exact h1'.2.2⟩
      by_cases hE : isEmpty = true
      · simp only [isEmpty, Bool.and_eq_true, beq_iff_eq] at hE
        have hOiL0 : acctMktOiLong mPre = 0 := (hMPre MktOff.oiLong (by decide)).symm.trans hE.1.1.1
        have hOiS0 : acctMktOiShort mPre = 0 := (hMPre MktOff.oiShort (by decide)).symm.trans hE.1.1.2
        have hRL0 : acctMktRawBasisLong mPre = 0 := (hMPre MktOff.rawBasisLong (by decide)).symm.trans hE.1.2
        have hRS0 : acctMktRawBasisShort mPre = 0 := (hMPre MktOff.rawBasisShort (by decide)).symm.trans hE.2
        rw [hPostOiL, hPostOiS, hPostRL, hPostRS, hPostAL, hPostAS, hOiL0, hOiS0, hRL0, hRS0]
        exact ⟨rfl, rfl, (h1'.2.1 hRL0).2, (h1'.2.2 hRS0).2⟩
      · have hDPre : acctMktDeficitMode mPre = 0 := (hmByteEq MktOff.deficitMode.toNat (by decide) (by have : MktOff.deficitMode.toNat = 5 := rfl; omega) (fun h => absurd h hE)).symm.trans hD0
        rw [hPostOiL, hPostOiS, hPostRL, hPostRS, hPostAL, hPostAS]; exact h1'.1 hDPre)
    (fun mKey a1 a2 hd h1 h2 _ hAdl1 _ => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      rw [hPostOiL, hPostOiS, hPostRL, hPostRS, hPostAL, hPostAS]; exact hAdl1 ⟨hmOwn, hmSz, hmMag⟩)
    (fun mKey a1 a2 hd h1 h2 _ _ _ => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      unfold MktValueEvent.valid MktValueEvent.zero; dsimp only; rw [hPostPP, hPostRP]; exact ⟨(fun h => by cases h), by omega⟩)
    (fun _ _ hd hAct => by subst hd; rcases hAct with ⟨a1, h1, hL1, _, _⟩; rw [hmPre] at h1; cases h1; exact absurd hL1 hmNotPfl)
    (fun m a1 hd h1 _ => by subst hd; rw [hmPre] at h1; cases h1; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ => hmPostDef0⟩)
    (fun m _ hd hNone _ => by subst hd; rw [hmPre] at hNone; cases hNone)

/-! #### 3.3 Op 2 (`CreateMarket`) — Compiled `ChainStepSummary` (360 B `Market`, 81/113/121 B ix, 0 `rewardBps`) -/

private theorem createMarket_writeMkt_spec
    (dex oracleAuth : AccountView) (mData ixPtr : Ptr) (ixLen : UInt64)
    (mid initPrice exitWindow maxStaleness imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi minMm fundingCfg : UInt64)
    (s1 sPost : SvmState) (hm : MktPtrValid mData) (hSp : StackRoom s1 48)
    (hK0NW : (AccountView.keyPtr dex).toNat + 32 ≤ 2 ^ 64)
    (hK3NW : (AccountView.keyPtr oracleAuth).toNat + 32 ≤ 2 ^ 64)
    (hIxNW : ixLen ≥ 113 → (ixPtr + 81).toNat + 32 ≤ 2 ^ 64)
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
      if ixLen ≥ 113 then
        pubkeyCopy (mData + MktOff.rewardRecipient) (ixPtr + 81)
      storeU64 mData MktOff.fundingCfg fundingCfg
      storeU64 mData MktOff.premiumEwma PREM_ZERO) s1 = .ok () sPost) :
    memEqOutside sPost.mem s1.mem (MemStackOr (inSpanNat mData MktOff.size.toNat)) ∧
    sPost.readU32 (mData + 0) = MAGIC_MARKET ∧
    sPost.readU64 (mData + MktOff.totalInsShares) = 0 ∧
    sPost.readU64 (mData + MktOff.oiLong) = 0 ∧
    sPost.readU64 (mData + MktOff.oiShort) = 0 ∧
    sPost.readU64 (mData + MktOff.rawBasisLong) = 0 ∧
    sPost.readU64 (mData + MktOff.rawBasisShort) = 0 ∧
    sPost.readU64 (mData + MktOff.adlLong) = ADL_ONE ∧
    sPost.readU64 (mData + MktOff.adlShort) = ADL_ONE := by
  have hS : MktOff.size.toNat = 360 := rfl
  have hNW : mData.toNat + 360 ≤ 2 ^ 64 := by have := hm.2; omega
  have hOff : ∀ c : UInt64, c.toNat < 360 → (mData + c).toNat = mData.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, z0, hz0, k⟩
  have hZW := zeroWordsLoop_writesWithin mData 0 (MktOff.size >>> 3) (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 360 := (by decide); omega) (by decide) s1 () z0 hz0
  have hZBytes := zeroWordsLoop_zero_bytes mData 0 (MktOff.size >>> 3) (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 360 := (by decide); omega) (by decide) s1 z0 hz0
  have hZSp := (zeroWordsLoop_preserves_meta mData 0 (MktOff.size >>> 3) s1 z0 hz0).1
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t1, ht1, k⟩; rw [storeU32_ok_iff] at ht1
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t2, ht2, k⟩; rw [storeU8_ok_iff] at ht2
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t3, ht3, k⟩; rw [storeU64_ok_iff] at ht3
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t4, ht4, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t5, ht5, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t6, ht6, k⟩; rw [storeU64_ok_iff] at ht6
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨clk, t6c, hClk, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t7, ht7, k⟩; rw [storeU64_ok_iff] at ht7
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t8, ht8, k⟩; rw [storeU64_ok_iff] at ht8
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t9, ht9, k⟩; rw [storeU64_ok_iff] at ht9
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t10, ht10, k⟩; rw [storeU64_ok_iff] at ht10
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t11, ht11, k⟩; rw [storeU64_ok_iff] at ht11
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t12, ht12, k⟩; rw [storeU64_ok_iff] at ht12
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t13, ht13, k⟩; rw [storeU64_ok_iff] at ht13
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t14, ht14, k⟩; rw [storeU64_ok_iff] at ht14
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t15, ht15, k⟩; rw [storeU64_ok_iff] at ht15
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t16, ht16, k⟩; rw [storeU64_ok_iff] at ht16
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t17, ht17, k⟩; rw [storeU64_ok_iff] at ht17
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t18, ht18, k⟩; rw [storeU64_ok_iff] at ht18
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t19, ht19, k⟩; rw [storeU64_ok_iff] at ht19
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t20, ht20, k⟩; rw [storeU64_ok_iff] at ht20
  rcases do_if_jp_ok k with ⟨t21, ht21, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t22, ht22, ht23⟩; rw [storeU64_ok_iff] at ht22; rw [storeU64_ok_iff] at ht23
  have hPC4 := pubkeyCopy_ok_spec _ _ t3 t4 (by rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega) hK0NW ht4
  have hPC5 := pubkeyCopy_ok_spec _ _ t4 t5 (by rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega) hK3NW ht5
  have hSp6 : StackRoom t6 41 := by
    have hE : t6.stackSp = s1.stackSp := by rw [(w64_meta ht6).1, hPC5.1, hPC4.1, (w64_meta ht3).1, (w8_meta ht2).1, (w32_meta ht1).1, hZSp]
    unfold StackRoom; rw [hE]; exact ⟨by have := hSp.1; omega, hSp.2⟩
  have ⟨_, hAccClk, _⟩ := getClockSlot_step clk t6 t6c hSp6 hClk
  have hT21 : ∀ x : UInt64, ¬ inSpanNat (mData + MktOff.rewardRecipient) 32 x → t21.mem x = t20.mem x := fun x hx => by
    rcases ite_pure_ok_iff.mp ht21 with ⟨hGe, hC⟩ | ⟨_, hC⟩
    · exact (pubkeyCopy_ok_spec _ _ t20 t21 (by rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 312 := rfl; omega) (hIxNW hGe) hC).2.2.2.2.2.2 x hx
    · subst t21; rfl
  have hW64O : ∀ {a b : SvmState} {c v x : UInt64} (cn : Nat), b = a.writeU64 (mData + c) v → c.toNat = cn → cn + 8 ≤ 360 →
      (x.toNat < mData.toNat + cn ∨ mData.toNat + cn + 8 ≤ x.toNat) → b.mem x = a.mem x :=
    fun cn h hcn hc hd => w64_mem_out _ h (by rw [hOff _ (by omega), hcn]; omega) (by rw [hOff _ (by omega), hcn]; exact hd)
  have hAfter_t17 : ∀ x : UInt64, mData.toNat ≤ x.toNat → x.toNat < mData.toNat + 256 → sPost.mem x = t17.mem x := fun x hx1 hx2 => by
    rw [hW64O 352 ht23 rfl (by omega) (by omega), hW64O 344 ht22 rfl (by omega) (by omega),
        hT21 x (by unfold inSpanNat; rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 312 := rfl; omega),
        hW64O 296 ht20 rfl (by omega) (by omega), hW64O 264 ht19 rfl (by omega) (by omega), hW64O 256 ht18 rfl (by omega) (by omega)]
  have hMid200_240 : ∀ x : UInt64, mData.toNat + 200 ≤ x.toNat → x.toNat < mData.toNat + 240 → sPost.mem x = z0.mem x := fun x hx1 hx2 => by
    rw [hAfter_t17 x (by omega) (by omega),
        hW64O 248 ht17 rfl (by omega) (by omega), hW64O 240 ht16 rfl (by omega) (by omega), hW64O 168 ht15 rfl (by omega) (by omega),
        hW64O 160 ht14 rfl (by omega) (by omega), hW64O 152 ht13 rfl (by omega) (by omega), hW64O 144 ht12 rfl (by omega) (by omega),
        hW64O 136 ht11 rfl (by omega) (by omega), hW64O 128 ht10 rfl (by omega) (by omega), hW64O 112 ht9 rfl (by omega) (by omega),
        hW64O 104 ht8 rfl (by omega) (by omega), hW64O 88 ht7 rfl (by omega) (by omega),
        hAccClk x (by have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); have := hm.1; omega),
        hW64O 80 ht6 rfl (by omega) (by omega),
        hPC5.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega),
        hPC4.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega),
        hW64O 8 ht3 rfl (by omega) (by omega),
        w8_mem_out x ht2 (by rw [hOff MktOff.status (by decide)]; have : MktOff.status.toNat = 4 := rfl; omega),
        w32_mem_out x ht1 (by rw [hOff MktOff.magic (by decide)]; have : MktOff.magic.toNat = 0 := rfl; omega)
          (Or.inr (by rw [hOff MktOff.magic (by decide)]; have : MktOff.magic.toNat = 0 := rfl; omega))]
  have hZeroF : ∀ c : UInt64, 200 ≤ c.toNat → c.toNat + 8 ≤ 240 → sPost.readU64 (mData + c) = 0 := fun c hc1 hc2 =>
    readU64_zero_of_zero_bytes (by rw [hOff c (by omega)]; omega) fun x hx => by
      unfold inSpanNat at hx; rw [hOff c (by omega)] at hx
      rw [hMid200_240 x (by omega) (by omega)]
      exact hZBytes x (by unfold inSpanNat; rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 360 := (by decide); omega)
  refine ⟨fun x hx => ?_, ?_, hZeroF MktOff.totalInsShares (by decide) (by decide),
    hZeroF MktOff.oiLong (by decide) (by decide), hZeroF MktOff.oiShort (by decide) (by decide),
    hZeroF MktOff.rawBasisLong (by decide) (by decide), hZeroF MktOff.rawBasisShort (by decide) (by decide), ?_, ?_⟩
  · have hNotSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
    have hNotIn : ¬ inSpanNat mData 360 x := fun h => hx (Or.inr h)
    have hxO : x.toNat < mData.toNat ∨ mData.toNat + 360 ≤ x.toNat := by unfold inSpanNat at hNotIn; omega
    rw [w64_mem_out_off x ht23 hNW (by decide) hxO, w64_mem_out_off x ht22 hNW (by decide) hxO,
        hT21 x (not_inSpanNat_of_bounds (by rw [hOff MktOff.rewardRecipient (by decide)]; omega) (by rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 312 := rfl; omega) hxO),
        w64_mem_out_off x ht20 hNW (by decide) hxO, w64_mem_out_off x ht19 hNW (by decide) hxO, w64_mem_out_off x ht18 hNW (by decide) hxO,
        w64_mem_out_off x ht17 hNW (by decide) hxO, w64_mem_out_off x ht16 hNW (by decide) hxO, w64_mem_out_off x ht15 hNW (by decide) hxO,
        w64_mem_out_off x ht14 hNW (by decide) hxO, w64_mem_out_off x ht13 hNW (by decide) hxO, w64_mem_out_off x ht12 hNW (by decide) hxO,
        w64_mem_out_off x ht11 hNW (by decide) hxO, w64_mem_out_off x ht10 hNW (by decide) hxO, w64_mem_out_off x ht9 hNW (by decide) hxO,
        w64_mem_out_off x ht8 hNW (by decide) hxO, w64_mem_out_off x ht7 hNW (by decide) hxO, hAccClk x hNotSt,
        w64_mem_out_off x ht6 hNW (by decide) hxO,
        hPC5.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [hOff MktOff.oracleAuth (by decide)]; omega) (by rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega) hxO),
        hPC4.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [hOff MktOff.dex (by decide)]; omega) (by rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega) hxO),
        w64_mem_out_off x ht3 hNW (by decide) hxO, w8_mem_out_off x ht2 hNW (by decide) hxO, w32_mem_out_off x ht1 hNW (by decide) hxO,
        hZW x (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 360 := (by decide); rw [this]; exact hNotIn)]
  · rw [readU32_eq_of_mem_agree (s2 := t1) (by rw [u64_add_0]; omega) (fun x hx => by
      unfold inSpanNat at hx; rw [u64_add_0] at hx
      rw [hAfter_t17 x hx.1 (by omega), hW64O 248 ht17 rfl (by omega) (by omega), hW64O 240 ht16 rfl (by omega) (by omega),
          hW64O 168 ht15 rfl (by omega) (by omega), hW64O 160 ht14 rfl (by omega) (by omega), hW64O 152 ht13 rfl (by omega) (by omega),
          hW64O 144 ht12 rfl (by omega) (by omega), hW64O 136 ht11 rfl (by omega) (by omega), hW64O 128 ht10 rfl (by omega) (by omega),
          hW64O 112 ht9 rfl (by omega) (by omega), hW64O 104 ht8 rfl (by omega) (by omega), hW64O 88 ht7 rfl (by omega) (by omega),
          hAccClk x (by have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); have := hm.1; omega),
          hW64O 80 ht6 rfl (by omega) (by omega),
          hPC5.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega),
          hPC4.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega),
          hW64O 8 ht3 rfl (by omega) (by omega), w8_mem_out x ht2 (by rw [hOff MktOff.status (by decide)]; have : MktOff.status.toNat = 4 := rfl; omega)]),
      ht1, show MktOff.magic = 0 from rfl, readU32_writeU32_same]
  · rw [readU64_eq_of_mem_agree (s2 := t17) (by rw [hOff MktOff.adlLong (by decide)]; have : MktOff.adlLong.toNat = 240 := rfl; omega)
      (fun x hx => hAfter_t17 x (by unfold inSpanNat at hx; rw [hOff MktOff.adlLong (by decide)] at hx; omega) (by unfold inSpanNat at hx; rw [hOff MktOff.adlLong (by decide)] at hx; have : MktOff.adlLong.toNat = 240 := rfl; omega)),
      ht17, readU64_writeU64_disjoint_span _ _ _ _ (by rw [hOff MktOff.adlShort (by decide)]; have : MktOff.adlShort.toNat = 248 := rfl; omega)
        (by rw [hOff MktOff.adlLong (by decide)]; have : MktOff.adlLong.toNat = 240 := rfl; omega)
        (by unfold spansDisjoint; rw [hOff MktOff.adlLong (by decide), hOff MktOff.adlShort (by decide)]; have : MktOff.adlLong.toNat = 240 := rfl; have : MktOff.adlShort.toNat = 248 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega),
      ht16, SvmState.readU64_writeU64_same]
  · rw [readU64_eq_of_mem_agree (s2 := t17) (by rw [hOff MktOff.adlShort (by decide)]; have : MktOff.adlShort.toNat = 248 := rfl; omega)
      (fun x hx => hAfter_t17 x (by unfold inSpanNat at hx; rw [hOff MktOff.adlShort (by decide)] at hx; omega) (by unfold inSpanNat at hx; rw [hOff MktOff.adlShort (by decide)] at hx; have : MktOff.adlShort.toNat = 248 := rfl; omega)),
      ht17, SvmState.readU64_writeU64_same]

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
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hm3, hCall⟩
  have hnd0 : (specs[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hm0).1
  have hnd1 : (specs[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hm1).1
  have hnd3 : (specs[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hm3).1
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨creator, s0', hRes, hCall⟩
  have hs0' : s0' = sPre := ((AccountView.resolveDup_ok_iff _ _ _ _ _ _ _).mp hRes).1; subst s0'
  have ⟨_, hCall⟩ := bind_require_ok hCall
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
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  rcases do_if_val_jp_ok hCall with ⟨fundingCfg, sF, hFndL, hCall⟩
  have hsF : sF = sPre := by
    by_cases h : UInt64.ofNat ix.size ≥ 121
    · simp only [h, ↓reduceIte, loadU64_ok_iff] at hFndL; exact hFndL.2
    · simp only [h, ↓reduceIte, pure_ok_iff] at hFndL; exact hFndL.2
  subst sF; dsimp only at hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases do_if_then2_jp_ok hCall with ⟨sZ, hZ, hCall⟩
  have hsZ : sZ = sPre := by
    rcases ite_pure_ok_iff.mp hZ with ⟨_, hZ⟩ | ⟨_, hZ⟩
    · have ⟨_, hZ⟩ := bind_require_ok hZ
      exact ((require_ok_iff _ _ _ _ _).mp hZ).2
    · exact hZ
  subst sZ
  have ⟨_, hCall⟩ := bind_require_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := bind_require_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, sC, hChkF, hCall⟩
  have ⟨hsC, _⟩ := kernel_checkFundingCfg_spec _ _ _ sPre sC hChkF; subst sC
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨initNot, sN, hMulN, hCall⟩
  have ⟨_, _, _, _, _, hStN, hAccN, _, _⟩ := mulDiv64Ceil_full_spec _ _ POS_SCALE initNot sPre sN (hSp0.mono (by omega)) hMulN
  have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, s1, hs1, hWriteM⟩; rw [storeU64_ok_iff] at hs1
  have hSp1 : StackRoom s1 48 := by have := hStN.room_after (need := 48) (hSp0.mono (by omega)); unfold StackRoom at this ⊢; rw [(w64_meta hs1).1]; exact this
  have hIxNW : UInt64.ofNat ix.size ≥ 113 → (afterAccsPtr ACC_MEM_LO specs + 8 + 81).toNat + 32 ≤ 2 ^ 64 := fun hGe => by
    have hA : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length :=
      hv.accPtr_toNat (Nat.le_refl (txAccSpecs c metas signers).length)
    have hOffLe := accOffsetNat_le_total (accs := txAccSpecs c metas signers) (Nat.le_refl (txAccSpecs c metas signers).length)
    have hNWv := hv.noWrap
    have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.2.2; omega)]
    have hGeN : 113 ≤ ix.size := by have h1 := UInt64.le_iff_toNat_le.mp hGe; rw [hIxSz] at h1; exact h1
    have hAdd1 := ptr_add (b := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)) 8 8 (by omega)
    have hAdd2 := ptr_add (b := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) 81 81 (by omega)
    change (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 81).toNat + 32 ≤ 2 ^ 64; omega
  rcases createMarket_writeMkt_spec (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 3)
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat ix.size)
      _ _ _ _ _ _ _ _ _ _ _ fundingCfg s1 sPost hmV hSp1
      (by rw [keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (by rw [keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hI3.2.1; omega)]; have := hI3.2.1; omega) hIxNW hWriteM with
    ⟨hWMOut, hMagM, hSh0, hOiL0, hOiS0, hRL0, hRS0, hAL1, hAS1⟩
  have hD72 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.nextMarketId 72 (by have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega)
  have hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId) 8 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size.toNat x →
      sPost.mem x = sPre.mem x := fun x hx hND hNM => by
    have hNotSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); omega
    rw [hWMOut x (fun h => h.elim hNotSt hNM), hs1, mem_writeU64_outside_span _ _ x _ (by rw [hD72]; have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega) hND, hAccN x hNotSt]
  have hP0D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hP1D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hOut1_of_0 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty k0).data.size x → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size.toNat x := fun x hx hin =>
    inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
      (slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; exact Nat.le_refl _) x hin) hx
  have hOut0_of_1 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty k1).data.size x → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId) 8 x := fun x hx hin =>
    inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0
      (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin) hx
  have hHdr0 := slot_hdr_agree_of_memOut hB h0 hnd0 fun x hx =>
    hMemOut x (by unfold inSpanNat at hx; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; have := hI0.1; omega)
      (by unfold inSpanNat at hx; unfold inSpan; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; rw [hD72, hP0D]; omega)
      (hOut1_of_0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; omega))
  have hHdr1 := slot_hdr_agree_of_memOut hB h1 hnd1 fun x hx =>
    hMemOut x (by unfold inSpanNat at hx; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)] at hx; have := hI1.1; omega)
      (hOut0_of_1 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)] at hx; omega))
      (by unfold inSpanNat at hx ⊢; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)] at hx; rw [hP1D]; omega)
  obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, hdPByte, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hWrt0 hHdr0.1 hHdr0.2
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, _, _, hmPU32, hmPU64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 mPre hB hmPre 1 h1 rfl hnd1 hWrt1 hHdr1.1 hHdr1.2
  have hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 72 ∨ 80 ≤ i) → byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    apply slot_byte_eq_of_mem_agree hB h0 rfl hnd0 hdPre hdPByte hi
    have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (k := i) (by rw [hdSz] at hi; have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega)
    exact hMemOut _ (by rw [hAi, hP0D]; have := hI0.1; omega) (by unfold inSpan; rw [hD72, hAi]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (hOut1_of_0 _ (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (Nat.le_refl _) _ ⟨by change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat ≤ _; rw [hAi]; omega, by change _ < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + _; rw [hAi, hOr0]; omega⟩))
  have hdPostLive : isLiveDexAcct df.percProgId dPost :=
    ⟨hdPOwn.trans hdOwn, hdPSz.trans hdSz, by
      unfold acctMagic; rw [Spec.byteArrayReadU32_eq_of_bytes fun j hj => hdByteEq (0 + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by omega))]; exact hdMag⟩
  have hmPostLive : isLiveMktAcct df.percProgId mPost :=
    ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, by unfold acctMagic; rw [hmPU32 0 (by rw [hmSz]; decide), show UInt64.ofNat 0 = 0 from rfl]; exact hMagM⟩
  have hNotLiveM := not_live_of_magic0 df.percProgId hmMag
  have hdNotMkt : ¬ isLiveMktAcct df.percProgId dPost := fun h => absurd (hdPostLive.2.2.symm.trans h.2.2) (by decide)
  have hdNotIns : ¬ isLiveInsAcct df.percProgId dPost := fun h => absurd (hdPostLive.2.2.symm.trans h.2.2) (by decide)
  have hmNotIns : ¬ isLiveInsAcct df.percProgId mPost := fun h => absurd (hmPostLive.2.2.symm.trans h.2.2) (by decide)
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    hMemOut x hx (fun hin => hNo 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hNo 1 h1 hnd1 (Or.inr rfl) (slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; exact Nat.le_refl _) x hin))
  have hRecSame : ∀ mKey rKey r2, (commitTx c metas signers sPost).accts rKey = some r2 →
      (isLiveInsAcct df.percProgId r2 ∧ acctInsMarket r2 = mKey) → c.accts rKey = some r2 := fun _ rKey r2 hr2 hRec =>
    commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
      (fun hd => hd.elim (fun h => by rw [h, hdPost] at hr2; cases hr2; exact hdNotIns hRec.1) (fun h => by rw [h, hmPost] at hr2; cases hr2; exact hmNotIns hRec.1))
      hr2 (by rw [hRec.1.2.1]; decide)
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (fun hCons => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdLive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      have hvNotD : ¬ DirtyKeys df.vaultTokKey := by
        rintro (h | h)
        · rw [h, hdPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hdSz] at this; exact absurd this (by decide)
        · rw [h, hmPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hmSz] at this; exact absurd this (by decide)
      have hvPost := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotD hvA
      by_cases hEq : df.dexKey = k0
      · rw [hEq, hdPre] at hdA; cases hdA
        have hEqB : ∀ off : Nat, off + 8 ≤ 128 → 80 ≤ off → byteArrayReadU64 dPost.data off = byteArrayReadU64 dPre.data off :=
          fun off hfit hout => Spec.byteArrayReadU64_eq_of_bytes fun j hj => hdByteEq (off + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inr (by omega))
        have hEqPk : ∀ off : Nat, off + 32 ≤ 72 → byteArrayReadPubkey dPost.data off = byteArrayReadPubkey dPre.data off :=
          fun off hfit => Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hdByteEq (off + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by omega))
        exact ⟨hVT, dPost, vA, by rw [hEq]; exact hdPost, hdPostLive, by unfold acctDexQuoteMint; rw [hEqPk _ (by decide)]; exact hQM,
          by unfold acctDexVaultPda; rw [hEqPk _ (by decide)]; exact hVP,
          by unfold acctDexFourBuckets acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards acctDexVaultBalance
             rw [hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide)]; exact h4B,
          hvPost, hvSpl, hvM, hvO, hvD, by unfold acctDexVaultBalance; rw [hEqB _ (by decide) (by decide)]; exact hLe⟩
      · have hdNotD : ¬ DirtyKeys df.dexKey := by
          rintro (h | h); exact hEq h; rw [h, hmPre] at hdA; cases hdA; exact hNotLiveM.1 hdLive
        exact ⟨hVT, dA, vA, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotD hdA,
          hdLive, hQM, hVP, h4B, hvPost, hvSpl, hvM, hvO, hvD, hLe⟩)
    (fun hAll mKey => by
      by_cases hEq1 : mKey = k1
      · subst hEq1
        exact receiptPoolBounded_of_init_pool (hAll k1)
          (fun p1 hp1 hLC => by rw [hmPre] at hp1; cases hp1; exact hLC.elim hNotLiveM.2.1 hNotLiveM.2.2.2.2)
          hmPost (Or.inl hmPostLive) (hRecSame k1)
      · exact receiptPoolBounded_of_pool_shares_mono (hAll mKey) (hRecSame mKey)
          (fun m2 hm2 hLM2 => ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
            (fun hd => hd.elim (fun h => by rw [h, hdPost] at hm2; cases hm2; exact hdNotMkt hLM2) (fun h => hEq1 h)) hm2 (by rw [hLM2.2.1]; decide), hLM2, Nat.le_refl _⟩)
          (fun m1 hm1 hLC1 => ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
            (fun hd => hd.elim (fun h => by rw [h, hdPre] at hm1; cases hm1; exact hLC1.elim (fun h => absurd (hdMag.symm.trans h.2.2) (by decide)) (fun h => absurd (hdMag.symm.trans h.2.2) (by decide))) (fun h => hEq1 h)) hm1, hLC1⟩))
    (fun hd a1 a2 h1 h2 hL1 => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2
        exact ⟨hdPostLive, fun i hi => hdByteEq i (by unfold DexBirthFrozenOff at hi; rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by unfold DexBirthFrozenOff at hi; omega))⟩
      · rw [h, hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.1)
    (fun _ _ _ hd h1 _ hL1 _ => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.1)
    (fun _ _ hd h1 hC => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hC.2.2) (by decide)
      · rw [h, hmPre] at h1; cases h1; exact absurd hC hNotLiveM.2.2.2.2)
    (fun _ _ hd h1 hL _ => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL.2.2) (by decide)
      · rw [h, hmPre] at h1; cases h1; exact absurd hL hNotLiveM.2.2.1)
    (fun _ _ hd h1 hL _ => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL.2.2) (by decide)
      · rw [h, hmPre] at h1; cases h1; exact absurd hL hNotLiveM.2.2.2.1)
    (fun _ _ _ hd _ h1 _ hL1 _ _ _ => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.1)
    (fun _ _ a2 hd _ h2 _ _ hL2 => by
      rcases hd with h | h
      · rw [h, hdPost] at h2; cases h2; exact absurd hL2 hdNotMkt
      · rw [h, hmPost] at h2; cases h2
        have hOiL : acctMktOiLong mPost = 0 := by unfold acctMktOiLong; rw [hmPU64 MktOff.oiLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.oiLong.toNat = MktOff.oiLong from rfl, hOiL0]
        have hOiS : acctMktOiShort mPost = 0 := by unfold acctMktOiShort; rw [hmPU64 MktOff.oiShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.oiShort.toNat = MktOff.oiShort from rfl, hOiS0]
        have hRL : acctMktRawBasisLong mPost = 0 := by unfold acctMktRawBasisLong; rw [hmPU64 MktOff.rawBasisLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.rawBasisLong.toNat = MktOff.rawBasisLong from rfl, hRL0]
        have hRS : acctMktRawBasisShort mPost = 0 := by unfold acctMktRawBasisShort; rw [hmPU64 MktOff.rawBasisShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.rawBasisShort.toNat = MktOff.rawBasisShort from rfl, hRS0]
        have hAL : acctMktAdlLong mPost = ADL_ONE := by unfold acctMktAdlLong; rw [hmPU64 MktOff.adlLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.adlLong.toNat = MktOff.adlLong from rfl, hAL1]
        have hAS : acctMktAdlShort mPost = ADL_ONE := by unfold acctMktAdlShort; rw [hmPU64 MktOff.adlShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.adlShort.toNat = MktOff.adlShort from rfl, hAS1]
        rw [hOiL, hOiS, hRL, hRS, hAL, hAS]; exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩)
    (fun _ _ a2 hd _ h2 _ _ hL2 => by
      rcases hd with h | h
      · rw [h, hdPost] at h2; cases h2; exact absurd hL2 hdNotMkt
      · rw [h, hmPost] at h2; cases h2
        have hOiL : acctMktOiLong mPost = 0 := by unfold acctMktOiLong; rw [hmPU64 MktOff.oiLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.oiLong.toNat = MktOff.oiLong from rfl, hOiL0]
        have hOiS : acctMktOiShort mPost = 0 := by unfold acctMktOiShort; rw [hmPU64 MktOff.oiShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.oiShort.toNat = MktOff.oiShort from rfl, hOiS0]
        have hRL : acctMktRawBasisLong mPost = 0 := by unfold acctMktRawBasisLong; rw [hmPU64 MktOff.rawBasisLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.rawBasisLong.toNat = MktOff.rawBasisLong from rfl, hRL0]
        have hRS : acctMktRawBasisShort mPost = 0 := by unfold acctMktRawBasisShort; rw [hmPU64 MktOff.rawBasisShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.rawBasisShort.toNat = MktOff.rawBasisShort from rfl, hRS0]
        have hAL : acctMktAdlLong mPost = ADL_ONE := by unfold acctMktAdlLong; rw [hmPU64 MktOff.adlLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.adlLong.toNat = MktOff.adlLong from rfl, hAL1]
        have hAS : acctMktAdlShort mPost = ADL_ONE := by unfold acctMktAdlShort; rw [hmPU64 MktOff.adlShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.adlShort.toNat = MktOff.adlShort from rfl, hAS1]
        rw [hOiL, hOiS, hRL, hRS, hAL, hAS]; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp, by simp⟩)
    (fun _ _ _ hd h1 _ hL1 _ _ => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.1)
    (fun _ _ hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, _, _⟩
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.2.1)
    (fun _ _ hd h1 hL1 => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.1)
    (fun _ _ hd hNone _ => hd.elim (fun h => by rw [h, hdPre] at hNone; cases hNone) (fun h => by rw [h, hmPre] at hNone; cases hNone))

/-! #### 3.4 Op 0 (`InitDex`) — Compiled `ChainStepSummary` (via `SplTokenSpecs`) -/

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
  have hTokKey : accKey sPre (accPtr ACC_MEM_LO specs 4) = splTokenProgId := ((prog_checkTokenProg_ok_iff _ _ _).mp hChkTok).1
  have hSysKey : accKey sPre (accPtr ACC_MEM_LO specs 5) = systemProgId := ((prog_checkSysProg_ok_iff _ _ _).mp hChkSys).1
  obtain ⟨hWrt0, dPre, hdPre, _, hdSz, hdMag⟩ := slot_checked_fresh4 hB h0 hnd0 (by decide) hChkD
  have hWrt3 : metaIsWritable metas k3 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h3 hnd3 ((prog_requireWritable_ok_iff _ _ _).mp hWrtV).1
  have hCall := bind_loadU8_ok hCall
  have hCall := bind_loadU8_ok hCall
  have hCall := bind_loadU8_ok hCall
  have hCall := bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (PureM.dataLen _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := bind_require_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok (bind_loadU8_ok hCall)
  have ⟨_, hCall⟩ := bind_require_ok (bind_loadU8_ok hCall)
  rcases do_if_jp_ok hCall with ⟨sFrz, hFrz, hCall⟩
  have hsFrz : sFrz = sPre := by
    rcases ite_pure_ok_iff.mp hFrz with ⟨_, hF⟩ | ⟨_, hF⟩
    · exact ((require_ok_iff _ _ _ _ _).mp hF).2
    · exact hF
  subst sFrz
  rcases bind_pureM_ok (PureM.lamports _) hCall with ⟨curLam, _, hCall⟩
  let rentLamports := sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 4)
  let p0 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0
  let p1 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1
  let p2 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2
  let p3 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3
  let p4 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4
  let p5 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5
  have hI0 : ACC_MEM_LO.toNat ≤ p0.toNat ∧ p0.toNat + 88 + (c.acctOrEmpty (metas[0]'h0).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
      sPre.readU64 (p0 + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[0]'h0).key).data.size :=
    let h := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0; ⟨h.1, h.2.1, h.2.2.2.2.2.2.1⟩
  have hI1 : ACC_MEM_LO.toNat ≤ p1.toNat ∧ p1.toNat + 88 + (c.acctOrEmpty (metas[1]'h1).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
      sPre.readU64 (p1 + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[1]'h1).key).data.size :=
    let h := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1; ⟨h.1, h.2.1, h.2.2.2.2.2.2.1⟩
  have hI2 : ACC_MEM_LO.toNat ≤ p2.toNat ∧ p2.toNat + 88 + (c.acctOrEmpty (metas[2]'h2).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧ True :=
    let h := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2; ⟨h.1, h.2.1, trivial⟩
  have hI3 : ACC_MEM_LO.toNat ≤ p3.toNat ∧ p3.toNat + 88 + (c.acctOrEmpty (metas[3]'h3).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
      sPre.readU64 (p3 + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[3]'h3).key).data.size :=
    let h := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3; ⟨h.1, h.2.1, h.2.2.2.2.2.2.1⟩
  have hI4 : ACC_MEM_LO.toNat ≤ p4.toNat ∧ p4.toNat + 88 + (c.acctOrEmpty (metas[4]'h4).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧ True :=
    let h := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4; ⟨h.1, h.2.1, trivial⟩
  have hI5 : ACC_MEM_LO.toNat ≤ p5.toNat ∧ p5.toNat + 88 + (c.acctOrEmpty (metas[5]'h5).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧ True :=
    let h := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5; ⟨h.1, h.2.1, trivial⟩
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hdV : SpanValid (AccountView.dataPtr p0) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hDisj13 : p1.toNat + 88 + (c.acctOrEmpty (metas[1]'h1).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ p3.toNat ∨
      p3.toNat + 88 + (c.acctOrEmpty (metas[3]'h3).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤ p1.toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat (serializeTx_stackSp c metas signers ix df.percProgId)
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  -- Step 1: Optional `systemTransfer` (`admin → vaultPda`)
  rcases do_if_jp_ok hCall with ⟨sT, hTr, hCall⟩
  have hStep1 : sT.cpiHandler = defaultCpiHandler ∧ (STACK_MEM_HI.toNat - 200 ≤ sT.stackSp.toNat ∧ sT.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
      (curLam < rentLamports → (c.acctOrEmpty k1).data.size = 0) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (curLam < rentLamports ∧ inSpan (p1 + ABI.accLamportsOffset) 8 x) →
        ¬ inSpan (p3 + ABI.accLamportsOffset) 8 x → sT.mem x = sPre.mem x) := by
    rcases ite_pure_ok_iff.mp hTr with ⟨hLt, hTr⟩ | ⟨hGe, rfl⟩
    · rcases cpi_systemTransfer_ok p5 p1 p3 _ sPre sT (by rw [hSpPre]; decide) (by rw [hSpPre]; exact Nat.le_refl _) rfl hSysKey
          ⟨hI5.1, by have := hI5.2.1; omega⟩ ⟨hI1.1, by have := hI1.2.1; omega⟩ ⟨hI3.1, by have := hI3.2.1; omega⟩
          (by rcases hDisj13 with h | h; exact Or.inl (by omega); exact Or.inr (by omega)) hTr with ⟨hc1, _, _, hSt, hDL1, _, hFr1⟩
      have hSz1 : (c.acctOrEmpty k1).data.size = 0 := by
        have h1' := congrArg UInt64.toNat (hI1.2.2.symm.trans hDL1)
        have hLt1 := hB.2.1 (metas[1]'h1) (List.getElem_mem h1); have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1'; exact h1'
      exact ⟨hc1, ⟨by have := hSt.1; omega, by have := hSt.2; omega⟩, fun _ => hSz1, fun x hx hN1 hN3 => hFr1 x hx (fun h => hN1 ⟨hLt, h⟩) hN3⟩
    · exact ⟨rfl, ⟨by rw [hSpPre]; exact Nat.sub_le _ _, Nat.le_of_eq hSpPre⟩, fun h => absurd h hGe, fun _ _ _ _ => rfl⟩
  rcases hStep1 with ⟨hCpi1, ⟨hSt1Lo, hSt1Hi⟩, hAdminSz0, hFr1⟩
  have hNotLamOfNe : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 1 → j ≠ 3 → ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sT.mem x = sPre.mem x := fun {j} hj hnd hne1 hne3 x hx =>
    hFr1 x (by unfold inSlotFull inSpanNat at hx; have := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd).1; omega)
      (fun ⟨_, h1l⟩ => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h1 hne1 hnd hnd1 (slot_lamports_in_full (progId := df.percProgId) hB h1 hnd1 x h1l) hx)
      (fun h3l => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h3l) hx)
  have hNot3OfNe : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 3 → ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      ¬ inSpan (p3 + ABI.accDataLenOffset) 8 x ∧
      ¬ inSpanNat (AccountView.dataPtr p3) 165 x ∧
      ¬ inSpanNat (AccountView.ownerPtr p3) 32 x := fun {j} hj hnd hne3 x hx =>
    ⟨fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x (by unfold inSpan at h; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact h)) hx,
     fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_realloc_data_in_full (progId := df.percProgId) hB h3 hnd3 165 (by decide) x h) hx,
     fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_owner_in_full (progId := df.percProgId) hB h3 hnd3 x h) hx⟩
  -- Steps 2–4: Vault Creation via `LeanSVM.Verify.SplTokenSpecs`!
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, sA, hAl, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, sAs, hAs, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, sTok, hInitTok, hCall⟩
  have hSys1 : accKey sT p5 = systemProgId := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)]; have := hI5.2.1; omega)
      (fun x hx => hNotLamOfNe h5 hnd5 (by omega) (by omega) x (by change inSlotFull p5 _ x; unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega))]
    exact hSysKey
  have hK0Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p0).toNat ∧ (AccountView.keyPtr p0).toNat + 32 < 2 ^ 64 := by
    rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.1; have := hI0.2.1; omega
  have hK3Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p3).toNat ∧ (AccountView.keyPtr p3).toNat + 32 < 2 ^ 64 := by
    rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)]; have := hI3.1; have := hI3.2.1; omega
  have hK4Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p4).toNat ∧ (AccountView.keyPtr p4).toNat + 32 < 2 ^ 64 := by
    rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)]; have := hI4.1; have := hI4.2.1; omega
  rcases systemAllocateSigned_ok hPol hCpi1 (by have : 401 ≤ STACK_MEM_HI.toNat := (by decide); omega) hSt1Hi
      hI5.1 (by have := hI5.2.1; omega) hSys1 hI3.1 (by have := hI3.2.1; have : (165 : UInt64).toNat = 165 := rfl; omega) hK0Ok.1 hK0Ok.2 hAl with
    ⟨hSpA, hCpiA, _, hVaultDL0, _, _, _, _, _, hFr2⟩
  have hSpANat : sA.stackSp.toNat = sT.stackSp.toNat - 200 := by
    rw [hSpA, u64_sub_toNat_noWrap (by change 200 ≤ sT.stackSp.toNat; have : 400 ≤ STACK_MEM_HI.toNat := (by decide); omega)]; rfl
  have hSys2 : accKey sA p5 = systemProgId := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := sT) (by rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)]; have := hI5.2.1; omega) fun x hx => by
      have hIn5 : inSlotFull p5 (c.acctOrEmpty (metas[5]'h5).key).data.size x := by
        unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, _⟩ := hNot3OfNe h5 hnd5 (by omega) x hIn5
      exact hFr2 x (by unfold inSlotFull inSpanNat at hIn5; have := hI5.1; omega) hN1 hN2]
    exact hSys1
  rcases systemAssignSigned_ok hPol (hCpiA.trans hCpi1) (by have : 625 ≤ STACK_MEM_HI.toNat := (by decide); omega) (by omega)
      hI5.1 (by have := hI5.2.1; omega) hSys2 hI3.1 (by have := hI3.2.1; omega) hK4Ok.1 hK4Ok.2 hK0Ok.1 hK0Ok.2 hAs with
    ⟨hSpAs, hCpiAs, _, _, _, hFr3⟩
  have hSpAsNat : sAs.stackSp.toNat = sA.stackSp.toNat - 224 := by
    rw [hSpAs, u64_sub_toNat_noWrap (by change 224 ≤ sA.stackSp.toNat; have : 624 ≤ STACK_MEM_HI.toNat := (by decide); omega)]; rfl
  have hTok3 : accKey sAs p4 = splTokenProgId := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)]; have := hI4.2.1; omega) fun x hx => by
      have hIn4 : inSlotFull p4 (c.acctOrEmpty (metas[4]'h4).key).data.size x := by
        unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, hN3⟩ := hNot3OfNe h4 hnd4 (by omega) x hIn4
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hIn4; have := hI4.1; omega
      exact (hFr3 x hLo hN3).trans ((hFr2 x hLo hN1 hN2).trans (hNotLamOfNe h4 hnd4 (by omega) (by omega) x hIn4))]
    exact hTokKey
  rcases tokenInitializeAccount3_ok hPol (hCpiAs.trans (hCpiA.trans hCpi1)) (by have : 848 ≤ STACK_MEM_HI.toNat := (by decide); omega) (by omega)
      hI4.1 (by have := hI4.2.1; omega) hTok3 hI3.1 (by have := hI3.2.1; omega) hI2.1 (by have := hI2.2.1; omega) hK3Ok.1 hK3Ok.2 hInitTok with
    ⟨_, _, _, _, hVPostDL, _, _, _, _, _, _, _, hFr4⟩
  have hVaultSz0 : (c.acctOrEmpty k3).data.size = 0 := by
    have h80 := ptr_add (b := p3) ABI.accDataLenOffset 80 (by have := hI3.2.1; omega)
    have hDL3Eq : sT.readU64 (p3 + ABI.accDataLenOffset) = sPre.readU64 (p3 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by have := hI3.2.1; omega) fun x hx =>
        hFr1 x (by unfold inSpanNat at hx; have := hI3.1; omega)
          (fun ⟨_, h1l⟩ => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 h1 (by omega) hnd3 hnd1
            (slot_lamports_in_full (progId := df.percProgId) hB h1 hnd1 x h1l) (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x hx))
          (fun h3l => by unfold inSpanNat at hx; unfold inSpan at h3l; rw [ptr_add (b := p3) ABI.accLamportsOffset 72 (by have := hI3.2.1; omega)] at h3l; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have h1' := congrArg UInt64.toNat (hI3.2.2.symm.trans (hDL3Eq.symm.trans hVaultDL0))
    have hLt3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3); have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1'; exact h1'
  -- Step 5: `zeroWordsLoop` + stores on `dex` (slot 0)
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, z0, hz0, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, u1, hu1, hCall⟩; rw [storeU32_ok_iff] at hu1
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, u2, hu2, hCall⟩; rw [storeU8_ok_iff] at hu2
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, u3, hu3, hCall⟩; rw [storeU8_ok_iff] at hu3
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, u4, hu4, hCall⟩; rw [storeU8_ok_iff] at hu4
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, u5, hu5, hCall⟩; rw [storeU8_ok_iff] at hu5
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, u6, hu6, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, u7, hu7, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨_, u8, hu8, hu9⟩; rw [storeU64_ok_iff] at hu8; rw [storeU64_ok_iff] at hu9
  let dData := AccountView.dataPtr p0
  have hDD : dData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by have := hI0.2.1; omega)
  have hDNW : dData.toNat + 128 ≤ 2 ^ 64 := by have : DexOff.size.toNat = 128 := rfl; have h2 := hdV.2; change dData.toNat + DexOff.size.toNat < 2 ^ 64 at h2; omega
  have hZW := zeroWordsLoop_writesWithin dData 0 (DexOff.size >>> 3) (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 128 := (by decide); omega) (by decide) sTok () z0 hz0
  have hPC6 := pubkeyCopy_ok_spec _ _ u5 u6 (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (a := p2) (by have := hI2.2.1; omega)]; have := hI2.2.1; omega) hu6
  have hPC7 := pubkeyCopy_ok_spec _ _ u6 u7 (by rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)]; omega) (by change (AccountView.keyPtr p3).toNat + 32 ≤ 2 ^ 64; omega) hu7
  have hDexWriteOut : ∀ x : UInt64, ¬ inSpanNat dData 128 x → sPost.mem x = sTok.mem x := fun x hx => by
    have hxO : x.toNat < dData.toNat ∨ dData.toNat + 128 ≤ x.toNat := by unfold inSpanNat at hx; omega
    rw [w64_mem_out_off x hu9 hDNW (by decide) hxO, w64_mem_out_off x hu8 hDNW (by decide) hxO,
        hPC7.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)]; omega) (by rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)]; omega) hxO),
        hPC6.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) hxO),
        w8_mem_out_off x hu5 hDNW (by decide) hxO, w8_mem_out_off x hu4 hDNW (by decide) hxO,
        w8_mem_out_off x hu3 hDNW (by decide) hxO, w8_mem_out_off x hu2 hDNW (by decide) hxO,
        w32_mem_out_off x hu1 hDNW (by decide) hxO,
        hZW x (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 128 := (by decide); rw [this]; exact hx)]
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k3 ∨ (curLam < rentLamports ∧ k = k1)
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo => by
    rw [hDexWriteOut x (fun h => hNo 0 h0 hnd0 (Or.inl rfl) (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x h)),
        hFr4 x hx (fun h => hNo 3 h3 hnd3 (Or.inr (Or.inl rfl)) (slot_realloc_data_in_full (progId := df.percProgId) hB h3 hnd3 165 (by decide) x h)),
        hFr3 x hx (fun h => hNo 3 h3 hnd3 (Or.inr (Or.inl rfl)) (slot_owner_in_full (progId := df.percProgId) hB h3 hnd3 x h)),
        hFr2 x hx (fun h => hNo 3 h3 hnd3 (Or.inr (Or.inl rfl)) (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x (by unfold inSpan at h; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact h)))
                  (fun h => hNo 3 h3 hnd3 (Or.inr (Or.inl rfl)) (slot_realloc_data_in_full (progId := df.percProgId) hB h3 hnd3 165 (by decide) x h)),
        hFr1 x hx (fun ⟨hLt, h⟩ => hNo 1 h1 hnd1 (Or.inr (Or.inr ⟨hLt, rfl⟩)) (slot_lamports_in_full (progId := df.percProgId) hB h1 hnd1 x h))
                  (fun h => hNo 3 h3 hnd3 (Or.inr (Or.inl rfl)) (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h))]
  have hPostSz0 : ∀ a2, (commitTx c metas signers sPost).accts k0 = some a2 → a2.data.size = 128 := fun a2 ha2 => by
    rw [commitTx_writable_at_slot c metas signers sPost hWrt0 h0 rfl hnd0] at ha2; cases ha2
    have h80 := ptr_add (b := p0) ABI.accDataLenOffset 80 (by have := hI0.2.1; omega)
    have hLen0 : sPost.readU64 (p0 + ABI.accDataLenOffset) = 128 := by
      rw [readU64_eq_of_mem_agree (s2 := sPre) (by have := hI0.2.1; omega) fun x hx => by
            have hIn0 := slot_dataLen_in_full (progId := df.percProgId) hB h0 hnd0 x hx
            have ⟨hN3L, hN3D, hN3O⟩ := hNot3OfNe h0 hnd0 (by omega) x hIn0
            have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; have := hI0.1; omega
            rw [hDexWriteOut x (by unfold inSpanNat at hx ⊢; omega),
                hFr4 x hLo hN3D, hFr3 x hLo hN3O, hFr2 x hLo hN3L hN3D, hNotLamOfNe h0 hnd0 (by omega) (by omega) x hIn0],
          hI0.2.2, hOr0, hdSz]; rfl
    rw [readChainAcctFromSlot_size, hLen0]; rfl
  have hPostSz3 : ∀ a2, (commitTx c metas signers sPost).accts k3 = some a2 → a2.data.size = 165 := fun a2 ha2 => by
    rw [commitTx_writable_at_slot c metas signers sPost hWrt3 h3 rfl hnd3] at ha2; cases ha2
    have h80 := ptr_add (b := p3) ABI.accDataLenOffset 80 (by have := hI3.2.1; omega)
    have hLen3 : sPost.readU64 (p3 + ABI.accDataLenOffset) = 165 := by
      rw [readU64_eq_of_mem_agree (p := p3 + ABI.accDataLenOffset) (s2 := sTok) (by have := hI3.2.1; omega) fun x hx =>
            hDexWriteOut x (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3
              (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x hx)
              (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)), hVPostDL]
    rw [readChainAcctFromSlot_size, hLen3]; rfl
  have hPostSz1 : curLam < rentLamports → ∀ a2, (commitTx c metas signers sPost).accts k1 = some a2 → a2.data.size = 0 := fun hLt a2 ha2 => by
    by_cases hW1 : metaIsWritable metas k1 = true
    · rw [commitTx_writable_at_slot c metas signers sPost hW1 h1 rfl hnd1] at ha2; cases ha2
      have h80 := ptr_add (b := p1) ABI.accDataLenOffset 80 (by have := hI1.2.1; omega)
      have hLen1 : sPost.readU64 (p1 + ABI.accDataLenOffset) = 0 := by
        rw [readU64_eq_of_mem_agree (s2 := sPre) (by have := hI1.2.1; omega) fun x hx => by
              have hIn1 := slot_dataLen_in_full (progId := df.percProgId) hB h1 hnd1 x hx
              have ⟨hN3L, hN3D, hN3O⟩ := hNot3OfNe h1 hnd1 (by omega) x hIn1
              have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; have := hI1.1; omega
              rw [hDexWriteOut x (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1 hIn1 (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
                  hFr4 x hLo hN3D, hFr3 x hLo hN3O, hFr2 x hLo hN3L hN3D,
                  hFr1 x hLo (fun ⟨_, h1l⟩ => by unfold inSpanNat at hx; unfold inSpan at h1l; rw [ptr_add (b := p1) ABI.accLamportsOffset 72 (by have := hI1.2.1; omega)] at h1l; have : (8 : UInt64).toNat = 8 := rfl; omega)
                    (fun h3l => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h3l) hIn1)],
            hI1.2.2, hAdminSz0 hLt]; rfl
      rw [readChainAcctFromSlot_size, hLen1]; rfl
    · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hW1)] at ha2
      have hOr1 : c.acctOrEmpty k1 = a2 := by unfold Chain.acctOrEmpty; rw [ha2]
      rw [← hOr1]; exact hAdminSz0 hLt
  have hDirtyPreNone : ∀ k a1, DirtyKeys k → c.accts k = some a1 →
      ¬ isLiveDexAcct df.percProgId a1 ∧ ¬ isLiveMktAcct df.percProgId a1 ∧
      ¬ isLivePflAcct df.percProgId a1 ∧ ¬ isLiveInsAcct df.percProgId a1 ∧
      ¬ isClosedAcct df.percProgId a1 ∧ ¬ a1.isInitSplTokenV1 := fun k a1 hd h1' => by
    rcases hd with h | h | ⟨hLt, h⟩
    · rw [h, hdPre] at h1'; cases h1'; have hNL := not_live_of_magic0 df.percProgId hdMag
      exact ⟨hNL.1, hNL.2.1, hNL.2.2.1, hNL.2.2.2.1, hNL.2.2.2.2, fun hS => by have := hS.2.1; rw [hdSz] at this; exact absurd this (by decide)⟩
    · exact not_live_of_size0 df.percProgId (by have : c.acctOrEmpty k3 = a1 := by unfold Chain.acctOrEmpty; rw [← h, h1']
                                                rw [← this]; exact hVaultSz0)
    · exact not_live_of_size0 df.percProgId (by have : c.acctOrEmpty k1 = a1 := by unfold Chain.acctOrEmpty; rw [← h, h1']
                                                rw [← this]; exact hAdminSz0 hLt)
  have hDirtyPostNoMktIns : ∀ k a2, DirtyKeys k → (commitTx c metas signers sPost).accts k = some a2 →
      ¬ isLiveMktAcct df.percProgId a2 ∧ ¬ isLiveInsAcct df.percProgId a2 := fun k a2 hd h2' => by
    rcases hd with h | h | ⟨hLt, h⟩
    · have hS := hPostSz0 a2 (h ▸ h2'); exact ⟨fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide), fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide)⟩
    · have hS := hPostSz3 a2 (h ▸ h2'); exact ⟨fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide), fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide)⟩
    · have hS := hPostSz1 hLt a2 (h ▸ h2'); exact ⟨fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide), fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide)⟩
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (fun hCons => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdLive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      exact ⟨hVT, dA, vA,
        commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem (fun hd => (hDirtyPreNone _ _ hd hdA).1 hdLive) hdA,
        hdLive, hQM, hVP, h4B,
        commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem (fun hd => (hDirtyPreNone _ _ hd hvA).2.2.2.2.2 hvSpl) hvA,
        hvSpl, hvM, hvO, hvD, hLe⟩)
    (receiptsBounded_of_dirty_no_ins df c metas signers ix sPost DirtyKeys hB hMem
      (fun rKey a2 hd h2 hL => absurd hL (hDirtyPostNoMktIns rKey a2 hd h2).2)
      (fun mKey a1 hd h1 hM => hM.elim (hDirtyPreNone _ _ hd h1).2.1 (hDirtyPreNone _ _ hd h1).2.2.2.2.1)
      (fun mKey a2 hd h2 hL => absurd hL (hDirtyPostNoMktIns mKey a2 hd h2).1))
    (fun hd a1 _ h1 _ hL => absurd hL (hDirtyPreNone _ _ hd h1).1)
    (fun mKey a1 _ hd h1 _ hL _ => absurd hL (hDirtyPreNone _ _ hd h1).2.1)
    (fun k a1 hd h1 hC => absurd hC (hDirtyPreNone _ _ hd h1).2.2.2.2.1)
    (fun pKey a1 hd h1 hL _ => absurd hL (hDirtyPreNone _ _ hd h1).2.2.1)
    (fun rKey a1 hd h1 hL _ => absurd hL (hDirtyPreNone _ _ hd h1).2.2.2.1)
    (fun mKey a1 _ hd _ h1 _ hL _ _ _ => absurd hL (hDirtyPreNone _ _ hd h1).2.1)
    (fun mKey _ a2 hd _ h2 _ _ hL2 => absurd hL2 (hDirtyPostNoMktIns mKey a2 hd h2).1)
    (fun mKey _ a2 hd _ h2 _ _ hL2 => absurd hL2 (hDirtyPostNoMktIns mKey a2 hd h2).1)
    (fun mKey a1 _ hd h1 _ hL _ _ => absurd hL (hDirtyPreNone _ _ hd h1).2.1)
    (fun _ _ hd hAct => by rcases hAct with ⟨a1, h1, hL1, _, _⟩; exact absurd hL1 (hDirtyPreNone _ _ hd h1).2.2.1)
    (fun m a1 hd h1 hL1 => absurd hL1 (hDirtyPreNone m a1 hd h1).2.1)
    (fun m a2 hd _ h2 => (hDirtyPostNoMktIns m a2 hd h2).1)

/-! ===========================================================================
    SECTION 4: SPL-TRANSFER HANDLERS (OPS 6, 7, 8, 9)
    =========================================================================== -/

/-! #### 4.0 Shared SPL-Op Post-State, Conservation & Freshness Helpers -/

private theorem not_perc_of_splOwner (df : DeploymentFacts) {a : ChainAcct}
    (hOwn : a.owner = splTokenProgId) :
    ¬ isLiveDexAcct df.percProgId a ∧ ¬ isLiveMktAcct df.percProgId a ∧
    ¬ isLivePflAcct df.percProgId a ∧ ¬ isLiveInsAcct df.percProgId a ∧
    ¬ isClosedAcct df.percProgId a :=
  ⟨fun h => df.percProgNeSpl (h.1.symm.trans hOwn),
   fun h => df.percProgNeSpl (h.1.symm.trans hOwn),
   fun h => df.percProgNeSpl (h.1.symm.trans hOwn),
   fun h => df.percProgNeSpl (h.1.symm.trans hOwn),
   fun h => df.percProgNeSpl (h.1.symm.trans hOwn)⟩

private theorem getClockSlot_meta {v : UInt64} {s s' : SvmState}
    (h : Program.getClockSlot s = .ok v s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  unfold Program.getClockSlot at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, h1, h⟩
  rw [stackAlloc_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s2, h2, h⟩
  unfold sysGetClock at h2
  split at h2
  · cases h2; have ⟨h10, _⟩ := bind_require_ok h; exact absurd h10 (by decide)
  · cases h2
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s3, h3, h⟩
    rw [require_ok_iff] at h3; rcases h3 with ⟨_, rfl⟩
    rw [loadU64_ok_iff] at h; rcases h with ⟨_, rfl⟩
    exact ⟨rfl, rfl⟩

private theorem computeMarginWithFloor_meta {effQty markP bps fl r : UInt64} {s s' : SvmState}
    (h : Program.computeMarginWithFloor effQty markP bps fl s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  unfold Program.computeMarginWithFloor at h
  by_cases h0 : (effQty == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, h1, h2⟩
    rw [pure_ok_iff] at h2; rcases h2 with ⟨_, rfl⟩
    unfold Program.computeMarginReq at h1
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h1
    rcases (bind_ok_iff _ _ _ _ _).mp h1 with ⟨_, s2, h2', h3'⟩
    have hm1 := MathSpecs.mulDiv64Ceil_preservesMeta effQty markP POS_SCALE s _ s2 h2'
    have hm2 := MathSpecs.mulDiv64Ceil_preservesMeta _ bps BPS_DEN s2 _ s' h3'
    exact ⟨hm2.2.2.2.2.2.2.2.trans hm1.2.2.2.2.2.2.2, hm2.2.2.2.2.2.2.1.trans hm1.2.2.2.2.2.2.1⟩

private theorem checkAllLegsFreshLoop_true_meta (pflData freshCtx curSlot idx : UInt64)
    (s s' : SvmState)
    (h : Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx true s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  unfold Program.checkAllLegsFreshLoop at h
  by_cases hge : idx ≥ MAX_LEGS
  · simp only [hge, ↓reduceDIte, pure_ok_iff] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  · simp only [hge, ↓reduceDIte] at h
    have h := bind_loadU8_ok h
    have hOne : ∃ s1, s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧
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
            rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, hVer, hRec⟩
            unfold Program.verifyLegMktFresh at hVer
            have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
            have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
            have hVer := bind_loadU64_ok hVer
            rcases do_if_val_jp_ok hVer with ⟨m1, sA, hA, hVer⟩
            have hsA : sA = s := by
              by_cases hc : s.readU64 (freshCtx + 16) > 0
              · simp only [hc, ↓reduceIte] at hA; exact findMktInArrLoop_pure _ _ _ _ _ _ _ hA
              · simp only [hc, ↓reduceIte, pure_ok_iff] at hA; exact hA.2
            subst sA
            have hFound : ∃ mFound, (SolanaM.require (mFound != 0) PErr.stalePortfolioLeg >>= fun _ =>
                Program.verifyLegFreshAgainstMkt pflData (Program.legPtrAt pflData idx) mFound
                  (s.readU64 (freshCtx + 0)) curSlot true) s = .ok () s1 := by
              dsimp only at hVer
              by_cases hc1 : (m1 != 0) = true
              · simp only [hc1, ↓reduceIte] at hVer
                rcases (bind_ok_iff _ _ _ _ _).mp hVer with ⟨mF, sB, hB, hTail⟩
                rw [pure_ok_iff] at hB; rcases hB with ⟨_, rfl⟩; exact ⟨mF, hTail⟩
              · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hVer
                by_cases hc2 : s.readU64 (freshCtx + 32) > 0
                · simp only [hc2, ↓reduceIte] at hVer
                  rcases (bind_ok_iff _ _ _ _ _).mp hVer with ⟨mF, sB, hB, hTail⟩
                  have hsB := findMktInTrailLoop_pure _ _ _ _ _ _ hB; subst sB; exact ⟨mF, hTail⟩
                · simp only [hc2, ↓reduceIte] at hVer
                  rcases (bind_ok_iff _ _ _ _ _).mp hVer with ⟨mF, sB, hB, hTail⟩
                  rw [pure_ok_iff] at hB; rcases hB with ⟨_, rfl⟩; exact ⟨mF, hTail⟩
            rcases hFound with ⟨mFound, hVer⟩
            have ⟨_, hVer⟩ := bind_require_ok hVer
            unfold Program.verifyLegFreshAgainstMkt at hVer
            rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hVer with ⟨_, _, hVer⟩
            rcases bind_pureM_ok (PureM.dataLen _) hVer with ⟨_, _, hVer⟩
            have ⟨_, hVer⟩ := bind_require_ok hVer
            have hVer := bind_loadU32_ok hVer; have ⟨_, hVer⟩ := bind_require_ok hVer
            have hVer := bind_loadU8_ok hVer; have hVer := bind_loadU64_ok hVer
            have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU8_ok hVer
            simp only [Bool.or_true, ↓reduceIte] at hVer
            have ⟨_, hVer⟩ := bind_require_ok hVer; have ⟨_, hVer⟩ := bind_require_ok hVer
            have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU8_ok hVer
            have ⟨_, hVer⟩ := bind_require_ok hVer
            have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
            have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
            have hVer := bind_loadU64_ok hVer
            rcases (bind_ok_iff _ _ _ _ _).mp hVer with ⟨effRaw, sM1, hM1, hVer⟩
            rcases (bind_ok_iff _ _ _ _ _).mp hVer with ⟨expMm, sM2, hM2, hVer⟩
            have hVer := bind_loadU64_ok hVer; rw [require_ok_iff] at hVer; rcases hVer with ⟨_, hsM2⟩; subst hsM2
            have hm1 := MathSpecs.mulDiv64_preservesMeta _ _ _ s _ sM1 hM1
            have hm2 := computeMarginWithFloor_meta hM2
            exact ⟨s1, hm2.1.trans hm1.2.2.2.2.2.2.2, hm2.2.trans hm1.2.2.2.2.2.2.1, hRec⟩
          · simp only [hFC, Bool.false_eq_true, ↓reduceIte] at h; exact ⟨s, rfl, rfl, h⟩
        · simp only [hSide, Bool.false_eq_true, ↓reduceIte] at h; exact ⟨s, rfl, rfl, h⟩
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at h; exact ⟨s, rfl, rfl, h⟩
    rcases hOne with ⟨s1, hc1, hp1, hRec⟩
    have ⟨hc2, hp2⟩ := checkAllLegsFreshLoop_true_meta pflData freshCtx curSlot (idx + 1) s1 s' hRec
    exact ⟨hc2.trans hc1, hp2.trans hp1⟩
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hge' => hge (UInt64.le_iff_toNat_le.mpr hge')
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add]; change (idx.toNat + 1) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]; omega

/-- Pre- and post-tx SPL token slot (`owner = splTokenProgId ∧ dataLen = 165`) is never a Percolator account. -/
private theorem spl_slot_nonperc
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hOwn : accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = splTokenProgId)
    (hDL : (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165)
    (hOwnAgree : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDLAgree : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    (∀ a1, c.accts (metas[j]'hj).key = some a1 → a1.owner = splTokenProgId ∧ a1.data.size = 165) ∧
    (∀ a2, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some a2 → a2.owner = splTokenProgId ∧ a2.data.size = 165) := by
  have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
  have hSz := spl_slot_size_eq hB hj hnd hDL
  have hPre : ∀ a1, c.accts (metas[j]'hj).key = some a1 → a1.owner = splTokenProgId ∧ a1.data.size = 165 := fun a1 h1 => by
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a1 := by unfold Chain.acctOrEmpty; rw [h1]
    exact ⟨by rw [← hOr, ← hI.2.2.2.2.1]; exact hOwn, hOr ▸ hSz⟩
  refine ⟨hPre, fun a2 h2 => ?_⟩
  by_cases hW : metaIsWritable metas (metas[j]'hj).key = true
  · rw [commitTx_writable_at_slot c metas signers sPost hW hj rfl hnd] at h2; cases h2
    have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hI.2.1; omega)
    have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hI.2.1; omega)
    have hOwn2 : readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = splTokenProgId :=
      (readPubkey_eq_of_mem_agree (by change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat + 32 ≤ 2 ^ 64; rw [h40]; have := hI.2.1; omega)
        (fun x hx => hOwnAgree x hx)).trans hOwn
    have hDL2 : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 :=
      (readU64_eq_of_mem_agree (by rw [h80]; have := hI.2.1; omega) (fun x hx => hDLAgree x hx)).trans hDL
    exact ⟨hOwn2, by rw [readChainAcctFromSlot_size, hDL2]; rfl⟩
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hW)] at h2
    exact hPre a2 h2

/-- Post-tx `ChainAcct.isInitSplTokenV1` & field preservation for a writable non-dup SPL token slot
    whose only data change is `splAmount` (`data + [64..72)`). -/
private theorem spl_slot_post_v1
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) ≠ 0)
    {vPre : ChainAcct} (hvPre : c.accts (metas[j]'hj).key = some vPre)
    (hvSpl : vPre.isInitSplTokenV1) (hvDel : vPre.splDelegateOpt = 0)
    (hOwnAgree : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDLAgree : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDataAgree : ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 165 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {newAmt : UInt64}
    (hAmt : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) = newAmt) :
    ∃ vPost : ChainAcct, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some vPost ∧
      vPost.isInitSplTokenV1 ∧ vPost.splMint = vPre.splMint ∧ vPost.splOwner = vPre.splOwner ∧
      vPost.splDelegateOpt = 0 ∧ vPost.splAmount = newAmt := by
  have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
  have hW := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hj hnd hWrt
  have hCommit := commitTx_writable_at_slot c metas signers sPost hW hj rfl hnd
  let vPost := readChainAcctFromSlot sPost (metas[j]'hj).key
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).executable
  have hOr : c.acctOrEmpty (metas[j]'hj).key = vPre := by unfold Chain.acctOrEmpty; rw [hvPre]
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hI.2.1; omega)
  have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ABI.accDataLenOffset 80 (by have := hI.2.1; omega)
  have hDL0 : (serializeTx c metas signers ix df.percProgId).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 := by
    rw [hI.2.2.2.2.2.2.1, hOr, hvSpl.2.1]; rfl
  have hOwn2 : vPost.owner = splTokenProgId := by
    change readPubkey sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) = _
    rw [readPubkey_eq_of_mem_agree (by rw [h40]; have := hI.2.1; omega)
      (fun x hx => hOwnAgree x hx)]
    exact (hI.2.2.2.2.1.trans (hOr ▸ hvSpl.1))
  have hDL2 : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165 :=
    (readU64_eq_of_mem_agree (by rw [h80]; have := hI.2.1; omega) (fun x hx => hDLAgree x hx)).trans hDL0
  have hSz2 : vPost.data.size = 165 := by rw [readChainAcctFromSlot_size, hDL2]; rfl
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hByte : ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) → byteArrayRead vPost.data i = byteArrayRead vPre.data i := fun i hi hout => by
    have hPB : ∀ m, m < vPre.data.size → byteArrayRead vPost.data m =
        sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat m) := fun m hm =>
      readChainAcctFromSlot_byte sPost _ _ _ m (by rw [hDL2]; change m < 165; rw [hvSpl.2.1] at hm; exact hm)
    refine slot_byte_eq_of_mem_agree (progId := df.percProgId) hB hj rfl hnd hvPre hPB (by rw [hvSpl.2.1]; exact hi) ?_
    have hiNW := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
      (b := UInt64.ofNat i) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have := hI.2.1; omega)
    have h64 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by have := hI.2.1; omega)
    exact hDataAgree _ ⟨by rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega,
                        by rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega⟩
      (fun hin => by unfold inSpan at hin; rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  refine ⟨vPost, hCommit, ⟨hOwn2, hSz2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold ChainAcct.splState; rw [hByte 108 (by decide) (Or.inr (by decide))]; exact hvSpl.2.2
  · exact Spec.byteArrayReadPubkey_eq_of_bytes (fun m hm => hByte (0 + m) (by omega) (Or.inl (by omega)))
  · exact Spec.byteArrayReadPubkey_eq_of_bytes (fun m hm => hByte (32 + m) (by omega) (Or.inl (by omega)))
  · exact (Spec.byteArrayReadU32_eq_of_bytes (fun m hm => hByte (72 + m) (by omega) (Or.inr (by omega)))).trans hvDel
  · unfold ChainAcct.splAmount
    rw [readChainAcctFromSlot_readU64 sPost _ _ _ 64 (by rw [hDL2]; decide) (by have := hI.2.1; omega)]; exact hAmt

/-- Post-tx live `Dex` at slot 0 when only `[88..112)` (`vaultBalance`, `totalCapital`, `totalInsurance`) changed. -/
private theorem dex_mut_4b_post
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'h0).key = true)
    {dPre : ChainAcct} (hdPre : c.accts (metas[0]'h0).key = some dPre)
    (hdLive : isLiveDexAcct df.percProgId dPre)
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) dPre.data.size x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 88) 24 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {newV newC newI : UInt64}
    (hV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = newV)
    (hC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = newC)
    (hI_ : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = newI) :
    ∃ dPost : ChainAcct, (commitTx c metas signers sPost).accts (metas[0]'h0).key = some dPost ∧
      isLiveDexAcct df.percProgId dPost ∧
      (∀ i, DexBirthFrozenOff i → byteArrayRead dPost.data i = byteArrayRead dPre.data i) ∧
      acctDexQuoteMint dPost = acctDexQuoteMint dPre ∧
      acctDexVaultPda dPost = acctDexVaultPda dPre ∧
      acctDexVaultBalance dPost = newV ∧ acctDexTotalCapital dPost = newC ∧
      acctDexTotalInsurance dPost = newI ∧
      acctDexTotalResidual dPost = acctDexTotalResidual dPre ∧
      acctDexTotalRewards dPost = acctDexTotalRewards dPre ∧
      ¬ isLiveMktAcct df.percProgId dPost ∧ ¬ isLivePflAcct df.percProgId dPost ∧
      ¬ isLiveInsAcct df.percProgId dPost ∧ ¬ isClosedAcct df.percProgId dPost := by
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hdSz : dPre.data.size = 128 := hdLive.2.1
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)
  have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) ABI.accDataLenOffset 80 (by have := hI0.2.1; omega)
  have h88 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 88 88 (by have := hI0.2.1; omega)
  have hCommit := commitTx_writable_at_slot c metas signers sPost hW0 h0 rfl hnd0
  let dPost := readChainAcctFromSlot sPost (metas[0]'h0).key
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty (metas[0]'h0).key).executable
  have hHdr := slot_hdr_agree_of_memOut hB h0 hnd0
    (fun x hx => hOut x (by unfold inSpanNat at hx; have := hI0.1; omega)
      (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega)
      (fun hin => by unfold inSpanNat at hx hin; rw [h88] at hin; omega))
  have hOwn2 : dPost.owner = df.percProgId :=
    (readPubkey_eq_of_mem_agree (by change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + 40).toNat + 32 ≤ 2 ^ 64; rw [h40]; have := hI0.2.1; omega)
      hHdr.1).trans (hI0.2.2.2.2.1.trans (hOr0 ▸ hdLive.1))
  have hDL2 : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 + ABI.accDataLenOffset) = 128 := by
    rw [readU64_eq_of_mem_agree (by rw [h80]; have := hI0.2.1; omega) hHdr.2, hI0.2.2.2.2.2.2.1, hOr0, hdSz]; rfl
  have hSz2 : dPost.data.size = 128 := by rw [readChainAcctFromSlot_size, hDL2]; rfl
  have hByte : ∀ i : Nat, i < 128 → (i < 88 ∨ 112 ≤ i) → byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    have hPB : ∀ m, m < dPre.data.size → byteArrayRead dPost.data m =
        sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + UInt64.ofNat m) := fun m hm =>
      readChainAcctFromSlot_byte sPost _ _ _ m (by rw [hDL2]; change m < 128; rw [hdSz] at hm; exact hm)
    refine slot_byte_eq_of_mem_agree (progId := df.percProgId) hB h0 rfl hnd0 hdPre hPB (by rw [hdSz]; exact hi) ?_
    have hiNW := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))
      (b := UInt64.ofNat i) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have := hI0.2.1; omega)
    exact hOut _ (by rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have := hI0.1; omega)
      (by unfold inSlotFull inSpanNat; rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
      (fun hin => by unfold inSpanNat at hin; rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h88] at hin; omega)
  have hBF : ∀ i, DexBirthFrozenOff i → byteArrayRead dPost.data i = byteArrayRead dPre.data i :=
    fun i hi => hByte i (by unfold DexBirthFrozenOff at hi; omega) (Or.inl (by unfold DexBirthFrozenOff at hi; omega))
  have hBFf := dexBirthFrozen_preserves_fields hBF
  have hMag2 : acctMagic dPost = MAGIC_DEX := hBFf.1.trans hdLive.2.2
  refine ⟨dPost, hCommit, ⟨hOwn2, hSz2, hMag2⟩, hBF, hBFf.2.2.2.2.2.1, hBFf.2.2.2.2.2.2,
    ?_, ?_, ?_,
    Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (112 + m) (by omega) (Or.inr (by omega))),
    Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (120 + m) (by omega) (Or.inr (by omega))),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide)⟩
  · change byteArrayReadU64 dPost.data 88 = _; rw [readChainAcctFromSlot_readU64 sPost _ _ _ 88 (by rw [hDL2]; decide) (by have := hI0.2.1; omega)]; exact hV
  · change byteArrayReadU64 dPost.data 96 = _; rw [readChainAcctFromSlot_readU64 sPost _ _ _ 96 (by rw [hDL2]; decide) (by have := hI0.2.1; omega)]; exact hC
  · change byteArrayReadU64 dPost.data 104 = _; rw [readChainAcctFromSlot_readU64 sPost _ _ _ 104 (by rw [hDL2]; decide) (by have := hI0.2.1; omega)]; exact hI_

/-- Post-tx live `Portfolio` at slot 1 when only `PflOff.capital` (`[88..96)`) changed (Ops `6`, `7`). -/
private theorem pfl_cap_mut_post
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hW1 : metaIsWritable metas (metas[1]'h1).key = true)
    {fPre : ChainAcct} (hfPre : c.accts (metas[1]'h1).key = some fPre)
    (hfLive : isLivePflAcct df.percProgId fPre)
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) fPre.data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {newCap : UInt64}
    (hCap : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) = newCap) :
    ∃ fPost : ChainAcct, (commitTx c metas signers sPost).accts (metas[1]'h1).key = some fPost ∧
      isLivePflAcct df.percProgId fPost ∧
      acctPflDex fPost = acctPflDex fPre ∧ acctPflOwner fPost = acctPflOwner fPre ∧
      acctPflMatcherCtx fPost = acctPflMatcherCtx fPre ∧
      acctPflTotalLockedMm fPost = acctPflTotalLockedMm fPre ∧
      allLegsBytesEq fPre fPost ∧ acctPflCapital fPost = newCap ∧
      ¬ isLiveDexAcct df.percProgId fPost ∧ ¬ isLiveMktAcct df.percProgId fPost ∧
      ¬ isLiveInsAcct df.percProgId fPost ∧ ¬ isClosedAcct df.percProgId fPost := by
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hfSz : fPre.data.size = 976 := hfLive.2.1
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)
  have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) ABI.accDataLenOffset 80 (by have := hI1.2.1; omega)
  have h88 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.capital 88 (by have := hI1.2.1; omega)
  have hCommit := commitTx_writable_at_slot c metas signers sPost hW1 h1 rfl hnd1
  let fPost := readChainAcctFromSlot sPost (metas[1]'h1).key
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty (metas[1]'h1).key).executable
  have hHdr := slot_hdr_agree_of_memOut hB h1 hnd1
    (fun x hx => hOut x (by unfold inSpanNat at hx; have := hI1.1; omega)
      (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega)
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [h88] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have hOwn2 : fPost.owner = df.percProgId :=
    (readPubkey_eq_of_mem_agree (by change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + 40).toNat + 32 ≤ 2 ^ 64; rw [h40]; have := hI1.2.1; omega)
      hHdr.1).trans (hI1.2.2.2.2.1.trans (hOr1 ▸ hfLive.1))
  have hDL2 : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset) = 976 := by
    rw [readU64_eq_of_mem_agree (by rw [h80]; have := hI1.2.1; omega) hHdr.2, hI1.2.2.2.2.2.2.1, hOr1, hfSz]; rfl
  have hSz2 : fPost.data.size = 976 := by rw [readChainAcctFromSlot_size, hDL2]; rfl
  have hByte : ∀ i : Nat, i < 976 → (i < 88 ∨ 96 ≤ i) → byteArrayRead fPost.data i = byteArrayRead fPre.data i := fun i hi hout => by
    have hPB : ∀ m, m < fPre.data.size → byteArrayRead fPost.data m =
        sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat m) := fun m hm =>
      readChainAcctFromSlot_byte sPost _ _ _ m (by rw [hDL2]; change m < 976; rw [hfSz] at hm; exact hm)
    refine slot_byte_eq_of_mem_agree (progId := df.percProgId) hB h1 rfl hnd1 hfPre hPB (by rw [hfSz]; exact hi) ?_
    have hiNW := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (b := UInt64.ofNat i) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have := hI1.2.1; omega)
    exact hOut _ (by rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have := hI1.1; omega)
      (by unfold inSlotFull inSpanNat; rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
      (fun hin => by unfold inSpan at hin; rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h88] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hMag2 : acctMagic fPost = MAGIC_PORTFOLIO :=
    (Spec.byteArrayReadU32_eq_of_bytes (fun m hm => hByte (0 + m) (by omega) (Or.inl (by omega)))).trans hfLive.2.2
  refine ⟨fPost, hCommit, ⟨hOwn2, hSz2, hMag2⟩,
    Spec.byteArrayReadPubkey_eq_of_bytes (fun m hm => hByte (24 + m) (by omega) (Or.inl (by omega))),
    Spec.byteArrayReadPubkey_eq_of_bytes (fun m hm => hByte (56 + m) (by omega) (Or.inl (by omega))),
    Spec.byteArrayReadPubkey_eq_of_bytes (fun m hm => hByte (112 + m) (by omega) (Or.inr (by omega))),
    Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (16 + m) (by omega) (Or.inl (by omega))),
    fun sIdx hsIdx m hm => (hByte (legOffNat sIdx + m)
      (by unfold legOffNat; have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; rw [h104] at hm; rw [h144, h104]; have := Nat.mul_le_mul_right 104 (show sIdx ≤ 7 by omega); omega)
      (Or.inr (by unfold legOffNat; have : PflOff.headerSize.toNat = 144 := rfl; omega))).symm,
    ?_,
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide)⟩
  change byteArrayReadU64 fPost.data 88 = _; rw [readChainAcctFromSlot_readU64 sPost _ _ _ 88 (by rw [hDL2]; decide) (by have := hI1.2.1; omega)]; exact hCap

/-- Post-tx live `Market` at slot 1 when only `MktOff.insurance` (`[184..192)`) and
    `MktOff.totalInsShares` (`[200..208)`) changed (Ops `8`, `9`). -/
private theorem mkt_ins_mut_post
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hW1 : metaIsWritable metas (metas[1]'h1).key = true)
    {mPre : ChainAcct} (hmPre : c.accts (metas[1]'h1).key = some mPre)
    (hmLive : isLiveMktAcct df.percProgId mPre)
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) mPre.data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {newIns newTotSh : UInt64}
    (hIns : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = newIns)
    (hTotSh : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) = newTotSh) :
    ∃ mPost : ChainAcct, (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mPost ∧
      isLiveMktAcct df.percProgId mPost ∧
      (∀ i, MktBirthFrozenOff i → byteArrayRead mPost.data i = byteArrayRead mPre.data i) ∧
      acctMktInsurance mPost = newIns ∧ acctMktTotalInsShares mPost = newTotSh ∧
      acctMktDeficitMode mPost = acctMktDeficitMode mPre ∧
      (ChainMktNoBankruptcyNoAdl df.percProgId mPre → ChainMktNoBankruptcyNoAdl df.percProgId mPost) ∧
      (ChainMktAdlProRataInv df.percProgId mPre → ChainMktAdlProRataInv df.percProgId mPost) ∧
      (MktValueEvent.zero (metas[1]'h1).key).valid mPre mPost ∧
      ¬ isLiveDexAcct df.percProgId mPost ∧ ¬ isLivePflAcct df.percProgId mPost ∧
      ¬ isLiveInsAcct df.percProgId mPost ∧ ¬ isClosedAcct df.percProgId mPost := by
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hmSz : mPre.data.size = 360 := hmLive.2.1
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)
  have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) ABI.accDataLenOffset 80 (by have := hI1.2.1; omega)
  have h184 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.insurance 184 (by have := hI1.2.1; omega)
  have h200 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.totalInsShares 200 (by have := hI1.2.1; omega)
  have hCommit := commitTx_writable_at_slot c metas signers sPost hW1 h1 rfl hnd1
  let mPost := readChainAcctFromSlot sPost (metas[1]'h1).key
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty (metas[1]'h1).key).executable
  have hHdr := slot_hdr_agree_of_memOut hB h1 hnd1
    (fun x hx => hOut x (by unfold inSpanNat at hx; have := hI1.1; omega)
      (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega)
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [h184] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [h200] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have hOwn2 : mPost.owner = df.percProgId :=
    (readPubkey_eq_of_mem_agree (by change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + 40).toNat + 32 ≤ 2 ^ 64; rw [h40]; have := hI1.2.1; omega)
      hHdr.1).trans (hI1.2.2.2.2.1.trans (hOr1 ▸ hmLive.1))
  have hDL2 : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 + ABI.accDataLenOffset) = 360 := by
    rw [readU64_eq_of_mem_agree (by rw [h80]; have := hI1.2.1; omega) hHdr.2, hI1.2.2.2.2.2.2.1, hOr1, hmSz]; rfl
  have hSz2 : mPost.data.size = 360 := by rw [readChainAcctFromSlot_size, hDL2]; rfl
  have hByte : ∀ i : Nat, i < 360 → ¬ (184 ≤ i ∧ i < 192) → ¬ (200 ≤ i ∧ i < 208) →
      byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hn1 hn2 => by
    have hPB : ∀ m, m < mPre.data.size → byteArrayRead mPost.data m =
        sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + UInt64.ofNat m) := fun m hm =>
      readChainAcctFromSlot_byte sPost _ _ _ m (by rw [hDL2]; change m < 360; rw [hmSz] at hm; exact hm)
    refine slot_byte_eq_of_mem_agree (progId := df.percProgId) hB h1 rfl hnd1 hmPre hPB (by rw [hmSz]; exact hi) ?_
    have hiNW := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      (b := UInt64.ofNat i) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have := hI1.2.1; omega)
    exact hOut _ (by rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have := hI1.1; omega)
      (by unfold inSlotFull inSpanNat; rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
      (fun hin => by unfold inSpan at hin; rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h184] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (fun hin => by unfold inSpan at hin; rw [hiNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h200] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hBF : ∀ i, MktBirthFrozenOff i → byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi =>
    hByte i (by unfold MktBirthFrozenOff at hi; omega) (by unfold MktBirthFrozenOff at hi; omega) (by unfold MktBirthFrozenOff at hi; omega)
  have hMag2 : acctMagic mPost = MAGIC_MARKET := (mktBirthFrozen_preserves_fields hBF).1.trans hmLive.2.2
  have hDef : acctMktDeficitMode mPost = acctMktDeficitMode mPre := hByte 5 (by decide) (by omega) (by omega)
  have hOiL : acctMktOiLong mPost = acctMktOiLong mPre := Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (208 + m) (by omega) (by omega) (by omega))
  have hOiS : acctMktOiShort mPost = acctMktOiShort mPre := Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (216 + m) (by omega) (by omega) (by omega))
  have hRL : acctMktRawBasisLong mPost = acctMktRawBasisLong mPre := Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (224 + m) (by omega) (by omega) (by omega))
  have hRS : acctMktRawBasisShort mPost = acctMktRawBasisShort mPre := Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (232 + m) (by omega) (by omega) (by omega))
  have hAL : acctMktAdlLong mPost = acctMktAdlLong mPre := Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (240 + m) (by omega) (by omega) (by omega))
  have hAS : acctMktAdlShort mPost = acctMktAdlShort mPre := Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (248 + m) (by omega) (by omega) (by omega))
  have hRP : acctMktRealizedPool mPost = acctMktRealizedPool mPre := Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (176 + m) (by omega) (by omega) (by omega))
  have hPP : acctMktTotalPosPnl mPost = acctMktTotalPosPnl mPre := Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (192 + m) (by omega) (by omega) (by omega))
  refine ⟨mPost, hCommit, ⟨hOwn2, hSz2, hMag2⟩, hBF, ?_, ?_, hDef,
    fun hNB _ => by rw [hDef, hOiL, hOiS, hRL, hRS, hAL, hAS]; exact hNB hmLive,
    fun hAdl _ => by rw [hOiL, hOiS, hRL, hRS, hAL, hAS]; exact hAdl hmLive,
    by unfold MktValueEvent.valid MktValueEvent.zero; dsimp only; rw [hPP, hRP]; exact ⟨(fun h => by cases h), by omega⟩,
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide)⟩
  · change byteArrayReadU64 mPost.data 184 = _; rw [readChainAcctFromSlot_readU64 sPost _ _ _ 184 (by rw [hDL2]; decide) (by have := hI1.2.1; omega)]; exact hIns
  · change byteArrayReadU64 mPost.data 200 = _; rw [readChainAcctFromSlot_readU64 sPost _ _ _ 200 (by rw [hDL2]; decide) (by have := hI1.2.1; omega)]; exact hTotSh

/-- Reusable `ChainDexConserved` preservation for inflow ops (`Op 6`, `Op 8`: `src → vaultPda`). -/
private theorem dexConserved_of_inflow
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
    {k0 kSrc kVlt : Pubkey} {dPre dPost : ChainAcct} {amt : UInt64}
    (hdPre : c.accts k0 = some dPre) (hdPost : (commitTx c metas signers sPost).accts k0 = some dPost)
    (hdPostLive : isLiveDexAcct df.percProgId dPost)
    (hQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre) (hVP : acctDexVaultPda dPost = acctDexVaultPda dPre)
    (hVltKey : acctDexVaultPda dPre = kVlt)
    (hVPost : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat + amt.toNat)
    (h4BPost : acctDexFourBuckets dPost = acctDexFourBuckets dPre + amt.toNat)
    (hOtherNotDex : ∀ k a1, DirtyKeys k → k ≠ k0 → c.accts k = some a1 → ¬ isLiveDexAcct df.percProgId a1)
    (hOtherNotSpl : ∀ k a1, DirtyKeys k → k ≠ kSrc → k ≠ kVlt → c.accts k = some a1 → ¬ a1.isInitSplTokenV1)
    (hSrcNotVault : ∀ vA, c.accts kSrc = some vA → vA.isInitSplTokenV1 → vA.splOwner = df.vaultPdaKey →
      vA.splDelegateOpt = 0 → False)
    (hVltPost : ∀ vA, c.accts kVlt = some vA → vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
      ∃ vPost, (commitTx c metas signers sPost).accts kVlt = some vPost ∧
        vPost.isInitSplTokenV1 ∧ vPost.splMint = vA.splMint ∧ vPost.splOwner = vA.splOwner ∧
        vPost.splDelegateOpt = 0 ∧ vPost.splAmount.toNat = vA.splAmount.toNat + amt.toNat) :
    ChainDexConserved df c → ChainDexConserved df (commitTx c metas signers sPost) := fun hCons => by
  rcases hCons with ⟨hVT, dA, vA, hdA, hdL, hA_qm, hA_vp, hA_4b, hvA, hvSpl, hvM, hvO, hvD, hvLe⟩
  have hNeSrc : df.vaultTokKey ≠ kSrc := fun hEq =>
    hSrcNotVault vA (hEq ▸ hvA) hvSpl hvO hvD
  by_cases hDexEq : df.dexKey = k0
  · subst hDexEq; rw [hdPre] at hdA; cases hdA
    have hVltEq : df.vaultTokKey = kVlt := hVT.trans (hA_vp.symm.trans hVltKey)
    obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ := hVltPost vA (hVltEq ▸ hvA) hvSpl hvD
    exact ⟨hVT, dPost, vPost, hdPost, hdPostLive, hQM.trans hA_qm, hVP.trans hA_vp,
      by omega, hVltEq ▸ hvPost, hvSpl2, hvM2.trans hvM, hvO2.trans hvO, hvD2, by omega⟩
  · have hdSame := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
      (fun hd => hOtherNotDex df.dexKey dA hd hDexEq hdA hdL) hdA
    by_cases hVltEq : df.vaultTokKey = kVlt
    · obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ := hVltPost vA (hVltEq ▸ hvA) hvSpl hvD
      exact ⟨hVT, dA, vPost, hdSame, hdL, hA_qm, hA_vp, hA_4b, hVltEq ▸ hvPost, hvSpl2,
        hvM2.trans hvM, hvO2.trans hvO, hvD2, by omega⟩
    · have hvSame := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
        (fun hd => hOtherNotSpl df.vaultTokKey vA hd hNeSrc hVltEq hvA hvSpl) hvA
      exact ⟨hVT, dA, vA, hdSame, hdL, hA_qm, hA_vp, hA_4b, hvSame, hvSpl, hvM, hvO, hvD, hvLe⟩

/-- Reusable `ChainDexConserved` preservation for outflow ops (`Op 7`, `Op 9`: `vaultPda → dst`). -/
private theorem dexConserved_of_outflow
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {k0 kVlt kDst : Pubkey} {dPre dPost : ChainAcct} {amt : UInt64} {bump : UInt8}
    (hdPre : c.accts k0 = some dPre) (hdPost : (commitTx c metas signers sPost).accts k0 = some dPost)
    (hdPostLive : isLiveDexAcct df.percProgId dPost)
    (hQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre) (hVP : acctDexVaultPda dPost = acctDexVaultPda dPre)
    (hVltKey : acctDexVaultPda dPre = kVlt)
    (hVPost : (acctDexVaultBalance dPost).toNat + amt.toNat = (acctDexVaultBalance dPre).toNat)
    (h4BPost : acctDexFourBuckets dPost + amt.toNat = acctDexFourBuckets dPre)
    (hPdaAuth : kVlt ∈ signers ∨
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT k0 bump) (pubkeyToBytes df.percProgId) = pubkeyToBytes kVlt)
    (hOtherNotDex : ∀ k a1, DirtyKeys k → k ≠ k0 → c.accts k = some a1 → ¬ isLiveDexAcct df.percProgId a1)
    (hOtherNotSpl : ∀ k a1, DirtyKeys k → k ≠ kVlt → k ≠ kDst → c.accts k = some a1 → ¬ a1.isInitSplTokenV1)
    (hVltPost : ∀ vA, c.accts kVlt = some vA → vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
      ∃ vPost, (commitTx c metas signers sPost).accts kVlt = some vPost ∧
        vPost.isInitSplTokenV1 ∧ vPost.splMint = vA.splMint ∧ vPost.splOwner = vA.splOwner ∧
        vPost.splDelegateOpt = 0 ∧ vPost.splAmount.toNat + amt.toNat = vA.splAmount.toNat)
    (hDstPost : ∀ vA, c.accts kDst = some vA → vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
      ∃ vPost, (commitTx c metas signers sPost).accts kDst = some vPost ∧
        vPost.isInitSplTokenV1 ∧ vPost.splMint = vA.splMint ∧ vPost.splOwner = vA.splOwner ∧
        vPost.splDelegateOpt = 0 ∧ vPost.splAmount.toNat = vA.splAmount.toNat + amt.toNat) :
    ChainDexConserved df c → ChainDexConserved df (commitTx c metas signers sPost) := fun hCons => by
  rcases hCons with ⟨hVT, dA, vA, hdA, hdL, hA_qm, hA_vp, hA_4b, hvA, hvSpl, hvM, hvO, hvD, hvLe⟩
  by_cases hDexEq : df.dexKey = k0
  · subst hDexEq; rw [hdPre] at hdA; cases hdA
    have hVltEq : df.vaultTokKey = kVlt := hVT.trans (hA_vp.symm.trans hVltKey)
    obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ := hVltPost vA (hVltEq ▸ hvA) hvSpl hvD
    exact ⟨hVT, dPost, vPost, hdPost, hdPostLive, hQM.trans hA_qm, hVP.trans hA_vp,
      by omega, hVltEq ▸ hvPost, hvSpl2, hvM2.trans hvM, hvO2.trans hvO, hvD2, by omega⟩
  · have hNeVlt : df.vaultTokKey ≠ kVlt := fun hEq => by
      have hPdaEq : kVlt = df.vaultPdaKey := hEq.symm.trans hVT
      rcases hPdaAuth with hSig | hPda
      · exact hVaultNotSig (hPdaEq ▸ hSig)
      · rw [hPdaEq, ← tcb.vaultPdaDerived] at hPda
        exact hDexEq (tcb.vaultPdaTargetSeedUnique k0 bump hPda).1.symm
    have hdSame := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
      (fun hd => hOtherNotDex df.dexKey dA hd hDexEq hdA hdL) hdA
    by_cases hDstEq : df.vaultTokKey = kDst
    · obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ := hDstPost vA (hDstEq ▸ hvA) hvSpl hvD
      exact ⟨hVT, dA, vPost, hdSame, hdL, hA_qm, hA_vp, hA_4b, hDstEq ▸ hvPost, hvSpl2,
        hvM2.trans hvM, hvO2.trans hvO, hvD2, by omega⟩
    · have hvSame := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
        (fun hd => hOtherNotSpl df.vaultTokKey vA hd hNeVlt hDstEq hvA hvSpl) hvA
      exact ⟨hVT, dA, vA, hdSame, hdL, hA_qm, hA_vp, hA_4b, hvSame, hvSpl, hvM, hvO, hvD, hvLe⟩

/-! #### 4.1 Op 6 (`DepositCollateral`) — Compiled `ChainStepSummary` -/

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
  let s0 := serializeTx c metas signers ix df.percProgId
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleDepositCollateral at hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ixV, progId⟩, sP, hParse, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hParse
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  have h6 : 6 < metas.length := by omega
  have ⟨_, k⟩ := bind_require_ok k
  rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, hSig2, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt0, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hDexEq, k⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, hNe35, k⟩
  have k := bind_loadU64_ok k
  have ⟨hAmtPosB, k⟩ := bind_require_ok k
  have k := bind_loadU8_ok k
  let amt := s0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1)
  have hAmtPos : 0 < amt.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB)
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s1, hCpi, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s2, hAdd1, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s3, hAdd2, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s4, hAdd3, k⟩
  have k := bind_loadU64_ok k; have k := bind_loadU64_ok k
  have ⟨hLogMem, _⟩ := log64_spec _ _ _ _ _ s4 sPost k
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_live4 hB h0 hnd0 (by decide) hChk0
  obtain ⟨fPre, hfPre, hfOwn, hfSz, hfMag⟩ := slot_checked_live4 hB h1 hnd1 (by decide) hChk1
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hW0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrt0).1
  have hW1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff _ _ _).mp hWrt1).1
  have hSig2Mem : (metas[2]'h2).key ∈ signers := hI2.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff _ _ _).mp hSig2).1
  have hVM' := (prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hVM
  have hD35 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h3 h5 (by omega) hnd3 hnd5
  have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
  have hCpi0 : s0.cpiHandler = defaultCpiHandler := rfl
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases cpi_tokenTransferChecked_ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
      amt _ s0 s1 (by rw [hSp0]; decide) (by rw [hSp0]; exact Nat.le_refl _) hCpi0 hVM'.2.2.2.1
      ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe35).1
      ⟨hI3.1, by have := hI3.2.1; omega⟩ ⟨hI5.1, by have := hI5.2.1; omega⟩
      ⟨hI6.1, by have := hI6.2.1; omega⟩ ⟨hI2.1, by have := hI2.2.1; omega⟩
      (hD35.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hCpi with
    ⟨_, _, _, _, hOwn3, hOwn5, hDL3, hDL5, hWrt3, hWrt5, _, _, _, hDstNoWrap, _, hDstAmt1, hFrCpi, hFrCpiDel0⟩
  have hSpan0 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hSpan1 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz])
  have ⟨hAdd1NW, _, hAdd1R, _, hAdd1F⟩ := DoStep.memLoadAddStoreU64_ok (hSpan0.off_noWrap (by decide) (by decide)).2.1 hAdd1
  have ⟨hAdd2NW, _, hAdd2R, _, hAdd2F⟩ := DoStep.memLoadAddStoreU64_ok (hSpan0.off_noWrap (by decide) (by decide)).2.1 hAdd2
  have ⟨hAdd3NW, _, hAdd3R, _, hAdd3F⟩ := DoStep.memLoadAddStoreU64_ok (hSpan1.off_noWrap (by decide) (by decide)).2.1 hAdd3
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hPD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hI3.2.1; omega)
  have hPD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; omega)
  have hSz3 := spl_slot_size_eq hB h3 hnd3 hDL3
  have hSz5 := spl_slot_size_eq hB h5 hnd5 hDL5
  have hDisjSlot : ∀ {a b : Nat} (ha : a < metas.length) (hb : b < metas.length), a ≠ b →
      ((txAccSpecs c metas signers)[a]'(by rw [txAccSpecs_length]; exact ha)).isDup = false →
      ((txAccSpecs c metas signers)[b]'(by rw [txAccSpecs_length]; exact hb)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) (c.acctOrEmpty (metas[a]'ha).key).data.size x →
           inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b) (c.acctOrEmpty (metas[b]'hb).key).data.size x → False :=
    fun ha hb hab hnda hndb x hxa hxb => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB ha hb hab hnda hndb hxb hxa
  have hS1Ag0 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x → s1.mem x = s0.mem x := fun x hx =>
    hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI0.1; omega)
      (fun hin => hDisjSlot h0 h3 (by omega) hnd0 hnd3 x (by rw [hOr0, hdSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
      (fun hin => hDisjSlot h0 h5 (by omega) hnd0 hnd5 x (by rw [hOr0, hdSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
      (fun hin => hDisjSlot h0 h3 (by omega) hnd0 hnd3 x (by rw [hOr0, hdSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))
      (fun hin => hDisjSlot h0 h5 (by omega) hnd0 hnd5 x (by rw [hOr0, hdSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin))
  have hS1Ag1 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 976 x → s1.mem x = s0.mem x := fun x hx =>
    hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI1.1; omega)
      (fun hin => hDisjSlot h1 h3 (by omega) hnd1 hnd3 x (by rw [hOr1, hfSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
      (fun hin => hDisjSlot h1 h5 (by omega) hnd1 hnd5 x (by rw [hOr1, hfSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
      (fun hin => hDisjSlot h1 h3 (by omega) hnd1 hnd3 x (by rw [hOr1, hfSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))
      (fun hin => hDisjSlot h1 h5 (by omega) hnd1 hnd5 x (by rw [hOr1, hfSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin))
  have hPostOut01 : ∀ x,
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) 8 x →
      sPost.mem x = s1.mem x := fun x h1' h2' h3' => by
    rw [hLogMem, hAdd3F x h3', hAdd2F x h2', hAdd1F x h1']
  let DirtyKeys : Pubkey → Prop := fun k =>
    k = (metas[0]'h0).key ∨ k = (metas[1]'h1).key ∨ k = (metas[3]'h3).key ∨ k = (metas[5]'h5).key
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = s0.mem x := fun x hx hNotD => by
    rw [hPostOut01 x
      (fun hin => hNotD 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hNotD 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hNotD 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))]
    exact hFrCpi x hx
      (fun hin => hNotD 3 h3 hnd3 (Or.inr (Or.inr (Or.inl rfl))) (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
      (fun hin => hNotD 5 h5 hnd5 (Or.inr (Or.inr (Or.inr rfl))) (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
      (fun hin => hNotD 3 h3 hnd3 (Or.inr (Or.inr (Or.inl rfl))) (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))
      (fun hin => hNotD 5 h5 hnd5 (Or.inr (Or.inr (Or.inr rfl))) (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin))
  -- Exact pre/post reads on Dex (slot 0) and Portfolio (slot 1)
  have hOldV : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => hS1Ag0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 88 (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hR; exact hR
  have hOldC : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        rw [hAdd1F x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
        exact hS1Ag0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 96 (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hR; exact hR
  have hOldI : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; omega
        rw [hPostOut01 x
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))]
        exact hS1Ag0 x hIn0)]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 104 (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hR; exact hR
  have hOldCap : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) = acctPflCapital fPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
      (fun x hx => by
        have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 976 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)] at hx; omega
        rw [hAdd2F x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hfSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
            hAdd1F x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hfSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))]
        exact hS1Ag1 x hIn1)]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 88 (by rw [hOr1, hfSz]; decide)
    rw [hOr1] at hR; exact hR
  have hPostV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre + amt := by
    rw [readU64_eq_of_mem_agree (s2 := s2) (by rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; omega
        rw [hLogMem, hAdd3F x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin)),
            hAdd2F x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)])]
    rw [hAdd1R, hOldV]
  have hPostC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre + amt := by
    rw [readU64_eq_of_mem_agree (s2 := s3) (by rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; omega
        rw [hLogMem, hAdd3F x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))])]
    rw [hAdd2R, hOldC]
  have hPostCap : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) = acctPflCapital fPre + amt := by
    rw [readU64_eq_of_mem_agree (s2 := s4) (by rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega) (fun x _ => by rw [hLogMem])]
    rw [hAdd3R, hOldCap]
  obtain ⟨dPost, hdPost, hdPostLive, hdBF, hQM, hVP, hDPV, hDPC, hDPI, hDPR, hDPF, hdNM, hdNP, hdNI, hdNC⟩ :=
    dex_mut_4b_post df c metas signers ix sPost hB h0 hnd0 hW0 hdPre ⟨hdOwn, hdSz, hdMag⟩
      (fun x _ hIn0 hOut88 => by
        rw [hPostOut01 x
          (fun hin => hOut88 (by unfold inSpan at hin; unfold inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; rw [ptr_add 88 88 (by have := hI0.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
          (fun hin => hOut88 (by unfold inSpan at hin; unfold inSpanNat; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hin; rw [ptr_add 88 88 (by have := hI0.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
          (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))]
        exact hS1Ag0 x (by rw [hdSz] at hIn0; exact hIn0)) hPostV hPostC hOldI
  obtain ⟨fPost, hfPost, hfPostLive, hfDex, hfOwn2, hfMC, hfLock, hfLegs, hfCap, hfND, hfNM, hfNI, hfNC⟩ :=
    pfl_cap_mut_post df c metas signers ix sPost hB h1 hnd1 hW1 hfPre ⟨hfOwn, hfSz, hfMag⟩
      (fun x _ hIn1 hOutCap => by
        rw [hPostOut01 x
          (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          hOutCap]
        exact hS1Ag1 x (by rw [hfSz] at hIn1; exact hIn1)) hPostCap
  have hSPL3 := spl_slot_nonperc df c metas signers ix sPost hB h3 hnd3 hOwn3 hDL3
    (fun x hx => by
      have hIn3 := slot_owner_in_full (progId := df.percProgId) hB h3 hnd3 x hx
      rw [hPostOut01 x
        (fun hin => hDisjSlot h3 h0 (by omega) hnd3 hnd0 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h3 h0 (by omega) hnd3 hnd0 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h3 h1 (by omega) hnd3 hnd1 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))]
      exact hFrCpi x (by unfold inSpanNat at hx; have := hI3.1; rw [ptr_add 40 40 (by have := hI3.2.1; omega)] at hx; omega)
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI3.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI3.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h3 h5 (by omega) hnd3 hnd5 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI3.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI3.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h3 h5 (by omega) hnd3 hnd5 x hIn3 (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin)))
    (fun x hx => by
      have hIn3 := slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x hx
      rw [hPostOut01 x
        (fun hin => hDisjSlot h3 h0 (by omega) hnd3 hnd0 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h3 h0 (by omega) hnd3 hnd0 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h3 h1 (by omega) hnd3 hnd1 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))]
      exact hFrCpi x (by unfold inSpanNat at hx; have := hI3.1; rw [ptr_add 80 80 (by have := hI3.2.1; omega)] at hx; omega)
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI3.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI3.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h3 h5 (by omega) hnd3 hnd5 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI3.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI3.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
        (fun hin => hDisjSlot h3 h5 (by omega) hnd3 hnd5 x hIn3 (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin)))
  have hSPL5Own : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + 40) 32 x → sPost.mem x = s0.mem x := fun x hx => by
    have hIn5 := slot_owner_in_full (progId := df.percProgId) hB h5 hnd5 x hx
    rw [hPostOut01 x
      (fun hin => hDisjSlot h5 h0 (by omega) hnd5 hnd0 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hDisjSlot h5 h0 (by omega) hnd5 hnd0 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hDisjSlot h5 h1 (by omega) hnd5 hnd1 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))]
    exact hFrCpi x (by unfold inSpanNat at hx; have := hI5.1; rw [ptr_add 40 40 (by have := hI5.2.1; omega)] at hx; omega)
      (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI5.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI5.2.1; omega)] at hin; omega)
      (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI5.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI5.2.1; omega)] at hin; omega)
  have hSPL5DL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + 80) 8 x → sPost.mem x = s0.mem x := fun x hx => by
    have hIn5 := slot_dataLen_in_full (progId := df.percProgId) hB h5 hnd5 x hx
    rw [hPostOut01 x
      (fun hin => hDisjSlot h5 h0 (by omega) hnd5 hnd0 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hDisjSlot h5 h0 (by omega) hnd5 hnd0 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hDisjSlot h5 h1 (by omega) hnd5 hnd1 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))]
    exact hFrCpi x (by unfold inSpanNat at hx; have := hI5.1; rw [ptr_add 80 80 (by have := hI5.2.1; omega)] at hx; omega)
      (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI5.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI5.2.1; omega)] at hin; omega)
      (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI5.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI5.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hSPL5 := spl_slot_nonperc df c metas signers ix sPost hB h5 hnd5 hOwn5 hDL5 hSPL5Own hSPL5DL
  -- Helper: key relationships checked by handler
  have hdVltKey : acctDexVaultPda dPre = (metas[5]'h5).key := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0 40 (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hR; exact hR.symm.trans (hVM'.2.2.2.2.2.1.symm.trans hI5.2.2.2.1)
  have hfDexKey : acctPflDex fPre = (metas[0]'h0).key := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 24 (by rw [hOr1, hfSz]; decide)
    rw [hOr1] at hR; exact hR.symm.trans (((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hDexEq).1.symm.trans hI0.2.2.2.1)
  have hNe01 : (metas[0]'h0).key ≠ (metas[1]'h1).key := txAccSpecs_nonDup_key_ne c metas signers h0 h1 (by omega) hnd0 hnd1
  have hVPostNat : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat + amt.toNat := by
    rw [hDPV, u64_add_toNat_noWrap (by rw [← hOldV]; exact hAdd1NW)]
  have hCPostNat : (acctDexTotalCapital dPost).toNat = (acctDexTotalCapital dPre).toNat + amt.toNat := by
    rw [hDPC, u64_add_toNat_noWrap (by rw [← hOldC]; exact hAdd2NW)]
  have hCapPostNat : (acctPflCapital fPost).toNat = (acctPflCapital fPre).toNat + amt.toNat := by
    rw [hfCap, u64_add_toNat_noWrap (by rw [← hOldCap]; exact hAdd3NW)]
  have h4BPost : acctDexFourBuckets dPost = acctDexFourBuckets dPre + amt.toNat := by
    unfold acctDexFourBuckets; rw [hCPostNat, hDPI, hDPR, hDPF]; omega
  -- Assemble `ChainStepSummary` via `mkEmptyEventsSummary`
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (dexConserved_of_inflow df c metas signers ix sPost DirtyKeys hB hMem
      hdPre hdPost hdPostLive hQM hVP hdVltKey hVPostNat h4BPost
      (fun k a1 hd hne0 h1' => by
        rcases hd with rfl | rfl | rfl | rfl
        · exact absurd rfl hne0
        · rw [hfPre] at h1'; cases h1'; exact fun h => absurd (hfMag.symm.trans h.2.2) (by decide)
        · exact (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).1
        · exact (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).1)
      (fun k a1 hd hne3 hne5 h1' => by
        rcases hd with rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hdOwn.symm.trans hS.1)
        · rw [hfPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hfOwn.symm.trans hS.1)
        · exact absurd rfl hne3
        · exact absurd rfl hne5)
      (fun vA hv3 hvSpl3 hvOwn3 hvDel3 => by
        have hOr3 : c.acctOrEmpty (metas[3]'h3).key = vA := by unfold Chain.acctOrEmpty; rw [hv3]
        have hDel3S0 : s0.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 72) = 0 := by
          have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h3 hnd3 72 (by rw [hOr3, hvSpl3.2.1]; decide)
          rw [hOr3] at hR; exact hR.trans hvDel3
        have hOwn3S0 : readPubkey s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 32) = (metas[2]'h2).key :=
          (hFrCpiDel0 hDel3S0).1.trans hI2.2.2.2.1
        have hR32 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h3 hnd3 32 (by rw [hOr3, hvSpl3.2.1]; decide)
        rw [hOr3] at hR32
        have hEq : df.vaultPdaKey = (metas[2]'h2).key := hvOwn3.symm.trans (hR32.symm.trans hOwn3S0)
        exact hVaultNotSig (hEq ▸ hSig2Mem))
      (fun vA hv5 hvSpl5 hvDel5 => by
        have hOr5 : c.acctOrEmpty (metas[5]'h5).key = vA := by unfold Chain.acctOrEmpty; rw [hv5]
        have hR64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h5 hnd5 64 (by rw [hOr5, hvSpl5.2.1]; decide)
        rw [hOr5, show UInt64.ofNat 64 = 64 from rfl] at hR64
        have hAmt5 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) = vA.splAmount + amt := by
          rw [readU64_eq_of_mem_agree (s2 := s1) (by rw [ptr_add 64 64 (by have := hI5.2.1; omega)]; have := hI5.2.1; omega)
            (fun x hx => by
              have hIn5 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (c.acctOrEmpty (metas[5]'h5).key).data.size x :=
                slot_data_span_in_full (progId := df.percProgId) (off := 64) (w := 8) hB h5 hnd5 (by rw [hSz5]; decide) x
                  (by unfold inSpanNat at hx; unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; exact hx)
              exact hPostOut01 x
                (fun hin => hDisjSlot h5 h0 (by omega) hnd5 hnd0 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                (fun hin => hDisjSlot h5 h0 (by omega) hnd5 hnd0 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                (fun hin => hDisjSlot h5 h1 (by omega) hnd5 hnd1 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin)))]
          rw [hDstAmt1, hR64]; rfl
        obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ :=
          spl_slot_post_v1 df c metas signers ix sPost hB h5 hnd5 hWrt5 hv5 hvSpl5 hvDel5 hSPL5Own hSPL5DL
            (fun x hx hNot64 => by
              have hIn5 := slot_data_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; omega) x hx
              rw [hPostOut01 x
                (fun hin => hDisjSlot h5 h0 (by omega) hnd5 hnd0 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                (fun hin => hDisjSlot h5 h0 (by omega) hnd5 hnd0 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                (fun hin => hDisjSlot h5 h1 (by omega) hnd5 hnd1 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))]
              exact hFrCpi x (by unfold inSpanNat at hx; have := hI5.1; omega)
                (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
                hNot64
                (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))
                (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI5.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega))
            hAmt5
        exact ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2,
          by rw [hvAmt2, u64_add_toNat_noWrap (by change (byteArrayReadU64 vA.data 64).toNat + amt.toNat < 2 ^ 64; rw [← hR64]; exact hDstNoWrap)]⟩))
    (receiptsBounded_of_dirty_no_ins df c metas signers ix sPost DirtyKeys hB hMem
      (fun rKey a2 hd h2' => by
        rcases hd with rfl | rfl | rfl | rfl
        · rw [hdPost] at h2'; cases h2'; exact hdNI
        · rw [hfPost] at h2'; cases h2'; exact hfNI
        · exact (not_perc_of_splOwner df (hSPL3.2 a2 h2').1).2.2.2.1
        · exact (not_perc_of_splOwner df (hSPL5.2 a2 h2').1).2.2.2.1)
      (fun mKey a1 hd h1' hM => by
        rcases hd with rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact hM.elim (fun h => absurd (hdMag.symm.trans h.2.2) (by decide)) (fun h => absurd (hdMag.symm.trans h.2.2) (by decide))
        · rw [hfPre] at h1'; cases h1'; exact hM.elim (fun h => absurd (hfMag.symm.trans h.2.2) (by decide)) (fun h => absurd (hfMag.symm.trans h.2.2) (by decide))
        · exact hM.elim (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.2.2.2
        · exact hM.elim (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.2.2.2)
      (fun mKey a2 hd h2' => by
        rcases hd with rfl | rfl | rfl | rfl
        · rw [hdPost] at h2'; cases h2'; exact hdNM
        · rw [hfPost] at h2'; cases h2'; exact hfNM
        · exact (not_perc_of_splOwner df (hSPL3.2 a2 h2').1).2.1
        · exact (not_perc_of_splOwner df (hSPL5.2 a2 h2').1).2.1))
    (fun hd a1 a2 h1' h2' hL1 => by
      rcases hd with h | h | h | h
      · rw [h, hdPre] at h1'; cases h1'; rw [h, hdPost] at h2'; cases h2'; exact ⟨hdPostLive, hdBF⟩
      · rw [h, hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 (h ▸ h1')).1).1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 (h ▸ h1')).1).1)
    (fun mKey a1 _ hd h1' _ hL1 _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.1)
    (fun k a1 hd h1' hC1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hC1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hC1.2.2) (by decide)
      · exact absurd hC1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.2.2.2
      · exact absurd hC1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.2.2.2)
    (fun pKey a1 hd h1' hL1 _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact ⟨fPost, hfPost, hfPostLive, hfOwn2, hfDex, hfMC⟩
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.2.1)
    (fun rKey a1 hd h1' hL1 _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.2.2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.2.2.1)
    (fun mKey a1 _ hd _ h1' _ hL1 _ _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.1)
    (fun mKey _ a2 hd _ h2' _ _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2'; cases h2'; exact absurd hL2 hdNM
      · rw [hfPost] at h2'; cases h2'; exact absurd hL2 hfNM
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL3.2 a2 h2').1).2.1
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL5.2 a2 h2').1).2.1)
    (fun mKey _ a2 hd _ h2' _ _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2'; cases h2'; exact absurd hL2 hdNM
      · rw [hfPost] at h2'; cases h2'; exact absurd hL2 hfNM
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL3.2 a2 h2').1).2.1
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL5.2 a2 h2').1).2.1)
    (fun mKey a1 _ hd h1' _ hL1 _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.1)
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1', hL1, hD1, hO1⟩
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'
        exact ⟨.deposit amt.toNat, hAmtPos, fPre, fPost, hfPre, hfPost, hL1, hfPostLive,
          hfDex.trans hD1, hfOwn2.trans hO1, hCapPostNat, hfLock, hfLegs⟩
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.2.1)
    (fun m a1 hd h1' hL1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.1)
    (fun m a2 hd _ h2' => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2'; cases h2'; exact hdNM
      · rw [hfPost] at h2'; cases h2'; exact hfNM
      · exact (not_perc_of_splOwner df (hSPL3.2 a2 h2').1).2.1
      · exact (not_perc_of_splOwner df (hSPL5.2 a2 h2').1).2.1)

/-! #### 4.2 Op 7 (`WithdrawCollateral`) — Compiled `ChainStepSummary` -/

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
  let s0 := serializeTx c metas signers ix df.percProgId
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleWithdrawCollateral at hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ixV, progId⟩, sP, hParse, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hParse
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  have h6 : 6 < metas.length := by omega
  have ⟨_, k⟩ := bind_require_ok k
  rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, hSig2, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt0, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hDexEq, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hOwnEq, k⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, hNe35, k⟩
  have k := bind_loadU64_ok k
  have ⟨hAmtPosB, k⟩ := bind_require_ok k
  let amt := s0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1)
  have hAmtPos : 0 < amt.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB)
  -- Clock + freshCtx setup + `checkAllLegsFreshLoop` (all pure on account memory)
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨curSlot, sClk, hClk, k⟩
  have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
  have hClkStep := getClockSlot_step curSlot s0 sClk ⟨by rw [hSp0]; decide, by rw [hSp0]; exact Nat.le_refl _⟩ hClk
  have hClkMeta := getClockSlot_meta hClk
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨nAccs, sNA, hNA, k⟩
  have hsNA : sNA = sClk := PureM.numAccounts _ _ _ _ hNA; subst sNA
  rcases do_if_val_jp_ok k with ⟨trailStart, sTS, hTS, k⟩
  have hsTS : sTS = sClk := by
    by_cases hgt : (if nAccs > 7 then nAccs - 7 else 0) > 0
    · simp only [hgt, ↓reduceIte] at hTS; exact PureM.nextCursor _ _ _ _ hTS
    · simp only [hgt, ↓reduceIte, pure_ok_iff] at hTS; exact hTS.2
  subst sTS
  have hStHiGe : 800 ≤ STACK_MEM_HI.toNat := by decide
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨fc, sFC0, hAl, k⟩
  rw [stackAlloc_ok_iff, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at hAl
  rcases hAl with ⟨hfcEq, rfl⟩
  have hfcNat : fc.toNat = sClk.stackSp.toNat - 40 := by
    rw [hfcEq]; exact u64_sub_toNat_noWrap (by have := hClkStep.2.2.1; rw [hSp0] at this; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hfcHi : fc.toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hClkStep.2.2.2; rw [hSp0] at this; omega
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, sFC1, hfc1, k⟩; rw [storeU64_ok_iff] at hfc1
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, sFC2, hfc2, k⟩; rw [storeU64_ok_iff] at hfc2
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, sFC3, hfc3, k⟩; rw [storeU64_ok_iff] at hfc3
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, sFC4, hfc4, k⟩; rw [storeU64_ok_iff] at hfc4
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, sFC5, hfc5, k⟩; rw [storeU64_ok_iff] at hfc5
  have hFCMeta : sFC5.stackSp = fc ∧ sFC5.cpiHandler = defaultCpiHandler ∧ sFC5.callerProgramId = s0.callerProgramId :=
    ⟨by rw [hfc5, hfc4, hfc3, hfc2, hfc1]; rfl,
     by rw [hfc5, hfc4, hfc3, hfc2, hfc1]; exact hClkMeta.1,
     by rw [hfc5, hfc4, hfc3, hfc2, hfc1]; exact hClkMeta.2⟩
  have hFCAcc : AccMemUnchanged s0 sFC5 := fun x hx => by
    have hxO : x.toNat < fc.toNat ∨ fc.toNat + 40 ≤ x.toNat := Or.inr (by omega)
    rw [w64_mem_out_off x hfc5 (by omega) (by decide) hxO, w64_mem_out_off x hfc4 (by omega) (by decide) hxO,
        w64_mem_out_off x hfc3 (by omega) (by decide) hxO, w64_mem_out_off x hfc2 (by omega) (by decide) hxO,
        w64_mem_out_off x hfc1 (by omega) (by decide) hxO]
    exact hClkStep.2.1 x hx
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, sFresh, hFresh, k⟩
  have hFreshRoom : StackRoom sFC5 ((MAX_LEGS - 0).toNat * 24) := by
    refine ⟨?_, ?_⟩
    · rw [hFCMeta.1]; have := hClkStep.2.2.1; rw [hSp0] at this; have : (MAX_LEGS - 0).toNat * 24 = 192 := (by decide); omega
    · rw [hFCMeta.1]; omega
  have ⟨hFreshAcc, hFreshSt⟩ := kernel_checkAllLegsFreshLoop_spec _ fc curSlot 0 true sFC5 sFresh hFreshRoom hFresh
  have hFreshMeta := checkAllLegsFreshLoop_true_meta _ fc curSlot 0 sFC5 sFresh hFresh
  have hAccPre : AccMemUnchanged s0 sFresh := hFCAcc.trans hFreshAcc
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAbvFresh : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sFresh.mem x = s0.mem x := fun x hx =>
    hAccPre x (by omega)
  -- Capital subtraction, DEX debits, and signed SPL transfer
  have k := bind_loadU64_ok k
  rw [bind_ok_iff] at k; rcases k with ⟨remFree, sSub, hSub, k⟩
  rw [checkedSub64_ok_iff] at hSub; rcases hSub with ⟨hAmtLeCap, hRemEq, _, hsSub⟩; subst sSub
  have k := bind_loadU64_ok k
  rw [bind_ok_iff] at k; rcases k with ⟨totCap, sTC, hTC, k⟩
  rw [checkedAdd64_ok_iff] at hTC; rcases hTC with ⟨_, _, _, hsTC⟩; subst sTC
  have k := bind_loadU64_ok k
  have ⟨_, k⟩ := bind_require_ok k
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s1, hSt1, k⟩; rw [storeU64_ok_iff] at hSt1
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s2, hSub2, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s3, hSub3, k⟩
  have k := bind_loadU8_ok k
  have k := bind_loadU8_ok k
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s4, hCpi, k⟩
  have k := bind_loadU64_ok k
  have ⟨hLogMem, _⟩ := log64_spec _ _ _ _ _ s4 sPost k
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_live4 hB h0 hnd0 (by decide) hChk0
  obtain ⟨fPre, hfPre, hfOwn, hfSz, hfMag⟩ := slot_checked_live4 hB h1 hnd1 (by decide) hChk1
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hW0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrt0).1
  have hW1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff _ _ _).mp hWrt1).1
  have hSig2Mem : (metas[2]'h2).key ∈ signers := hI2.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff _ _ _).mp hSig2).1
  have hVM' := (prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hVM
  have hSpan0 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hSpan1 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz])
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hPD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hI3.2.1; omega)
  have hPD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by have := hI5.2.1; omega)
  have hDisjSlot : ∀ {a b : Nat} (ha : a < metas.length) (hb : b < metas.length), a ≠ b →
      ((txAccSpecs c metas signers)[a]'(by rw [txAccSpecs_length]; exact ha)).isDup = false →
      ((txAccSpecs c metas signers)[b]'(by rw [txAccSpecs_length]; exact hb)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) (c.acctOrEmpty (metas[a]'ha).key).data.size x →
           inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b) (c.acctOrEmpty (metas[b]'hb).key).data.size x → False :=
    fun ha hb hab hnda hndb x hxa hxb => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB ha hb hab hnda hndb hxb hxa
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have ⟨hSub2Le, hs2Eq, hSub2R, _, hSub2F⟩ := DoStep.memLoadSubStoreU64_ok (hSpan0.off_noWrap (by decide) (by decide)).2.1 hSub2
  have ⟨hSub3Le, hs3Eq, hSub3R, _, hSub3F⟩ := DoStep.memLoadSubStoreU64_ok (hSpan0.off_noWrap (by decide) (by decide)).2.1 hSub3
  have hS3Out01 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
      s3.mem x = s0.mem x := fun x hx h1' h2' h3' => by
    rw [hSub3F x h3', hSub2F x h2', hSt1, mem_writeU64_outside_span _ _ x _ (by rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega) h1']
    exact hAbvFresh x hx
  have hS3Meta : s3.stackSp = sFresh.stackSp ∧ s3.cpiHandler = defaultCpiHandler ∧ s3.callerProgramId = pubkeyToBytes df.percProgId :=
    ⟨by rw [hs3Eq, hs2Eq, hSt1]; rfl,
     by rw [hs3Eq, hs2Eq, hSt1]; exact hFreshMeta.1.trans hFCMeta.2.1,
     by rw [hs3Eq, hs2Eq, hSt1]; exact hFreshMeta.2.trans hFCMeta.2.2⟩
  -- `s3` agrees with `s0` on slots 3, 5, 6 and key of slot 0
  have hS3SlotNe01 : ∀ {j : Nat} (hj : j < metas.length), j ≠ 0 → j ≠ 1 →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        s3.mem x = s0.mem x := fun hj hj0 hj1 hndj x hxj =>
    hS3Out01 x (by unfold inSlotFull inSpanNat at hxj; have := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj).1; omega)
      (fun hin => hDisjSlot hj h1 hj1 hndj hnd1 x hxj (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))
      (fun hin => hDisjSlot hj h0 hj0 hndj hnd0 x hxj (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hDisjSlot hj h0 hj0 hndj hnd0 x hxj (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
  have hTok3 : accKey s3 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
      (fun x hx => hS3SlotNe01 h6 (by omega) (by omega) hnd6 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI6.2.1; omega)] at hx; omega))]
    exact hVM'.2.2.2.1
  have hNe53 : accKey s3 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ≠ accKey s3 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)]; have := hI5.2.1; omega)
          (fun x hx => hS3SlotNe01 h5 (by omega) (by omega) hnd5 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)] at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)]; have := hI3.2.1; omega)
          (fun x hx => hS3SlotNe01 h3 (by omega) (by omega) hnd3 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)] at hx; omega))]
    exact Ne.symm ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe35).1
  have hD53 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h5 h3 (by omega) hnd5 hnd3
  let bump := s3.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBump)
  rcases cpi_tokenTransferCheckedSigned_ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      amt _ TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump s3 s4
      (by rw [hS3Meta.1]; have := hFreshSt.1; have := hClkStep.2.2.1; rw [hFCMeta.1, hfcNat, hSp0] at *; have : (MAX_LEGS - 0).toNat * 24 = 192 := (by decide); omega)
      (by rw [hS3Meta.1]; have := hFreshSt.2; rw [hFCMeta.1] at this; omega)
      hS3Meta.2.1 hTok3 hNe53
      ⟨hI5.1, by have := hI5.2.1; omega⟩ ⟨hI3.1, by have := hI3.2.1; omega⟩
      ⟨hI6.1, by have := hI6.2.1; omega⟩ ⟨hI5.1, by have := hI5.2.1; omega⟩
      ⟨by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.1; omega, by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.2.1; omega⟩
      (hD53.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hCpi with
    ⟨_, _, _, _, hOwn5_3, hOwn3_3, hDL5_3, hDL3_3, hWrt5_3, hWrt3_3, hAuth3, _, hSrcLe3, hDstNW3, hSrcAmt4, hDstAmt4, hFrCpi, hFrCpiDel0⟩
  -- Bridge `s3` SPL facts back to `s0`
  have hOwn5 : accOwner s0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = splTokenProgId := by
    rw [← hOwn5_3]; unfold accOwner
    exact readPubkey_eq_of_mem_agree (by rw [ownerPtr_toNat_of_lt (by have := hI5.2.1; omega)]; have := hI5.2.1; omega)
      (fun x hx => (hS3SlotNe01 h5 (by omega) (by omega) hnd5 x (slot_owner_in_full (progId := df.percProgId) hB h5 hnd5 x hx)).symm)
  have hOwn3 : accOwner s0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) = splTokenProgId := by
    rw [← hOwn3_3]; unfold accOwner
    exact readPubkey_eq_of_mem_agree (by rw [ownerPtr_toNat_of_lt (by have := hI3.2.1; omega)]; have := hI3.2.1; omega)
      (fun x hx => (hS3SlotNe01 h3 (by omega) (by omega) hnd3 x (slot_owner_in_full (progId := df.percProgId) hB h3 hnd3 x hx)).symm)
  have hDL5 : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 165 := by
    rw [← hDL5_3]
    exact readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by have := hI5.2.1; omega)]; have := hI5.2.1; omega)
      (fun x hx => (hS3SlotNe01 h5 (by omega) (by omega) hnd5 x (slot_dataLen_in_full (progId := df.percProgId) hB h5 hnd5 x hx)).symm)
  have hDL3 : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accDataLenOffset) = 165 := by
    rw [← hDL3_3]
    exact readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by have := hI3.2.1; omega)]; have := hI3.2.1; omega)
      (fun x hx => (hS3SlotNe01 h3 (by omega) (by omega) hnd3 x (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x hx)).symm)
  have hWrt5 : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hS3SlotNe01 h5 (by omega) (by omega) hnd5 _ (by unfold inSlotFull inSpanNat; rw [ptr_add ABI.accIsWritableOffset 2 (by have := hI5.2.1; omega)]; omega)]; exact hWrt5_3
  have hWrt3 : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hS3SlotNe01 h3 (by omega) (by omega) hnd3 _ (by unfold inSlotFull inSpanNat; rw [ptr_add ABI.accIsWritableOffset 2 (by have := hI3.2.1; omega)]; omega)]; exact hWrt3_3
  have hSz5 := spl_slot_size_eq hB h5 hnd5 hDL5
  have hSz3 := spl_slot_size_eq hB h3 hnd3 hDL3
  have hPdaAuth : (metas[5]'h5).key ∈ signers ∨
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (metas[0]'h0).key bump) (pubkeyToBytes df.percProgId) = pubkeyToBytes (metas[5]'h5).key := by
    rcases hAuth3 with hS5 | hPda
    · left; apply hI5.2.2.2.2.2.2.2.1.mp
      rwa [← hS3SlotNe01 h5 (by omega) (by omega) hnd5 _ (by unfold inSlotFull inSpanNat; rw [ptr_add ABI.accIsSignerOffset 1 (by have := hI5.2.1; omega)]; omega)]
    · right
      have hK0Eq : readPubkey s3 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) = (metas[0]'h0).key :=
        (readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
          (fun x hx => hS3Out01 x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; have := hI0.1; omega)
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; omega) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hin; omega)
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; omega))).trans hI0.2.2.2.1
      have hK5Eq : accKey s3 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) = (metas[5]'h5).key := by
        unfold accKey
        exact (readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)]; have := hI5.2.1; omega)
          (fun x hx => hS3SlotNe01 h5 (by omega) (by omega) hnd5 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)] at hx; omega))).trans hI5.2.2.2.1
      rw [hK0Eq, hK5Eq, hS3Meta.2.2] at hPda; exact hPda
  let DirtyKeys : Pubkey → Prop := fun k =>
    k = (metas[0]'h0).key ∨ k = (metas[1]'h1).key ∨ k = (metas[3]'h3).key ∨ k = (metas[5]'h5).key
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = s0.mem x := fun x hx hNotD => by
    rw [hLogMem, hFrCpi x hx
      (fun hin => hNotD 5 h5 hnd5 (Or.inr (Or.inr (Or.inr rfl))) (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
      (fun hin => hNotD 3 h3 hnd3 (Or.inr (Or.inr (Or.inl rfl))) (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
      (fun hin => hNotD 5 h5 hnd5 (Or.inr (Or.inr (Or.inr rfl))) (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin))
      (fun hin => hNotD 3 h3 hnd3 (Or.inr (Or.inr (Or.inl rfl))) (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))]
    exact hS3Out01 x hx
      (fun hin => hNotD 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))
      (fun hin => hNotD 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hNotD 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
  have hPostAg0 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x → sPost.mem x = s3.mem x := fun x hx => by
    rw [hLogMem]
    exact hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI0.1; omega)
      (fun hin => hDisjSlot h0 h5 (by omega) hnd0 hnd5 x (by rw [hOr0, hdSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
      (fun hin => hDisjSlot h0 h3 (by omega) hnd0 hnd3 x (by rw [hOr0, hdSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
      (fun hin => hDisjSlot h0 h5 (by omega) hnd0 hnd5 x (by rw [hOr0, hdSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin))
      (fun hin => hDisjSlot h0 h3 (by omega) hnd0 hnd3 x (by rw [hOr0, hdSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))
  have hPostAg1 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 976 x → sPost.mem x = s3.mem x := fun x hx => by
    rw [hLogMem]
    exact hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI1.1; omega)
      (fun hin => hDisjSlot h1 h5 (by omega) hnd1 hnd5 x (by rw [hOr1, hfSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
      (fun hin => hDisjSlot h1 h3 (by omega) hnd1 hnd3 x (by rw [hOr1, hfSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
      (fun hin => hDisjSlot h1 h5 (by omega) hnd1 hnd5 x (by rw [hOr1, hfSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin))
      (fun hin => hDisjSlot h1 h3 (by omega) hnd1 hnd3 x (by rw [hOr1, hfSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))
  -- Exact pre/post reads on Dex (slot 0) and Portfolio (slot 1)
  have hOldCap : sFresh.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) = acctPflCapital fPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
      (fun x hx => hAbvFresh x (by unfold inSpanNat at hx; rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)] at hx; have := hI1.1; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 88 (by rw [hOr1, hfSz]; decide)
    rw [hOr1] at hR; exact hR
  have hOldC : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; omega
        rw [hSt1, mem_writeU64_outside_span _ _ x _ (by rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
          (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))]
        exact hAbvFresh x (by unfold inSpanNat at hx; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; have := hI0.1; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 96 (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hR; exact hR
  have hOldV : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; omega
        rw [hSub2F x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
            hSt1, mem_writeU64_outside_span _ _ x _ (by rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
              (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))]
        exact hAbvFresh x (by unfold inSpanNat at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; have := hI0.1; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 88 (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hR; exact hR
  have hOldI : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; omega
        rw [hPostAg0 x hIn0]
        exact hS3Out01 x (by unfold inSpanNat at hx; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; have := hI0.1; omega)
          (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 104 (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hR; exact hR
  have hPostV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre - amt := by
    rw [readU64_eq_of_mem_agree (s2 := s3) (by rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => hPostAg0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; omega))]
    rw [hSub3R, hOldV]
  have hPostC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre - amt := by
    rw [readU64_eq_of_mem_agree (s2 := s2) (by rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        rw [hPostAg0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; omega)]
        exact hSub3F x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    rw [hSub2R, hOldC]
  have hPostCap : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) = acctPflCapital fPre - amt := by
    rw [readU64_eq_of_mem_agree (s2 := s1) (by rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
      (fun x hx => by
        have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 976 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)] at hx; omega
        rw [hPostAg1 x hIn1,
            hSub3F x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hfSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
            hSub2F x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hfSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))])]
    rw [hSt1, SvmState.readU64_writeU64_same, hRemEq, hOldCap]
  obtain ⟨dPost, hdPost, hdPostLive, hdBF, hQM, hVP, hDPV, hDPC, hDPI, hDPR, hDPF, hdNM, hdNP, hdNI, hdNC⟩ :=
    dex_mut_4b_post df c metas signers ix sPost hB h0 hnd0 hW0 hdPre ⟨hdOwn, hdSz, hdMag⟩
      (fun x hx hIn0 hOut88 => by
        rw [hPostAg0 x (by rw [hdSz] at hIn0; exact hIn0)]
        exact hS3Out01 x hx
          (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))
          (fun hin => hOut88 (by unfold inSpan at hin; unfold inSpanNat; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hin; rw [ptr_add 88 88 (by have := hI0.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
          (fun hin => hOut88 (by unfold inSpan at hin; unfold inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; rw [ptr_add 88 88 (by have := hI0.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)))
      hPostV hPostC hOldI
  obtain ⟨fPost, hfPost, hfPostLive, hfDex, hfOwn2, hfMC, hfLock, hfLegs, hfCap, hfND, hfNM, hfNI, hfNC⟩ :=
    pfl_cap_mut_post df c metas signers ix sPost hB h1 hnd1 hW1 hfPre ⟨hfOwn, hfSz, hfMag⟩
      (fun x hx hIn1 hOutCap => by
        rw [hPostAg1 x (by rw [hfSz] at hIn1; exact hIn1)]
        exact hS3Out01 x hx hOutCap
          (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)))
      hPostCap
  have hSPL5Own : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + 40) 32 x → sPost.mem x = s0.mem x := fun x hx => by
    have hIn5 := slot_owner_in_full (progId := df.percProgId) hB h5 hnd5 x hx
    rw [hLogMem, hFrCpi x (by unfold inSpanNat at hx; have := hI5.1; rw [ptr_add 40 40 (by have := hI5.2.1; omega)] at hx; omega)
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI5.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI5.2.1; omega)] at hin; omega)
      (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI5.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI5.2.1; omega)] at hin; omega)
      (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))]
    exact hS3SlotNe01 h5 (by omega) (by omega) hnd5 x hIn5
  have hSPL5DL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + 80) 8 x → sPost.mem x = s0.mem x := fun x hx => by
    have hIn5 := slot_dataLen_in_full (progId := df.percProgId) hB h5 hnd5 x hx
    rw [hLogMem, hFrCpi x (by unfold inSpanNat at hx; have := hI5.1; rw [ptr_add 80 80 (by have := hI5.2.1; omega)] at hx; omega)
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI5.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI5.2.1; omega)] at hin; omega)
      (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI5.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI5.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))]
    exact hS3SlotNe01 h5 (by omega) (by omega) hnd5 x hIn5
  have hSPL3Own : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + 40) 32 x → sPost.mem x = s0.mem x := fun x hx => by
    have hIn3 := slot_owner_in_full (progId := df.percProgId) hB h3 hnd3 x hx
    rw [hLogMem, hFrCpi x (by unfold inSpanNat at hx; have := hI3.1; rw [ptr_add 40 40 (by have := hI3.2.1; omega)] at hx; omega)
      (fun hin => hDisjSlot h3 h5 (by omega) hnd3 hnd5 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI3.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI3.2.1; omega)] at hin; omega)
      (fun hin => hDisjSlot h3 h5 (by omega) hnd3 hnd5 x hIn3 (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI3.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI3.2.1; omega)] at hin; omega)]
    exact hS3SlotNe01 h3 (by omega) (by omega) hnd3 x hIn3
  have hSPL3DL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + 80) 8 x → sPost.mem x = s0.mem x := fun x hx => by
    have hIn3 := slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x hx
    rw [hLogMem, hFrCpi x (by unfold inSpanNat at hx; have := hI3.1; rw [ptr_add 80 80 (by have := hI3.2.1; omega)] at hx; omega)
      (fun hin => hDisjSlot h3 h5 (by omega) hnd3 hnd5 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI3.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI3.2.1; omega)] at hin; omega)
      (fun hin => hDisjSlot h3 h5 (by omega) hnd3 hnd5 x hIn3 (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI3.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI3.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
    exact hS3SlotNe01 h3 (by omega) (by omega) hnd3 x hIn3
  have hSPL5 := spl_slot_nonperc df c metas signers ix sPost hB h5 hnd5 hOwn5 hDL5 hSPL5Own hSPL5DL
  have hSPL3 := spl_slot_nonperc df c metas signers ix sPost hB h3 hnd3 hOwn3 hDL3 hSPL3Own hSPL3DL
  have hdVltKey : acctDexVaultPda dPre = (metas[5]'h5).key := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0 40 (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hR; exact hR.symm.trans (hVM'.2.2.2.2.2.1.symm.trans hI5.2.2.2.1)
  have hfOwnKey : acctPflOwner fPre = (metas[2]'h2).key := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 56 (by rw [hOr1, hfSz]; decide)
    rw [hOr1] at hR; exact hR.symm.trans (((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwnEq).1.symm.trans hI2.2.2.2.1)
  have hVPostNat : (acctDexVaultBalance dPost).toNat + amt.toNat = (acctDexVaultBalance dPre).toNat := by
    have hLe : amt.toNat ≤ (acctDexVaultBalance dPre).toNat := by rw [← hOldV]; exact hSub3Le
    rw [hDPV, u64_sub_toNat_noWrap hLe]; omega
  have hCPostNat : (acctDexTotalCapital dPost).toNat + amt.toNat = (acctDexTotalCapital dPre).toNat := by
    have hLe : amt.toNat ≤ (acctDexTotalCapital dPre).toNat := by rw [← hOldC]; exact hSub2Le
    rw [hDPC, u64_sub_toNat_noWrap hLe]; omega
  have hCapPostNat : (acctPflCapital fPost).toNat + amt.toNat = (acctPflCapital fPre).toNat := by
    have hLe : amt.toNat ≤ (acctPflCapital fPre).toNat := by rw [← hOldCap]; exact hAmtLeCap
    rw [hfCap, u64_sub_toNat_noWrap hLe]; omega
  have h4BPost : acctDexFourBuckets dPost + amt.toNat = acctDexFourBuckets dPre := by
    unfold acctDexFourBuckets; rw [hDPI, hDPR, hDPF]; omega
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (dexConserved_of_outflow df tcb c metas signers ix sPost DirtyKeys hVaultNotSig hB hMem
      hdPre hdPost hdPostLive hQM hVP hdVltKey hVPostNat h4BPost hPdaAuth
      (fun k a1 hd hne0 h1' => by
        rcases hd with rfl | rfl | rfl | rfl
        · exact absurd rfl hne0
        · rw [hfPre] at h1'; cases h1'; exact fun h => absurd (hfMag.symm.trans h.2.2) (by decide)
        · exact (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).1
        · exact (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).1)
      (fun k a1 hd hne5 hne3 h1' => by
        rcases hd with rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hdOwn.symm.trans hS.1)
        · rw [hfPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hfOwn.symm.trans hS.1)
        · exact absurd rfl hne3
        · exact absurd rfl hne5)
      (fun vA hv5 hvSpl5 hvDel5 => by
        have hOr5 : c.acctOrEmpty (metas[5]'h5).key = vA := by unfold Chain.acctOrEmpty; rw [hv5]
        have hDel5S3 : s3.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 72) = 0 := by
          rw [readU32_eq_of_mem_agree (s2 := s0) (by rw [ptr_add 72 72 (by have := hI5.2.1; omega)]; have := hI5.2.1; omega)
            (fun x hx => hS3SlotNe01 h5 (by omega) (by omega) hnd5 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 72 72 (by have := hI5.2.1; omega)] at hx; rw [hOr5, hvSpl5.2.1]; omega))]
          have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h5 hnd5 72 (by rw [hOr5, hvSpl5.2.1]; decide)
          rw [hOr5] at hR; exact hR.trans hvDel5
        have hR64_3 : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) = vA.splAmount := by
          rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add 64 64 (by have := hI5.2.1; omega)]; have := hI5.2.1; omega)
            (fun x hx => hS3SlotNe01 h5 (by omega) (by omega) hnd5 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 64 64 (by have := hI5.2.1; omega)] at hx; rw [hOr5, hvSpl5.2.1]; omega))]
          have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h5 hnd5 64 (by rw [hOr5, hvSpl5.2.1]; decide)
          rw [hOr5] at hR; exact hR
        have hAmt5 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) + 64) = vA.splAmount - amt := by
          rw [readU64_eq_of_mem_agree (s2 := s4) (by rw [ptr_add 64 64 (by have := hI5.2.1; omega)]; have := hI5.2.1; omega) (fun x _ => by rw [hLogMem])]
          rw [hSrcAmt4, hR64_3]
        obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ :=
          spl_slot_post_v1 df c metas signers ix sPost hB h5 hnd5 hWrt5 hv5 hvSpl5 hvDel5 hSPL5Own hSPL5DL
            (fun x hx hNot64 => by
              have hIn5 := slot_data_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; omega) x hx
              rw [hLogMem, (hFrCpiDel0 hDel5S3).2 x (by unfold inSpanNat at hx; have := hI5.1; omega) hNot64
                (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_data_span_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
                (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI5.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
                (fun hin => hDisjSlot h5 h3 (by omega) hnd5 hnd3 x hIn5 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin))]
              exact hS3SlotNe01 h5 (by omega) (by omega) hnd5 x hIn5) hAmt5
        have hLe := hSrcLe3; rw [hR64_3] at hLe
        exact ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, by rw [hvAmt2, u64_sub_toNat_noWrap hLe]; omega⟩)
      (fun vA hv3 hvSpl3 hvDel3 => by
        have hOr3 : c.acctOrEmpty (metas[3]'h3).key = vA := by unfold Chain.acctOrEmpty; rw [hv3]
        have hR64_3 : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) = vA.splAmount := by
          rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add 64 64 (by have := hI3.2.1; omega)]; have := hI3.2.1; omega)
            (fun x hx => hS3SlotNe01 h3 (by omega) (by omega) hnd3 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 64 64 (by have := hI3.2.1; omega)] at hx; rw [hOr3, hvSpl3.2.1]; omega))]
          have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h3 hnd3 64 (by rw [hOr3, hvSpl3.2.1]; decide)
          rw [hOr3] at hR; exact hR
        have hAmt3 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) + 64) = vA.splAmount + amt := by
          rw [readU64_eq_of_mem_agree (s2 := s4) (by rw [ptr_add 64 64 (by have := hI3.2.1; omega)]; have := hI3.2.1; omega) (fun x _ => by rw [hLogMem])]
          rw [hDstAmt4, hR64_3]
        obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ :=
          spl_slot_post_v1 df c metas signers ix sPost hB h3 hnd3 hWrt3 hv3 hvSpl3 hvDel3 hSPL3Own hSPL3DL
            (fun x hx hNot64 => by
              have hIn3 := slot_data_in_full (progId := df.percProgId) hB h3 hnd3 (by rw [hSz3]; omega) x hx
              rw [hLogMem, hFrCpi x (by unfold inSpanNat at hx; have := hI3.1; omega)
                (fun hin => hDisjSlot h3 h5 (by omega) hnd3 hnd5 x hIn3 (slot_data_span_in_full (progId := df.percProgId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
                hNot64
                (fun hin => hDisjSlot h3 h5 (by omega) hnd3 hnd5 x hIn3 (slot_lamports_in_full (progId := df.percProgId) hB h5 hnd5 x hin))
                (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI3.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
              exact hS3SlotNe01 h3 (by omega) (by omega) hnd3 x hIn3) hAmt3
        exact ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, by rw [hvAmt2, u64_add_toNat_noWrap (by rw [← hR64_3]; exact hDstNW3)]⟩))
    (receiptsBounded_of_dirty_no_ins df c metas signers ix sPost DirtyKeys hB hMem
      (fun rKey a2 hd h2' => by
        rcases hd with rfl | rfl | rfl | rfl
        · rw [hdPost] at h2'; cases h2'; exact hdNI
        · rw [hfPost] at h2'; cases h2'; exact hfNI
        · exact (not_perc_of_splOwner df (hSPL3.2 a2 h2').1).2.2.2.1
        · exact (not_perc_of_splOwner df (hSPL5.2 a2 h2').1).2.2.2.1)
      (fun mKey a1 hd h1' hM => by
        rcases hd with rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact hM.elim (fun h => absurd (hdMag.symm.trans h.2.2) (by decide)) (fun h => absurd (hdMag.symm.trans h.2.2) (by decide))
        · rw [hfPre] at h1'; cases h1'; exact hM.elim (fun h => absurd (hfMag.symm.trans h.2.2) (by decide)) (fun h => absurd (hfMag.symm.trans h.2.2) (by decide))
        · exact hM.elim (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.2.2.2
        · exact hM.elim (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.2.2.2)
      (fun mKey a2 hd h2' => by
        rcases hd with rfl | rfl | rfl | rfl
        · rw [hdPost] at h2'; cases h2'; exact hdNM
        · rw [hfPost] at h2'; cases h2'; exact hfNM
        · exact (not_perc_of_splOwner df (hSPL3.2 a2 h2').1).2.1
        · exact (not_perc_of_splOwner df (hSPL5.2 a2 h2').1).2.1))
    (fun hd a1 a2 h1' h2' hL1 => by
      rcases hd with h | h | h | h
      · rw [h, hdPre] at h1'; cases h1'; rw [h, hdPost] at h2'; cases h2'; exact ⟨hdPostLive, hdBF⟩
      · rw [h, hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 (h ▸ h1')).1).1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 (h ▸ h1')).1).1)
    (fun mKey a1 _ hd h1' _ hL1 _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.1)
    (fun k a1 hd h1' hC1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hC1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hC1.2.2) (by decide)
      · exact absurd hC1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.2.2.2
      · exact absurd hC1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.2.2.2)
    (fun pKey a1 hd h1' hL1 hNotSig => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfOwnKey ▸ hSig2Mem) hNotSig
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.2.1)
    (fun rKey a1 hd h1' hL1 _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.2.2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.2.2.1)
    (fun mKey a1 _ hd _ h1' _ hL1 _ _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.1)
    (fun mKey _ a2 hd _ h2' _ _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2'; cases h2'; exact absurd hL2 hdNM
      · rw [hfPost] at h2'; cases h2'; exact absurd hL2 hfNM
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL3.2 a2 h2').1).2.1
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL5.2 a2 h2').1).2.1)
    (fun mKey _ a2 hd _ h2' _ _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2'; cases h2'; exact absurd hL2 hdNM
      · rw [hfPost] at h2'; cases h2'; exact absurd hL2 hfNM
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL3.2 a2 h2').1).2.1
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL5.2 a2 h2').1).2.1)
    (fun mKey a1 _ hd h1' _ hL1 _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.1)
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1', hL1, hD1, hO1⟩
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'
        exact ⟨.withdraw amt.toNat, by rw [← hO1, hfOwnKey]; exact hSig2Mem, hAmtPos,
          fPre, fPost, hfPre, hfPost, hL1, hfPostLive,
          hfDex.trans hD1, hfOwn2.trans hO1, hCapPostNat, hfLock, hfLegs⟩
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.2.1)
    (fun m a1 hd h1' hL1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hfPre] at h1'; cases h1'; exact absurd (hfMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL3.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL5.1 a1 h1').1).2.1)
    (fun m a2 hd _ h2' => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2'; cases h2'; exact hdNM
      · rw [hfPost] at h2'; cases h2'; exact hfNM
      · exact (not_perc_of_splOwner df (hSPL3.2 a2 h2').1).2.1
      · exact (not_perc_of_splOwner df (hSPL5.2 a2 h2').1).2.1)

/-- Post-tx live `InsReceipt` at slot 2 from direct post-state memory reads (handles fresh init,
    existing top-up in Op 8, and share burn in Op 9). -/
private theorem ins_post_from_reads
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    (h2 : 2 < metas.length)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hW2 : metaIsWritable metas (metas[2]'h2).key = true)
    {rPre : ChainAcct} (hrPre : c.accts (metas[2]'h2).key = some rPre)
    (hrOwn : rPre.owner = df.percProgId) (hrSz : rPre.data.size = 88)
    (hHdrOut : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + 40) 48 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {ownKey mktKey : Pubkey} {newSh : UInt64}
    (hMag : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + 0) = MAGIC_INSURANCE)
    (hOwn : readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.owner) = ownKey)
    (hMkt : readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.market) = mktKey)
    (hSh : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) = newSh) :
    ∃ rPost : ChainAcct, (commitTx c metas signers sPost).accts (metas[2]'h2).key = some rPost ∧
      isLiveInsAcct df.percProgId rPost ∧
      acctInsOwner rPost = ownKey ∧ acctInsMarket rPost = mktKey ∧ acctInsShares rPost = newSh ∧
      ¬ isLiveDexAcct df.percProgId rPost ∧ ¬ isLiveMktAcct df.percProgId rPost ∧
      ¬ isLivePflAcct df.percProgId rPost ∧ ¬ isClosedAcct df.percProgId rPost := by
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = rPre := by unfold Chain.acctOrEmpty; rw [hrPre]
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 40 40 (by have := hI2.2.1; omega)
  have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) ABI.accDataLenOffset 80 (by have := hI2.2.1; omega)
  have hHdr := slot_hdr_agree_of_memOut hB h2 hnd2 hHdrOut
  have hCommit := commitTx_writable_at_slot c metas signers sPost hW2 h2 rfl hnd2
  let rPost := readChainAcctFromSlot sPost (metas[2]'h2).key
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (c.acctOrEmpty (metas[2]'h2).key).executable
  have hOwn2 : rPost.owner = df.percProgId :=
    (readPubkey_eq_of_mem_agree (by change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + 40).toNat + 32 ≤ 2 ^ 64; rw [h40]; have := hI2.2.1; omega)
      hHdr.1).trans (hI2.2.2.2.2.1.trans (hOr2 ▸ hrOwn))
  have hDL2 : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) = 88 := by
    rw [readU64_eq_of_mem_agree (by rw [h80]; have := hI2.2.1; omega) hHdr.2, hI2.2.2.2.2.2.2.1, hOr2, hrSz]; rfl
  have hDL2N : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset)).toNat = 88 := by rw [hDL2]; rfl
  have hSz2 : rPost.data.size = 88 := by rw [readChainAcctFromSlot_size, hDL2N]
  have hMag2 : acctMagic rPost = MAGIC_INSURANCE := by
    change byteArrayReadU32 rPost.data 0 = _
    rw [readChainAcctFromSlot_readU32 sPost _ _ _ 0 (by rw [hDL2N]; decide) (by rw [hPD, hDL2N]; have := hI2.2.1; omega),
        show UInt64.ofNat 0 = 0 from rfl]; exact hMag
  refine ⟨rPost, hCommit, ⟨hOwn2, hSz2, hMag2⟩, ?_, ?_, ?_,
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide),
    fun h => absurd (hMag2.symm.trans h.2.2) (by decide)⟩
  · change byteArrayReadPubkey rPost.data 16 = _
    rw [readChainAcctFromSlot_readPubkey sPost _ _ _ 16 (by rw [hDL2N]; decide) (by rw [hPD, hDL2N]; have := hI2.2.1; omega),
        show UInt64.ofNat 16 = InsOff.owner from rfl]; exact hOwn
  · change byteArrayReadPubkey rPost.data 48 = _
    rw [readChainAcctFromSlot_readPubkey sPost _ _ _ 48 (by rw [hDL2N]; decide) (by rw [hPD, hDL2N]; have := hI2.2.1; omega),
        show UInt64.ofNat 48 = InsOff.market from rfl]; exact hMkt
  · change byteArrayReadU64 rPost.data 80 = _
    rw [readChainAcctFromSlot_readU64 sPost _ _ _ 80 (by rw [hDL2N]; decide) (by rw [hPD]; have := hI2.2.1; omega),
        show UInt64.ofNat 80 = InsOff.shares from rfl]; exact hSh

/-! #### 4.3 Op 8 (`DepositInsurance`) — Compiled `ChainStepSummary` -/

private theorem op8_donate_branch
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hMLen : 8 ≤ metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    (hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; omega)).isDup = false)
    {dPre mPre : ChainAcct}
    (hdPre : c.accts (metas[0]'(by omega)).key = some dPre) (hdOwn : dPre.owner = df.percProgId)
    (hdSz : dPre.data.size = DexOff.size.toNat) (hdMag : acctMagic dPre = MAGIC_DEX)
    (hmPre : c.accts (metas[1]'(by omega)).key = some mPre) (hmOwn : mPre.owner = df.percProgId)
    (hmSz : mPre.data.size = MktOff.size.toNat) (hmMag : acctMagic mPre = MAGIC_MARKET)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hSig3Mem : (metas[3]'(by omega)).key ∈ signers)
    (hTok7 : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = splTokenProgId)
    (hNe46 : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) ≠
             accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6))
    (hdVltKey : acctDexVaultPda dPre = (metas[6]'(by omega)).key)
    {amt : UInt64} {dec : UInt8}
    (k : (do
      CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) amt dec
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
  let s0 := serializeTx c metas signers ix df.percProgId
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h6 : 6 < metas.length := by omega
  have h7 : 7 < metas.length := by omega
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSpan0 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hSpan1 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz])
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hPD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (by have := hI4.2.1; omega)
  have hPD6 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (by have := hI6.2.1; omega)
  have hD46 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h4 h6 (by omega) hnd4 hnd6
  have hDisjSlot : ∀ {a b : Nat} (ha : a < metas.length) (hb : b < metas.length), a ≠ b →
      ((txAccSpecs c metas signers)[a]'(by rw [txAccSpecs_length]; exact ha)).isDup = false →
      ((txAccSpecs c metas signers)[b]'(by rw [txAccSpecs_length]; exact hb)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) (c.acctOrEmpty (metas[a]'ha).key).data.size x →
           inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b) (c.acctOrEmpty (metas[b]'hb).key).data.size x → False :=
    fun ha hb hab hnda hndb x hxa hxb => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB ha hb hab hnda hndb hxb hxa
  have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
  have hCpi0 : s0.cpiHandler = defaultCpiHandler := rfl
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s1, hCpi, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s2, hAdd1, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s3, hAdd2, hAdd3⟩
  rcases cpi_tokenTransferChecked_ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
      amt dec s0 s1 (by rw [hSp0]; decide) (by rw [hSp0]; exact Nat.le_refl _) hCpi0 hTok7 hNe46
      ⟨hI4.1, by have := hI4.2.1; omega⟩ ⟨hI6.1, by have := hI6.2.1; omega⟩
      ⟨hI7.1, by have := hI7.2.1; omega⟩ ⟨hI3.1, by have := hI3.2.1; omega⟩
      (hD46.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hCpi with
    ⟨_, _, _, _, hOwn4, hOwn6, hDL4, hDL6, hWrt4, hWrt6, _, _, _, hDstNoWrap, _, hDstAmt1, hFrCpi, hFrCpiDel0⟩
  have hSz4 := spl_slot_size_eq hB h4 hnd4 hDL4
  have hSz6 := spl_slot_size_eq hB h6 hnd6 hDL6
  have ⟨hAdd1NW, _, hAdd1R, _, hAdd1F⟩ := DoStep.memLoadAddStoreU64_ok (hSpan0.off_noWrap (by decide) (by decide)).2.1 hAdd1
  have ⟨hAdd2NW, _, hAdd2R, _, hAdd2F⟩ := DoStep.memLoadAddStoreU64_ok (hSpan0.off_noWrap (by decide) (by decide)).2.1 hAdd2
  have ⟨hAdd3NW, _, hAdd3R, _, hAdd3F⟩ := DoStep.memLoadAddStoreU64_ok (hSpan1.off_noWrap (by decide) (by decide)).2.1 hAdd3
  have hS1Ag0 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x → s1.mem x = s0.mem x := fun x hx =>
    hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI0.1; omega)
      (fun hin => hDisjSlot h0 h4 (by omega) hnd0 hnd4 x (by rw [hOr0, hdSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
      (fun hin => hDisjSlot h0 h6 (by omega) hnd0 hnd6 x (by rw [hOr0, hdSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
      (fun hin => hDisjSlot h0 h4 (by omega) hnd0 hnd4 x (by rw [hOr0, hdSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
      (fun hin => hDisjSlot h0 h6 (by omega) hnd0 hnd6 x (by rw [hOr0, hdSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))
  have hS1Ag1 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x → s1.mem x = s0.mem x := fun x hx =>
    hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI1.1; omega)
      (fun hin => hDisjSlot h1 h4 (by omega) hnd1 hnd4 x (by rw [hOr1, hmSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
      (fun hin => hDisjSlot h1 h6 (by omega) hnd1 hnd6 x (by rw [hOr1, hmSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
      (fun hin => hDisjSlot h1 h4 (by omega) hnd1 hnd4 x (by rw [hOr1, hmSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
      (fun hin => hDisjSlot h1 h6 (by omega) hnd1 hnd6 x (by rw [hOr1, hmSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))
  have hPostOut01 : ∀ x,
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) 8 x →
      sPost.mem x = s1.mem x := fun x h1' h2' h3' => by rw [hAdd3F x h3', hAdd2F x h2', hAdd1F x h1']
  let DirtyKeys : Pubkey → Prop := fun k =>
    k = (metas[0]'h0).key ∨ k = (metas[1]'h1).key ∨ k = (metas[4]'h4).key ∨ k = (metas[6]'h6).key
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = s0.mem x := fun x hx hNotD => by
    rw [hPostOut01 x
      (fun hin => hNotD 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hNotD 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hNotD 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]
    exact hFrCpi x hx
      (fun hin => hNotD 4 h4 hnd4 (Or.inr (Or.inr (Or.inl rfl))) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
      (fun hin => hNotD 6 h6 hnd6 (Or.inr (Or.inr (Or.inr rfl))) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
      (fun hin => hNotD 4 h4 hnd4 (Or.inr (Or.inr (Or.inl rfl))) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
      (fun hin => hNotD 6 h6 hnd6 (Or.inr (Or.inr (Or.inr rfl))) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))
  have hOldV : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => hS1Ag0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 88 (by rw [hOr0, hdSz]; decide); rw [hOr0] at hR; exact hR
  have hOldI : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        rw [hAdd1F x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
        exact hS1Ag0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 104 (by rw [hOr0, hdSz]; decide); rw [hOr0] at hR; exact hR
  have hOldC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; omega
        rw [hPostOut01 x
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
          (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]
        exact hS1Ag0 x hIn0)]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 96 (by rw [hOr0, hdSz]; decide); rw [hOr0] at hR; exact hR
  have hOldIns : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
      (fun x hx => by
        have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hx; omega
        rw [hAdd2F x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
            hAdd1F x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))]
        exact hS1Ag1 x hIn1)]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 184 (by rw [hOr1, hmSz]; decide); rw [hOr1] at hR; exact hR
  have hPostV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre + amt := by
    rw [readU64_eq_of_mem_agree (s2 := s2) (by rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; omega
        rw [hAdd3F x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)),
            hAdd2F x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)])]
    rw [hAdd1R, hOldV]
  have hPostI : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre + amt := by
    rw [readU64_eq_of_mem_agree (s2 := s3) (by rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (fun x hx => by
        have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; omega
        exact hAdd3F x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)))]
    rw [hAdd2R, hOldI]
  have hPostIns : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre + amt := by
    rw [hAdd3R, hOldIns]
  have hPostTotSh : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) = acctMktTotalInsShares mPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
      (fun x hx => by
        have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hx; omega
        rw [hPostOut01 x
          (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hx; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
        exact hS1Ag1 x hIn1)]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 200 (by rw [hOr1, hmSz]; decide); rw [hOr1] at hR; exact hR
  obtain ⟨dPost, hdPost, hdPostLive, hdBF, hQM, hVP, hDPV, hDPC, hDPI, hDPR, hDPF, hdNM, hdNP, hdNI, hdNC⟩ :=
    dex_mut_4b_post df c metas signers ix sPost hB h0 hnd0 hW0 hdPre ⟨hdOwn, hdSz, hdMag⟩
      (fun x _ hIn0 hOut88 => by
        rw [hPostOut01 x
          (fun hin => hOut88 (by unfold inSpan at hin; unfold inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; rw [ptr_add 88 88 (by have := hI0.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
          (fun hin => hOut88 (by unfold inSpan at hin; unfold inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; rw [ptr_add 88 88 (by have := hI0.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
          (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]
        exact hS1Ag0 x (by rw [hdSz] at hIn0; exact hIn0)) hPostV hOldC hPostI
  obtain ⟨mPost, hmPost, hmPostLive, hmBF, hmIns2, hmTot2, hmDef2, hmNB2, hmAdl2, hmVal2, hmND, hmNP, hmNI, hmNC⟩ :=
    mkt_ins_mut_post df c metas signers ix sPost hB h1 hnd1 hW1 hmPre ⟨hmOwn, hmSz, hmMag⟩
      (fun x _ hIn1 hOutIns _ => by
        rw [hPostOut01 x
          (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          hOutIns]
        exact hS1Ag1 x (by rw [hmSz] at hIn1; exact hIn1)) hPostIns hPostTotSh
  have hSPL4 := spl_slot_nonperc df c metas signers ix sPost hB h4 hnd4 hOwn4 hDL4
    (fun x hx => by
      have hIn4 := slot_owner_in_full (progId := df.percProgId) hB h4 hnd4 x hx
      rw [hPostOut01 x
        (fun hin => hDisjSlot h4 h0 (by omega) hnd4 hnd0 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h4 h0 (by omega) hnd4 hnd0 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h4 h1 (by omega) hnd4 hnd1 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]
      exact hFrCpi x (by unfold inSpanNat at hx; have := hI4.1; rw [ptr_add 40 40 (by have := hI4.2.1; omega)] at hx; omega)
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI4.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI4.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI4.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI4.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin)))
    (fun x hx => by
      have hIn4 := slot_dataLen_in_full (progId := df.percProgId) hB h4 hnd4 x hx
      rw [hPostOut01 x
        (fun hin => hDisjSlot h4 h0 (by omega) hnd4 hnd0 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h4 h0 (by omega) hnd4 hnd0 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h4 h1 (by omega) hnd4 hnd1 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]
      exact hFrCpi x (by unfold inSpanNat at hx; have := hI4.1; rw [ptr_add 80 80 (by have := hI4.2.1; omega)] at hx; omega)
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI4.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI4.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI4.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI4.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
        (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin)))
  have hSPL6Own : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + 40) 32 x → sPost.mem x = s0.mem x := fun x hx => by
    have hIn6 := slot_owner_in_full (progId := df.percProgId) hB h6 hnd6 x hx
    rw [hPostOut01 x
      (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]
    exact hFrCpi x (by unfold inSpanNat at hx; have := hI6.1; rw [ptr_add 40 40 (by have := hI6.2.1; omega)] at hx; omega)
      (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI6.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI6.2.1; omega)] at hin; omega)
      (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI6.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI6.2.1; omega)] at hin; omega)
  have hSPL6DL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + 80) 8 x → sPost.mem x = s0.mem x := fun x hx => by
    have hIn6 := slot_dataLen_in_full (progId := df.percProgId) hB h6 hnd6 x hx
    rw [hPostOut01 x
      (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
      (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]
    exact hFrCpi x (by unfold inSpanNat at hx; have := hI6.1; rw [ptr_add 80 80 (by have := hI6.2.1; omega)] at hx; omega)
      (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI6.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI6.2.1; omega)] at hin; omega)
      (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI6.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI6.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hSPL6 := spl_slot_nonperc df c metas signers ix sPost hB h6 hnd6 hOwn6 hDL6 hSPL6Own hSPL6DL
  have hVPostNat : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat + amt.toNat := by
    rw [hDPV, u64_add_toNat_noWrap (by rw [← hOldV]; exact hAdd1NW)]
  have hIPostNat : (acctDexTotalInsurance dPost).toNat = (acctDexTotalInsurance dPre).toNat + amt.toNat := by
    rw [hDPI, u64_add_toNat_noWrap (by rw [← hOldI]; exact hAdd2NW)]
  have hMInsPostNat : (acctMktInsurance mPost).toNat = (acctMktInsurance mPre).toNat + amt.toNat := by
    rw [hmIns2, u64_add_toNat_noWrap (by rw [← hOldIns]; exact hAdd3NW)]
  have h4BPost : acctDexFourBuckets dPost = acctDexFourBuckets dPre + amt.toNat := by
    unfold acctDexFourBuckets; rw [hDPC, hIPostNat, hDPR, hDPF]; omega
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (dexConserved_of_inflow df c metas signers ix sPost DirtyKeys hB hMem
      hdPre hdPost hdPostLive hQM hVP hdVltKey hVPostNat h4BPost
      (fun k a1 hd hne0 h1' => by
        rcases hd with rfl | rfl | rfl | rfl
        · exact absurd rfl hne0
        · rw [hmPre] at h1'; cases h1'; exact fun h => absurd (hmMag.symm.trans h.2.2) (by decide)
        · exact (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).1
        · exact (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).1)
      (fun k a1 hd hne4 hne6 h1' => by
        rcases hd with rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hdOwn.symm.trans hS.1)
        · rw [hmPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hmOwn.symm.trans hS.1)
        · exact absurd rfl hne4
        · exact absurd rfl hne6)
      (fun vA hv4 hvSpl4 hvOwn4 hvDel4 => by
        have hOr4 : c.acctOrEmpty (metas[4]'h4).key = vA := by unfold Chain.acctOrEmpty; rw [hv4]
        have hDel4S0 : s0.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + 72) = 0 := by
          have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h4 hnd4 72 (by rw [hOr4, hvSpl4.2.1]; decide)
          rw [hOr4] at hR; exact hR.trans hvDel4
        have hOwn4S0 : readPubkey s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + 32) = (metas[3]'h3).key :=
          (hFrCpiDel0 hDel4S0).1.trans hI3.2.2.2.1
        have hR32 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h4 hnd4 32 (by rw [hOr4, hvSpl4.2.1]; decide)
        rw [hOr4] at hR32
        exact hVaultNotSig ((hvOwn4.symm.trans (hR32.symm.trans hOwn4S0)) ▸ hSig3Mem))
      (fun vA hv6 hvSpl6 hvDel6 => by
        have hOr6 : c.acctOrEmpty (metas[6]'h6).key = vA := by unfold Chain.acctOrEmpty; rw [hv6]
        have hR64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h6 hnd6 64 (by rw [hOr6, hvSpl6.2.1]; decide)
        rw [hOr6, show UInt64.ofNat 64 = 64 from rfl] at hR64
        have hAmt6 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) + 64) = vA.splAmount + amt := by
          rw [readU64_eq_of_mem_agree (s2 := s1) (by rw [ptr_add 64 64 (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
            (fun x hx => by
              have hIn6 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (c.acctOrEmpty (metas[6]'h6).key).data.size x :=
                slot_data_span_in_full (progId := df.percProgId) (off := 64) (w := 8) hB h6 hnd6 (by rw [hSz6]; decide) x
                  (by unfold inSpanNat at hx; unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; exact hx)
              exact hPostOut01 x
                (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)))]
          rw [hDstAmt1, hR64]; rfl
        obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ :=
          spl_slot_post_v1 df c metas signers ix sPost hB h6 hnd6 hWrt6 hv6 hvSpl6 hvDel6 hSPL6Own hSPL6DL
            (fun x hx hNot64 => by
              have hIn6 := slot_data_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; omega) x hx
              rw [hPostOut01 x
                (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]
              exact hFrCpi x (by unfold inSpanNat at hx; have := hI6.1; omega)
                (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
                hNot64
                (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
                (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI6.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega))
            hAmt6
        exact ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2,
          by rw [hvAmt2, u64_add_toNat_noWrap (by change (byteArrayReadU64 vA.data 64).toNat + amt.toNat < 2 ^ 64; rw [← hR64]; exact hDstNoWrap)]⟩))
    (fun hAll mKey =>
      receiptPoolBounded_of_pool_shares_mono (hAll mKey)
        (fun rKey r2 hr2 hRec =>
          commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
            (fun hd => by
              rcases hd with rfl | rfl | rfl | rfl
              · rw [hdPost] at hr2; cases hr2; exact hdNI hRec.1
              · rw [hmPost] at hr2; cases hr2; exact hmNI hRec.1
              · exact (not_perc_of_splOwner df (hSPL4.2 r2 hr2).1).2.2.2.1 hRec.1
              · exact (not_perc_of_splOwner df (hSPL6.2 r2 hr2).1).2.2.2.1 hRec.1)
            hr2 (by rw [hRec.1.2.1]; decide))
        (fun m2 hm2 hLiveM2 => by
          by_cases hEq1 : mKey = (metas[1]'h1).key
          · subst hEq1; rw [hmPost] at hm2; cases hm2
            exact ⟨mPre, hmPre, ⟨hmOwn, hmSz, hmMag⟩, by rw [hmTot2]; exact Nat.le_refl _⟩
          · exact ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
              (fun hd => by
                rcases hd with rfl | rfl | rfl | rfl
                · rw [hdPost] at hm2; cases hm2; exact hdNM hLiveM2
                · exact hEq1 rfl
                · exact (not_perc_of_splOwner df (hSPL4.2 m2 hm2).1).2.1 hLiveM2
                · exact (not_perc_of_splOwner df (hSPL6.2 m2 hm2).1).2.1 hLiveM2)
              hm2 (by rw [hLiveM2.2.1]; decide), hLiveM2, Nat.le_refl _⟩)
        (fun m1 hm1 hLC1 => by
          by_cases hEq1 : mKey = (metas[1]'h1).key
          · subst hEq1; rw [hmPre] at hm1; cases hm1; exact ⟨mPost, hmPost, Or.inl hmPostLive⟩
          · exact ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
              (fun hd => by
                rcases hd with rfl | rfl | rfl | rfl
                · rw [hdPre] at hm1; cases hm1; exact hLC1.elim (fun h => absurd (hdMag.symm.trans h.2.2) (by decide)) (fun h => absurd (hdMag.symm.trans h.2.2) (by decide))
                · exact hEq1 rfl
                · exact hLC1.elim (not_perc_of_splOwner df (hSPL4.1 m1 hm1).1).2.1 (not_perc_of_splOwner df (hSPL4.1 m1 hm1).1).2.2.2.2
                · exact hLC1.elim (not_perc_of_splOwner df (hSPL6.1 m1 hm1).1).2.1 (not_perc_of_splOwner df (hSPL6.1 m1 hm1).1).2.2.2.2)
              hm1, hLC1⟩))
    (fun hd a1 a2 h1' h2' hL1 => by
      rcases hd with h | h | h | h
      · rw [h, hdPre] at h1'; cases h1'; rw [h, hdPost] at h2'; cases h2'; exact ⟨hdPostLive, hdBF⟩
      · rw [h, hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 (h ▸ h1')).1).1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 (h ▸ h1')).1).1)
    (fun mKey a1 a2 hd h1' h2' hL1 _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmBF
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
    (fun k a1 hd h1' hC1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hC1.2.2) (by decide)
      · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hC1.2.2) (by decide)
      · exact absurd hC1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.2.2
      · exact absurd hC1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.2.2)
    (fun pKey a1 hd h1' hL1 _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.1)
    (fun rKey a1 hd h1' hL1 _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.2.1)
    (fun mKey a1 a2 hd _ h1' h2' hL1 _ _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'
        rw [hMInsPostNat, hmTot2]
        exact SharePool.donate_nav_monotone (acctMktInsurance mPre).toNat amt.toNat (acctMktTotalInsShares mPre).toNat
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
    (fun mKey a1 a2 hd h1' h2' hNB1 _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2'; cases h2'; exact absurd hL2 hdNM
      · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmNB2 hNB1 hL2
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL4.2 a2 h2').1).2.1
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL6.2 a2 h2').1).2.1)
    (fun mKey a1 a2 hd h1' h2' _ hAdl1 hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2'; cases h2'; exact absurd hL2 hdNM
      · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmAdl2 hAdl1 hL2
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL4.2 a2 h2').1).2.1
      · exact absurd hL2 (not_perc_of_splOwner df (hSPL6.2 a2 h2').1).2.1)
    (fun mKey a1 a2 hd h1' h2' hL1 _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmVal2
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
    (fun _ _ hd hAct => by
      rcases hAct with ⟨a1, h1', hL1, _, _⟩
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.1)
    (fun m a1 hd h1' hL1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
      · rw [hmPre] at h1'; cases h1'; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ hD => hmDef2.trans hD⟩
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
    (fun m a2 hd hNone h2' => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2'; cases h2'; exact hdNM
      · rw [hmPre] at hNone; cases hNone
      · exact (not_perc_of_splOwner df (hSPL4.2 a2 h2').1).2.1
      · exact (not_perc_of_splOwner df (hSPL6.2 a2 h2').1).2.1)

private theorem op8_init_receipt_branch
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length) (h3 : 3 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    {rPre : ChainAcct} (hrPre : c.accts (metas[2]'h2).key = some rPre)
    (hrOwn : rPre.owner = df.percProgId) (hrSz : rPre.data.size = 88)
    (mid : UInt64) (jp : Unit → SolanaM Unit)
    (k : (if ((serializeTx c metas signers ix df.percProgId).readU32
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.magic) == 0) = true
          then do
            Program.zeroWordsLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) 0 (InsOff.size >>> 3)
            storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.magic MAGIC_INSURANCE
            storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.marketId mid
            pubkeyCopy (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.owner)
              (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
            let __r ← pubkeyCopy (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.market)
              (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
            jp __r
          else do
            SolanaM.require ((← loadU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
            Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.owner) PErr.ownerMismatch
            Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.market) PErr.marketMismatch
            let __r ← SolanaM.require ((← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.marketId) == mid) PErr.marketMismatch
            jp __r) (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sInit : SvmState,
      sInit.stackSp = STACK_MEM_HI ∧ sInit.cpiHandler = defaultCpiHandler ∧
      sInit.callerProgramId = (serializeTx c metas signers ix df.percProgId).callerProgramId ∧
      sInit.slot = (serializeTx c metas signers ix df.percProgId).slot ∧
      memEqOutside sInit.mem (serializeTx c metas signers ix df.percProgId).mem
        (inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) 88) ∧
      sInit.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + 0) = MAGIC_INSURANCE ∧
      readPubkey sInit (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.owner) = (metas[3]'h3).key ∧
      readPubkey sInit (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.market) = (metas[1]'h1).key ∧
      ((acctMagic rPre = 0 ∧ sInit.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) = 0) ∨
       (isLiveInsAcct df.percProgId rPre ∧ acctInsOwner rPre = (metas[3]'h3).key ∧
        acctInsMarket rPre = (metas[1]'h1).key ∧
        sInit.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) = acctInsShares rPre)) ∧
      jp () sInit = .ok () sPost := by
  let s0 := serializeTx c metas signers ix df.percProgId
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = rPre := by unfold Chain.acctOrEmpty; rw [hrPre]
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
  let rData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
  have hRDataN : rData.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat + 88 := hPD2
  have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
  have hCpi0 : s0.cpiHandler = defaultCpiHandler := rfl
  have hDisjSlot : ∀ {a b : Nat} (ha : a < metas.length) (hb : b < metas.length), a ≠ b →
      ((txAccSpecs c metas signers)[a]'(by rw [txAccSpecs_length]; exact ha)).isDup = false →
      ((txAccSpecs c metas signers)[b]'(by rw [txAccSpecs_length]; exact hb)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) (c.acctOrEmpty (metas[a]'ha).key).data.size x →
           inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b) (c.acctOrEmpty (metas[b]'hb).key).data.size x → False :=
    fun ha hb hab hnda hndb x hxa hxb => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB ha hb hab hnda hndb hxb hxa
  have hR0 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h2 hnd2 0 (by rw [hOr2, hrSz]; decide)
  rw [hOr2, show UInt64.ofNat 0 = 0 from rfl] at hR0
  split at k
  · rename_i hMag0
    have hrMag0 : acctMagic rPre = 0 := hR0.symm.trans (beq_iff_eq.mp hMag0)
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, z0, hz0, k⟩
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, z1, hz1, k⟩; rw [storeU32_ok_iff] at hz1
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, z2, hz2, k⟩; rw [storeU64_ok_iff] at hz2
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, z3, hz3, k⟩
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, z4, hz4, k⟩
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + 88 ≤ 2 ^ 64 := by have := hI2.2.1; omega
    have hZFr := zeroWordsLoop_writesWithin rData 0 (InsOff.size >>> 3) (by rw [u64_add_0]; have : (InsOff.size >>> 3).toNat * 8 = 88 := (by decide); omega) (by decide) s0 () z0 hz0
    have hZBy := zeroWordsLoop_zero_bytes rData 0 (InsOff.size >>> 3) (by rw [u64_add_0]; have : (InsOff.size >>> 3).toNat * 8 = 88 := (by decide); omega) (by decide) s0 z0 hz0
    have hZM := zeroWordsLoop_preserves_meta rData 0 (InsOff.size >>> 3) s0 z0 hz0
    have h16 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.owner 16 (by omega)
    have h48 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.market 48 (by omega)
    have h80 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.shares 80 (by omega)
    have h8 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.marketId 8 (by omega)
    have hPK3 := pubkeyCopy_ok_spec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.owner) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) z2 z3 (by omega) (by rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)]; have := hI3.2.1; omega) hz3
    have hPK1 := pubkeyCopy_ok_spec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.market) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) z3 z4 (by omega) (by rw [keyPtr_toNat_of_lt (by have := hI1.2.1; omega)]; have := hI1.2.1; omega) hz4
    have hD23 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h3 (by omega) hnd2 hnd3
    have hD21 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h1 (by omega) hnd2 hnd1
    have hSpD23 : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.owner) 32 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) 32 := by
      unfold spansDisjoint; rw [h16, keyPtr_toNat_of_lt (by have := hI3.2.1; omega)]; have : (32 : UInt64).toNat = 32 := rfl
      exact hD23.elim (fun h => Or.inl (by rw [hOr2, hrSz] at h; omega)) (fun h => Or.inr (by omega))
    have hSpD21 : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.market) 32 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) 32 := by
      unfold spansDisjoint; rw [h48, keyPtr_toNat_of_lt (by have := hI1.2.1; omega)]; have : (32 : UInt64).toNat = 32 := rfl
      exact hD21.elim (fun h => Or.inl (by rw [hOr2, hrSz] at h; omega)) (fun h => Or.inr (by omega))
    have hOutZ2 : ∀ x, ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) 88 x → z2.mem x = s0.mem x := fun x hx => by
      have hO : x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat ∨ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + 88 ≤ x.toNat := by unfold inSpanNat at hx; omega
      rw [w64_mem_out_off x hz2 (by omega) (by decide) hO, w32_mem_out_off x hz1 (by omega) (by decide) hO]
      exact hZFr x (fun hin => hx (by unfold inSpanNat at hin ⊢; rw [u64_add_0] at hin; have : (InsOff.size >>> 3).toNat * 8 = 88 := (by decide); omega))
    have hOutZ3 : ∀ x, ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) 88 x → z3.mem x = s0.mem x := fun x hx =>
      (hPK3.2.2.2.2.2.2 x (fun hin => hx (by unfold inSpanNat at hin ⊢; omega))).trans (hOutZ2 x hx)
    have hOutZ4 : memEqOutside z4.mem s0.mem (inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) 88) := fun x hx =>
      (hPK1.2.2.2.2.2.2 x (fun hin => hx (by unfold inSpanNat at hin ⊢; omega))).trans (hOutZ3 x hx)
    have hK3z2 : readPubkey z2 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) = (metas[3]'h3).key :=
      (readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)]; have := hI3.2.1; omega)
        (fun x hx => hOutZ2 x (fun hin => hDisjSlot h3 h2 (by omega) hnd3 hnd2 x
          (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)] at hx; omega)
          (slot_data_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; omega) x hin)))).trans hI3.2.2.2.1
    have hK1z3 : readPubkey z3 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) = (metas[1]'h1).key :=
      (readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
        (fun x hx => hOutZ3 x (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x
          (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI1.2.1; omega)] at hx; omega)
          (slot_data_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; omega) x hin)))).trans hI1.2.2.2.1
    refine ⟨z4, by rw [hPK1.1, hPK3.1, (w64_meta hz2).1, (w32_meta hz1).1, hZM.1, hSp0],
      by rw [hPK1.2.1, hPK3.2.1, (w64_meta hz2).2.1, (w32_meta hz1).2.1, hZM.2.1, hCpi0],
      by rw [hPK1.2.2.1, hPK3.2.2.1, (w64_meta hz2).2.2.1, (w32_meta hz1).2.2.1, hZM.2.2.1],
      by rw [hPK1.2.2.2.2.1, hPK3.2.2.2.2.1, (w64_meta hz2).2.2.2, (w32_meta hz1).2.2.2, hZM.2.2.2.2],
      hOutZ4, ?_, ?_, (hPK1.2.2.2.2.2.1 hSpD21).trans hK1z3, Or.inl ⟨hrMag0, ?_⟩, k⟩
    · rw [readU32_eq_of_mem_agree (s2 := z1) (by rw [u64_add_0]; omega) (fun x hx => by
        unfold inSpanNat at hx; rw [u64_add_0] at hx
        rw [hPK1.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            hPK3.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            w64_mem_out x hz2 (by omega) (Or.inl (by omega))])]
      rw [hz1, show InsOff.magic = 0 from rfl, readU32_writeU32_same]
    · rw [readPubkey_eq_of_mem_agree (s2 := z3) (by omega) (fun x hx =>
        hPK1.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; omega))]
      exact (hPK3.2.2.2.2.2.1 hSpD23).trans hK3z2
    · exact readU64_zero_of_zero_bytes (by omega) fun x hx => by
        unfold inSpanNat at hx
        rw [hPK1.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            hPK3.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            w64_mem_out x hz2 (by omega) (Or.inr (by omega)),
            w32_mem_out x hz1 (by rw [show InsOff.magic = 0 from rfl, u64_add_0]; omega) (Or.inr (by rw [show InsOff.magic = 0 from rfl, u64_add_0]; omega))]
        exact hZBy x (by unfold inSpanNat; rw [u64_add_0]; have : (InsOff.size >>> 3).toNat * 8 = 88 := (by decide); omega)
  · rename_i hMag0
    have k := bind_loadU32_ok k
    have ⟨hMagInsB, k⟩ := bind_require_ok k
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hOwnEq, k⟩
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hMktEq, k⟩
    have k := bind_loadU64_ok k
    have ⟨_, k⟩ := bind_require_ok k
    have hMagIns : s0.readU32 (rData + 0) = MAGIC_INSURANCE := beq_iff_eq.mp hMagInsB
    have hrMag : acctMagic rPre = MAGIC_INSURANCE := hR0.symm.trans hMagIns
    have hOwnK3 : readPubkey s0 (rData + InsOff.owner) = (metas[3]'h3).key :=
      ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwnEq).1.symm.trans hI3.2.2.2.1
    have hMktK1 : readPubkey s0 (rData + InsOff.market) = (metas[1]'h1).key :=
      ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hMktEq).1.symm.trans hI1.2.2.2.1
    have hrOwnPre : acctInsOwner rPre = (metas[3]'h3).key := by
      have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 16 (by rw [hOr2, hrSz]; decide)
      rw [hOr2] at hR; exact hR.symm.trans hOwnK3
    have hrMktPre : acctInsMarket rPre = (metas[1]'h1).key := by
      have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 48 (by rw [hOr2, hrSz]; decide)
      rw [hOr2] at hR; exact hR.symm.trans hMktK1
    have hrShPre : s0.readU64 (rData + InsOff.shares) = acctInsShares rPre := by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2 80 (by rw [hOr2, hrSz]; decide)
      rw [hOr2] at hR; exact hR
    exact ⟨s0, hSp0, hCpi0, rfl, rfl, memEqOutside_refl _ _, hMagIns, hOwnK3, hMktK1,
      Or.inr ⟨⟨hrOwn, hrSz, hrMag⟩, hrOwnPre, hrMktPre, hrShPre⟩, k⟩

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
  let s0 := serializeTx c metas signers ix df.percProgId
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleDepositInsurance at hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ixV, progId⟩, sP, hParse, k⟩
  obtain ⟨rfl, hLen8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse8_ok hParse
  have hMLen : 8 ≤ metas.length := by rw [txAccSpecs_length] at hLen8; exact hLen8
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  have h6 : 6 < metas.length := by omega
  have h7 : 7 < metas.length := by omega
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) k with ⟨_, hND0, k⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) k with ⟨_, hND1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) k with ⟨_, hND3, k⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) k with ⟨_, hND4, k⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) k with ⟨_, hND5, k⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) k with ⟨_, hND6, k⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) k with ⟨_, hND7, k⟩
  have hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h0) ((prog_requireNonDup_ok_iff _ _ _).mp hND0).1
  have hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h1) ((prog_requireNonDup_ok_iff _ _ _).mp hND1).1
  have hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h3) ((prog_requireNonDup_ok_iff _ _ _).mp hND3).1
  have hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h4) ((prog_requireNonDup_ok_iff _ _ _).mp hND4).1
  have hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h5) ((prog_requireNonDup_ok_iff _ _ _).mp hND5).1
  have hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h6) ((prog_requireNonDup_ok_iff _ _ _).mp hND6).1
  have hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h7) ((prog_requireNonDup_ok_iff _ _ _).mp hND7).1
  have ⟨_, k⟩ := bind_require_ok k
  rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, hSig3, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt0, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hDexEq, k⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, hNe46, k⟩
  have k := bind_loadU8_ok k
  have ⟨_, k⟩ := bind_require_ok k
  have k := bind_loadU64_ok k
  have ⟨hAmtPosB, k⟩ := bind_require_ok k
  let amt := s0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1)
  have hAmtPos : 0 < amt.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB)
  rcases do_if_val_jp_ok k with ⟨donate, sDon, hDon, k⟩
  have hsDon : sDon = s0 := by
    by_cases h10 : UInt64.ofNat ix.size ≥ 10
    · simp only [h10, ↓reduceIte, loadU8_ok_iff] at hDon; exact hDon.2
    · simp only [h10, ↓reduceIte, pure_ok_iff] at hDon; exact hDon.2
  subst sDon
  have k := bind_loadU8_ok k
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_live4 hB h0 hnd0 (by decide) hChk0
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag⟩ := slot_checked_live4 hB h1 hnd1 (by decide) hChk1
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hW0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrt0).1
  have hW1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff _ _ _).mp hWrt1).1
  have hSig3Mem : (metas[3]'h3).key ∈ signers := hI3.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff _ _ _).mp hSig3).1
  have hVM' := (prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hVM
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSpan0 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hSpan1 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz])
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hPD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (by have := hI4.2.1; omega)
  have hPD6 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (by have := hI6.2.1; omega)
  have hD46 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h4 h6 (by omega) hnd4 hnd6
  have hDisjSlot : ∀ {a b : Nat} (ha : a < metas.length) (hb : b < metas.length), a ≠ b →
      ((txAccSpecs c metas signers)[a]'(by rw [txAccSpecs_length]; exact ha)).isDup = false →
      ((txAccSpecs c metas signers)[b]'(by rw [txAccSpecs_length]; exact hb)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) (c.acctOrEmpty (metas[a]'ha).key).data.size x →
           inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b) (c.acctOrEmpty (metas[b]'hb).key).data.size x → False :=
    fun ha hb hab hnda hndb x hxa hxb => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB ha hb hab hnda hndb hxb hxa
  have hdVltKey : acctDexVaultPda dPre = (metas[6]'h6).key := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0 40 (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hR; exact hR.symm.trans (hVM'.2.2.2.2.2.1.symm.trans hI6.2.2.2.1)
  have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
  have hCpi0 : s0.cpiHandler = defaultCpiHandler := rfl
  by_cases hDonNz : (donate != 0) = true
  · simp only [hDonNz, ↓reduceIte] at k
    exact op8_donate_branch df c metas signers ix sPost hVaultNotSig hB hMLen
      hnd0 hnd1 hnd3 hnd4 hnd6 hnd7 hdPre hdOwn hdSz hdMag hmPre hmOwn hmSz hmMag hW0 hW1 hSig3Mem
      hVM'.2.2.2.1 ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe46).1 hdVltKey k
  · -- Branch B: Share-minting LP insurance deposit (`donate == 0`)
    simp only [hDonNz, Bool.false_eq_true, ↓reduceIte] at k
    have k := bind_loadU64_ok k
    have k := bind_loadU64_ok k
    rcases bind_pureM_ok (pureM_prog_requireNonDup _) k with ⟨_, hND2, k⟩
    rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt2, k⟩
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hOwnR, k⟩
    unfold AccountView.dataLen at k
    have k := bind_loadU64_ok k
    have ⟨hLenR88, k⟩ := bind_require_ok k
    have k := bind_loadU64_ok k
    have hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false :=
      nonDup_of_marker_on_validInput hv (by rw [txAccSpecs_length]; exact h2) ((prog_requireNonDup_ok_iff _ _ _).mp hND2).1
    have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
    have hW2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff _ _ _).mp hWrt2).1
    have hrSzOr : (c.acctOrEmpty (metas[2]'h2).key).data.size = 88 := by
      have hDL : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + ABI.accDataLenOffset) = 88 := beq_iff_eq.mp hLenR88
      have hEq : UInt64.ofNat (c.acctOrEmpty (metas[2]'h2).key).data.size = 88 := hI2.2.2.2.2.2.2.1.symm.trans hDL
      have hLt := hB.2.1 (metas[2]'h2) (List.getElem_mem h2)
      have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      have h1' := congrArg UInt64.toNat hEq
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1'; exact h1'
    obtain ⟨rPre, hrPre, hOr2⟩ := slot_exists_some_of_size_pos (k := (metas[2]'h2).key) (by rw [hrSzOr]; decide)
    have hrSz : rPre.data.size = 88 := hOr2 ▸ hrSzOr
    have hrOwn : rPre.owner = df.percProgId := by
      rw [← hOr2, ← hI2.2.2.2.2.1]
      exact ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwnR).1.trans (serializeTx_progId_eq c metas signers ix df.percProgId hB)
    have hSpan2 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.size :=
      slot_nonDup_data_spanValid (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; rfl)
    have hPD2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
    let rData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    have hRDataN : rData.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat + 88 := hPD2
    let totSh := s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares)
    let ins := s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance)
    have hTotShPre : totSh = acctMktTotalInsShares mPre := by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 200 (by rw [hOr1, hmSz]; decide); rw [hOr1] at hR; exact hR
    have hInsPre : ins = acctMktInsurance mPre := by
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 184 (by rw [hOr1, hmSz]; decide); rw [hOr1] at hR; exact hR
    -- Step 1: Unify fresh-receipt init (`magic == 0`) vs existing-receipt verification (`magic == MAGIC_INSURANCE`)
    have k := bind_loadU32_ok k
    obtain ⟨sInit, hSpInit, hCpiInit, hCalInit, hSlInit, hOutInit, hMagInit, hOwnInit, hMktInit, hInitCase, k⟩ :=
      op8_init_receipt_branch df c metas signers ix sPost hB h1 h2 h3 hnd1 hnd2 hnd3 hrPre hrOwn hrSz
        (s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.marketId)) _ k
    -- Step 2: Unify `minted` calculation (`totSh == 0` vs `totSh > 0` with `mulDiv64_full_spec`)
    have hMEx : ∃ minted sM,
        0 < minted.toNat ∧
        sM.cpiHandler = defaultCpiHandler ∧ sM.callerProgramId = s0.callerProgramId ∧ sM.slot = s0.slot ∧
        StackStep sInit sM 8 ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM.mem x = sInit.mem x) ∧
        ((totSh = 0 ∧ minted = amt) ∨
         (0 < totSh.toNat ∧ 0 < ins.toNat ∧ minted.toNat = SharePool.sharesOf amt.toNat totSh.toNat ins.toNat)) ∧
        (do CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
              amt (s0.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.decimals))
            Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBalance amt
            Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.totalInsurance amt
            Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.insurance amt
            if totSh == 0 && decide (ins > 0) then
              Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.totalInsShares ins
            Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.totalInsShares minted
            Program.addU64At rData InsOff.shares minted
            let curSlot ← Program.getClockSlot
            let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
            storeU32 rData InsOff.lastDepositBucket curBucket.toUInt32) sM = .ok () sPost := by
      split at k
      · rename_i hT0
        have ⟨_, k⟩ := bind_require_ok k
        rw [bind_ok_iff] at k; rcases k with ⟨minted, sM, hP, k⟩
        rw [pure_ok_iff] at hP; rcases hP with ⟨hM, hS⟩; subst hM; rw [hS] at k
        have ⟨hMintPosB, k⟩ := bind_require_ok k
        exact ⟨amt, sInit, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hMintPosB),
          hCpiInit, hCalInit, hSlInit, StackStep.refl _ _, fun _ _ => rfl, Or.inl ⟨beq_iff_eq.mp hT0, rfl⟩, k⟩
      · rename_i hT0
        have ⟨hInsPosB, k⟩ := bind_require_ok k
        rw [bind_ok_iff] at k; rcases k with ⟨minted, sM, hMul, k⟩
        have ⟨hMintPosB, k⟩ := bind_require_ok k
        have hTotPos : 0 < totSh.toNat := by
          have hNe : totSh ≠ 0 := fun h => hT0 (by change (totSh == 0) = true; rw [h]; rfl)
          exact Nat.pos_of_ne_zero fun h0 => hNe (UInt64.toNat_inj.mp h0)
        have hInsPos : 0 < ins.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hInsPosB)
        have hSpM : StackRoom sInit 8 := ⟨by rw [hSpInit]; decide, by rw [hSpInit]; exact Nat.le_refl _⟩
        have hFull := MathSpecs.mulDiv64_full_spec amt totSh ins minted sInit sM hSpM hMul
        have hMeta := MathSpecs.mulDiv64_preservesMeta amt totSh ins sInit minted sM hMul
        exact ⟨minted, sM, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hMintPosB),
          hMeta.2.2.2.2.2.2.2.trans hCpiInit, hMeta.2.2.2.2.2.2.1.trans hCalInit, hFull.2.2.2.2.2.2.2.trans hSlInit,
          hFull.2.2.2.2.1, fun x hx => hFull.2.2.2.2.2.2.1 x (UInt64.le_iff_toNat_le.mpr hx),
          Or.inr ⟨hTotPos, hInsPos, hFull.2.1⟩, k⟩
    rcases hMEx with ⟨minted, sM, hMintPos, hCpiM, hCalM, hSlM, hStM, hAbvM, hMintVal, k⟩
    -- Step 3: SPL TransferChecked + DEX/Market/Receipt updates + Clock/Bucket store
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s1, hCpi, k⟩
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s2, hAdd1, k⟩
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s3, hAdd2, k⟩
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s4, hAdd3, k⟩
    rcases do_if_jp_ok k with ⟨s5, hDeadStep, k⟩
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s6, hAddTot, k⟩
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s7, hAddSh, k⟩
    rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨curSlot, s8, hClk, k⟩
    rw [storeU32_ok_iff] at k
    -- `sM` agrees with `s0` everywhere outside `inSpanNat rData 88` above `ACC_MEM_LO`
    have hSMOut2 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat rData 88 x → sM.mem x = s0.mem x := fun x hx hNot2 =>
      (hAbvM x hx).trans (hOutInit x hNot2)
    have hSMSlotNe2 : ∀ {j : Nat} (hj : j < metas.length), j ≠ 2 →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
          sM.mem x = s0.mem x := fun hj hj2 hndj x hxj =>
      hSMOut2 x (by unfold inSlotFull inSpanNat at hxj; have := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj).1; omega)
        (fun hin => hDisjSlot hj h2 hj2 hndj hnd2 x hxj (slot_data_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; omega) x hin))
    have hTokM : accKey sM (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = splTokenProgId := by
      unfold accKey
      exact (readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI7.2.1; omega)]; have := hI7.2.1; omega)
        (fun x hx => hSMSlotNe2 h7 (by omega) hnd7 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI7.2.1; omega)] at hx; omega))).trans hVM'.2.2.2.1
    have hNe46M : accKey sM (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) ≠ accKey sM (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) := by
      unfold accKey
      rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)]; have := hI4.2.1; omega)
            (fun x hx => hSMSlotNe2 h4 (by omega) hnd4 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)] at hx; omega)),
          readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
            (fun x hx => hSMSlotNe2 h6 (by omega) hnd6 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI6.2.1; omega)] at hx; omega))]
      exact ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe46).1
    have hStHiGe : 800 ≤ STACK_MEM_HI.toNat := by decide
    rcases cpi_tokenTransferChecked_ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
        amt _ sM s1
        (by have := hStM.1; rw [hSpInit] at this; omega) (by have := hStM.2; rw [hSpInit] at this; omega)
        hCpiM hTokM hNe46M
        ⟨hI4.1, by have := hI4.2.1; omega⟩ ⟨hI6.1, by have := hI6.2.1; omega⟩
        ⟨hI7.1, by have := hI7.2.1; omega⟩ ⟨hI3.1, by have := hI3.2.1; omega⟩
        (hD46.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hCpi with
      ⟨_, _, _, hStCpi, hOwn4M, hOwn6M, hDL4M, hDL6M, hWrt4M, hWrt6M, _, _, _, hDstNWM, _, hDstAmt1, hFrCpi, hFrCpiDel0⟩
    -- Bridge `sM` SPL properties back to `s0`
    have hOwn4 : accOwner s0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) = splTokenProgId := by
      rw [← hOwn4M]; unfold accOwner
      exact readPubkey_eq_of_mem_agree (by rw [ownerPtr_toNat_of_lt (by have := hI4.2.1; omega)]; have := hI4.2.1; omega)
        (fun x hx => (hSMSlotNe2 h4 (by omega) hnd4 x (slot_owner_in_full (progId := df.percProgId) hB h4 hnd4 x hx)).symm)
    have hOwn6 : accOwner s0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId := by
      rw [← hOwn6M]; unfold accOwner
      exact readPubkey_eq_of_mem_agree (by rw [ownerPtr_toNat_of_lt (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
        (fun x hx => (hSMSlotNe2 h6 (by omega) hnd6 x (slot_owner_in_full (progId := df.percProgId) hB h6 hnd6 x hx)).symm)
    have hDL4 : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 + ABI.accDataLenOffset) = 165 := by
      rw [← hDL4M]
      exact readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by have := hI4.2.1; omega)]; have := hI4.2.1; omega)
        (fun x hx => (hSMSlotNe2 h4 (by omega) hnd4 x (slot_dataLen_in_full (progId := df.percProgId) hB h4 hnd4 x hx)).symm)
    have hDL6 : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset) = 165 := by
      rw [← hDL6M]
      exact readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
        (fun x hx => (hSMSlotNe2 h6 (by omega) hnd6 x (slot_dataLen_in_full (progId := df.percProgId) hB h6 hnd6 x hx)).symm)
    have hWrt6 : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accIsWritableOffset) ≠ 0 := by
      rw [← hSMSlotNe2 h6 (by omega) hnd6 _ (by unfold inSlotFull inSpanNat; rw [ptr_add ABI.accIsWritableOffset 2 (by have := hI6.2.1; omega)]; omega)]; exact hWrt6M
    have hSz4 := spl_slot_size_eq hB h4 hnd4 hDL4
    have hSz6 := spl_slot_size_eq hB h6 hnd6 hDL6
    have ⟨hAdd1NW, hs2Eq, hAdd1R, _, hAdd1F⟩ := DoStep.memLoadAddStoreU64_ok (hSpan0.off_noWrap (by decide) (by decide)).2.1 hAdd1
    have ⟨hAdd2NW, hs3Eq, hAdd2R, _, hAdd2F⟩ := DoStep.memLoadAddStoreU64_ok (hSpan0.off_noWrap (by decide) (by decide)).2.1 hAdd2
    have ⟨hAdd3NW, hs4Eq, hAdd3R, _, hAdd3F⟩ := DoStep.memLoadAddStoreU64_ok (hSpan1.off_noWrap (by decide) (by decide)).2.1 hAdd3
    have hDead : s5.stackSp = s4.stackSp ∧
        memEqOutside s5.mem s4.mem (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) 8) ∧
        (s5.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares)).toNat =
          (s4.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares)).toNat +
          (if totSh == 0 && decide (ins > 0) then ins.toNat else 0) := by
      by_cases hc : (totSh == 0 && decide (ins > 0)) = true
      · simp only [hc, ↓reduceIte] at hDeadStep
        have ⟨_, hs5Eq, _, hNat, hFr⟩ := DoStep.memLoadAddStoreU64_ok (hSpan1.off_noWrap (by decide) (by decide)).2.1 hDeadStep
        exact ⟨by rw [hs5Eq]; rfl, hFr, by simp only [hc, ↓reduceIte]; exact hNat⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hDeadStep
        rcases hDeadStep with ⟨_, rfl⟩
        exact ⟨rfl, memEqOutside_refl _ _, by simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]⟩
    have ⟨hAddTotNW, hs6Eq, hAddTotR, hAddTotNat, hAddTotF⟩ := DoStep.memLoadAddStoreU64_ok (hSpan1.off_noWrap (by decide) (by decide)).2.1 hAddTot
    have ⟨hAddShNW, hs7Eq, hAddShR, _, hAddShF⟩ := DoStep.memLoadAddStoreU64_ok (hSpan2.off_noWrap (by decide) (by decide)).2.1 hAddSh
    have hSp7Eq : s7.stackSp = s1.stackSp := by
      rw [hs7Eq]; change s6.stackSp = _; rw [hs6Eq]; change s5.stackSp = _
      rw [hDead.1, hs4Eq]; change s3.stackSp = _; rw [hs3Eq]; change s2.stackSp = _; rw [hs2Eq]; rfl
    have hClkStep := getClockSlot_step curSlot s7 s8
      ⟨by rw [hSp7Eq]; have := hStCpi.1; have := hStM.1; rw [hSpInit] at this; omega,
       by rw [hSp7Eq]; have := hStCpi.2; have := hStM.2; rw [hSpInit] at this; omega⟩ hClk
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hAbv8 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s8.mem x = s7.mem x := fun x hx => hClkStep.2.1 x (by omega)
    -- Frame from `s1` to `sPost`
    have hPostOut012 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) 8 x →
        ¬ inSpan (rData + InsOff.shares) 8 x →
        ¬ inSpan (rData + InsOff.lastDepositBucket) 4 x →
        sPost.mem x = s1.mem x := fun x hx h1' h2' h3' h4' h5' h6' => by
      rw [k, mem_writeU32_outside _ _ x _ (by rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega) h6',
          hAbv8 x hx, hAddShF x h5', hAddTotF x h4', hDead.2.1 x h4', hAdd3F x h3', hAdd2F x h2', hAdd1F x h1']
    have hS1Ag0 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x → s1.mem x = s0.mem x := fun x hx =>
      (hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI0.1; omega)
        (fun hin => hDisjSlot h0 h4 (by omega) hnd0 hnd4 x (by rw [hOr0, hdSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
        (fun hin => hDisjSlot h0 h6 (by omega) hnd0 hnd6 x (by rw [hOr0, hdSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => hDisjSlot h0 h4 (by omega) hnd0 hnd4 x (by rw [hOr0, hdSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
        (fun hin => hDisjSlot h0 h6 (by omega) hnd0 hnd6 x (by rw [hOr0, hdSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))).trans
      (hSMSlotNe2 h0 (by omega) hnd0 x (by rw [hOr0, hdSz]; exact hx))
    have hS1Ag1 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x → s1.mem x = s0.mem x := fun x hx =>
      (hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI1.1; omega)
        (fun hin => hDisjSlot h1 h4 (by omega) hnd1 hnd4 x (by rw [hOr1, hmSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
        (fun hin => hDisjSlot h1 h6 (by omega) hnd1 hnd6 x (by rw [hOr1, hmSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => hDisjSlot h1 h4 (by omega) hnd1 hnd4 x (by rw [hOr1, hmSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
        (fun hin => hDisjSlot h1 h6 (by omega) hnd1 hnd6 x (by rw [hOr1, hmSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))).trans
      (hSMSlotNe2 h1 (by omega) hnd1 x (by rw [hOr1, hmSz]; exact hx))
    have hS1Ag2 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x → s1.mem x = sInit.mem x := fun x hx =>
      (hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI2.1; omega)
        (fun hin => hDisjSlot h2 h4 (by omega) hnd2 hnd4 x (by rw [hOr2, hrSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
        (fun hin => hDisjSlot h2 h6 (by omega) hnd2 hnd6 x (by rw [hOr2, hrSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => hDisjSlot h2 h4 (by omega) hnd2 hnd4 x (by rw [hOr2, hrSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
        (fun hin => hDisjSlot h2 h6 (by omega) hnd2 hnd6 x (by rw [hOr2, hrSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))).trans
      (hAbvM x (by unfold inSlotFull inSpanNat at hx; have := hI2.1; omega))
    let DirtyKeys : Pubkey → Prop := fun k =>
      k = (metas[0]'h0).key ∨ k = (metas[1]'h1).key ∨ k = (metas[2]'h2).key ∨ k = (metas[4]'h4).key ∨ k = (metas[6]'h6).key
    have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        (∀ (i : Nat) (hi : i < metas.length),
          ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
          DirtyKeys (metas[i]'hi).key →
          ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
              (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
        sPost.mem x = s0.mem x := fun x hx hNotD => by
      rw [hPostOut012 x hx
        (fun hin => hNotD 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hNotD 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hNotD 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hNotD 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hNotD 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
        (fun hin => hNotD 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))]
      rw [hFrCpi x hx
        (fun hin => hNotD 4 h4 hnd4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
        (fun hin => hNotD 6 h6 hnd6 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => hNotD 4 h4 hnd4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
        (fun hin => hNotD 6 h6 hnd6 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))]
      exact hSMOut2 x hx (fun hin => hNotD 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) (slot_data_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; omega) x hin))
    -- Exact pre/post reads on Dex (slot 0), Market (slot 1), Receipt (slot 2)
    have hOldV : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre := by
      rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
        (fun x hx => hS1Ag0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; omega))]
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 88 (by rw [hOr0, hdSz]; decide); rw [hOr0] at hR; exact hR
    have hOldI : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre := by
      rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
        (fun x hx => by
          rw [hAdd1F x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
          exact hS1Ag0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; omega))]
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 104 (by rw [hOr0, hdSz]; decide); rw [hOr0] at hR; exact hR
    have hOldC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre := by
      rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
        (fun x hx => by
          have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; omega
          rw [hPostOut012 x (by unfold inSlotFull inSpanNat at hIn0; have := hI0.1; omega)
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))]
          exact hS1Ag0 x hIn0)]
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 96 (by rw [hOr0, hdSz]; decide); rw [hOr0] at hR; exact hR
    have hOldIns : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre := by
      rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
        (fun x hx => by
          have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hx; omega
          rw [hAdd2F x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
              hAdd1F x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))]
          exact hS1Ag1 x hIn1)]
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 184 (by rw [hOr1, hmSz]; decide); rw [hOr1] at hR; exact hR
    have hOldTot4 : s4.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) = acctMktTotalInsShares mPre := by
      rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
        (fun x hx => by
          have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hx; omega
          rw [hAdd3F x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hx; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
              hAdd2F x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
              hAdd1F x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))]
          exact hS1Ag1 x hIn1)]
      exact hTotShPre
    have hOldSh6 : s6.readU64 (rData + InsOff.shares) = sInit.readU64 (rData + InsOff.shares) := by
      rw [readU64_eq_of_mem_agree (s2 := sInit) (by rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
        (fun x hx => by
          have hIn2 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hx; omega
          rw [hAddTotF x (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)),
              hDead.2.1 x (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)),
              hAdd3F x (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)),
              hAdd2F x (fun hin => hDisjSlot h2 h0 (by omega) hnd2 hnd0 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
              hAdd1F x (fun hin => hDisjSlot h2 h0 (by omega) hnd2 hnd0 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))]
          exact hS1Ag2 x hIn2)]
    have hPostV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre + amt := by
      rw [readU64_eq_of_mem_agree (s2 := s2) (by rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
        (fun x hx => by
          have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; omega
          rw [k, mem_writeU32_outside _ _ x _ (by rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
                (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
              hAbv8 x (by unfold inSlotFull inSpanNat at hIn0; have := hI0.1; omega),
              hAddShF x (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
              hAddTotF x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)),
              hDead.2.1 x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)),
              hAdd3F x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)),
              hAdd2F x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)])]
      rw [hAdd1R, hOldV]
    have hPostI : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre + amt := by
      rw [readU64_eq_of_mem_agree (s2 := s3) (by rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
        (fun x hx => by
          have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; omega
          rw [k, mem_writeU32_outside _ _ x _ (by rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
                (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
              hAbv8 x (by unfold inSlotFull inSpanNat at hIn0; have := hI0.1; omega),
              hAddShF x (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
              hAddTotF x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)),
              hDead.2.1 x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)),
              hAdd3F x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))])]
      rw [hAdd2R, hOldI]
    have hPostIns : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre + amt := by
      rw [readU64_eq_of_mem_agree (s2 := s4) (by rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
        (fun x hx => by
          have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hx; omega
          rw [k, mem_writeU32_outside _ _ x _ (by rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
                (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
              hAbv8 x (by unfold inSlotFull inSpanNat at hIn1; have := hI1.1; omega),
              hAddShF x (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
              hAddTotF x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hx; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
              hDead.2.1 x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hx; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)])]
      rw [hAdd3R, hOldIns]
    let newTotSh := s6.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares)
    have hPostTotSh : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) = newTotSh :=
      readU64_eq_of_mem_agree (s2 := s6) (by rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
        (fun x hx => by
          have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hx; omega
          rw [k, mem_writeU32_outside _ _ x _ (by rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
                (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
              hAbv8 x (by unfold inSlotFull inSpanNat at hIn1; have := hI1.1; omega),
              hAddShF x (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))])
    have hPostSh : sPost.readU64 (rData + InsOff.shares) = sInit.readU64 (rData + InsOff.shares) + minted := by
      rw [readU64_eq_of_mem_agree (s2 := s7) (by rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
        (fun x hx => by
          rw [k, mem_writeU32_outside _ _ x _ (by rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hx; rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)] at hin; have : (4 : UInt64).toNat = 4 := rfl; omega)]
          exact hAbv8 x (by unfold inSpanNat at hx; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hx; have := hI2.1; omega))]
      rw [hAddShR, hOldSh6]
    have hPost2AgInit : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x →
        ¬ inSpan (rData + InsOff.shares) 8 x → ¬ inSpan (rData + InsOff.lastDepositBucket) 4 x →
        sPost.mem x = sInit.mem x := fun x hx hNS hNB => by
      rw [hPostOut012 x (by unfold inSlotFull inSpanNat at hx; have := hI2.1; omega)
        (fun hin => hDisjSlot h2 h0 (by omega) hnd2 hnd0 x (by rw [hOr2, hrSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h2 h0 (by omega) hnd2 hnd0 x (by rw [hOr2, hrSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x (by rw [hOr2, hrSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x (by rw [hOr2, hrSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        hNS hNB]
      exact hS1Ag2 x hx
    obtain ⟨dPost, hdPost, hdPostLive, hdBF, hQM, hVP, hDPV, hDPC, hDPI, hDPR, hDPF, hdNM, hdNP, hdNI, hdNC⟩ :=
      dex_mut_4b_post df c metas signers ix sPost hB h0 hnd0 hW0 hdPre ⟨hdOwn, hdSz, hdMag⟩
        (fun x hx hIn0 hOut88 => by
          rw [hPostOut012 x hx
            (fun hin => hOut88 (by unfold inSpan at hin; unfold inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; rw [ptr_add 88 88 (by have := hI0.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
            (fun hin => hOut88 (by unfold inSpan at hin; unfold inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; rw [ptr_add 88 88 (by have := hI0.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))]
          exact hS1Ag0 x (by rw [hdSz] at hIn0; exact hIn0)) hPostV hOldC hPostI
    obtain ⟨mPost, hmPost, hmPostLive, hmBF, hmIns2, hmTot2, hmDef2, hmNB2, hmAdl2, hmVal2, hmND, hmNP, hmNI, hmNC⟩ :=
      mkt_ins_mut_post df c metas signers ix sPost hB h1 hnd1 hW1 hmPre ⟨hmOwn, hmSz, hmMag⟩
        (fun x hx hIn1 hOutIns hOutTot => by
          rw [hPostOut012 x hx
            (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
            (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
            hOutIns hOutTot
            (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
            (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))]
          exact hS1Ag1 x (by rw [hmSz] at hIn1; exact hIn1)) hPostIns hPostTotSh
    obtain ⟨rPost, hrPost, hrPostLive, hrOwn2, hrMkt2, hrSh2, hrND, hrNM, hrNP, hrNC⟩ :=
      ins_post_from_reads df c metas signers ix sPost hB h2 hnd2 hW2 hrPre hrOwn hrSz
        (ownKey := (metas[3]'h3).key) (mktKey := (metas[1]'h1).key)
        (fun x hx => by
          have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 40 40 (by have := hI2.2.1; omega)
          have hIn2 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x := by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega
          rw [hPost2AgInit x hIn2
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega)
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)] at hin; omega)]
          exact hOutInit x (fun hin => by unfold inSpanNat at hx hin; omega))
        (by rw [readU32_eq_of_mem_agree (s2 := sInit) (by rw [u64_add_0]; have := hI2.2.1; omega)
              (fun x hx => hPost2AgInit x (by unfold inSpanNat at hx; rw [u64_add_0] at hx; unfold inSlotFull inSpanNat; omega)
                (fun hin => by unfold inSpanNat at hx; rw [u64_add_0] at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega)
                (fun hin => by unfold inSpanNat at hx; rw [u64_add_0] at hx; unfold inSpan at hin; rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)] at hin; omega))]; exact hMagInit)
        (by rw [readPubkey_eq_of_mem_agree (s2 := sInit) (by rw [ptr_add InsOff.owner 16 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
              (fun x hx => hPost2AgInit x (by unfold inSpanNat at hx; rw [ptr_add InsOff.owner 16 (by have := hI2.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega)
                (fun hin => by unfold inSpanNat at hx; rw [ptr_add InsOff.owner 16 (by have := hI2.2.1; omega)] at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega)
                (fun hin => by unfold inSpanNat at hx; rw [ptr_add InsOff.owner 16 (by have := hI2.2.1; omega)] at hx; unfold inSpan at hin; rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)] at hin; have : (4 : UInt64).toNat = 4 := rfl; omega))]; exact hOwnInit)
        (by rw [readPubkey_eq_of_mem_agree (s2 := sInit) (by rw [ptr_add InsOff.market 48 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
              (fun x hx => hPost2AgInit x (by unfold inSpanNat at hx; rw [ptr_add InsOff.market 48 (by have := hI2.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega)
                (fun hin => by unfold inSpanNat at hx; rw [ptr_add InsOff.market 48 (by have := hI2.2.1; omega)] at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega)
                (fun hin => by unfold inSpanNat at hx; rw [ptr_add InsOff.market 48 (by have := hI2.2.1; omega)] at hx; unfold inSpan at hin; rw [ptr_add InsOff.lastDepositBucket 4 (by have := hI2.2.1; omega)] at hin; have : (4 : UInt64).toNat = 4 := rfl; omega))]; exact hMktInit)
        hPostSh
    have hSPL4 := spl_slot_nonperc df c metas signers ix sPost hB h4 hnd4 hOwn4 hDL4
      (fun x hx => by
        have hIn4 := slot_owner_in_full (progId := df.percProgId) hB h4 hnd4 x hx
        have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; have := hI4.1; rw [ptr_add 40 40 (by have := hI4.2.1; omega)] at hx; omega
        rw [hPostOut012 x hLo
          (fun hin => hDisjSlot h4 h0 (by omega) hnd4 hnd0 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          (fun hin => hDisjSlot h4 h0 (by omega) hnd4 hnd0 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          (fun hin => hDisjSlot h4 h1 (by omega) hnd4 hnd1 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
          (fun hin => hDisjSlot h4 h1 (by omega) hnd4 hnd1 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
          (fun hin => hDisjSlot h4 h2 (by omega) hnd4 hnd2 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
          (fun hin => hDisjSlot h4 h2 (by omega) hnd4 hnd2 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
          hFrCpi x hLo
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI4.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI4.2.1; omega)] at hin; omega)
            (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI4.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI4.2.1; omega)] at hin; omega)
            (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))]
        exact hSMSlotNe2 h4 (by omega) hnd4 x hIn4)
      (fun x hx => by
        have hIn4 := slot_dataLen_in_full (progId := df.percProgId) hB h4 hnd4 x hx
        have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; have := hI4.1; rw [ptr_add 80 80 (by have := hI4.2.1; omega)] at hx; omega
        rw [hPostOut012 x hLo
          (fun hin => hDisjSlot h4 h0 (by omega) hnd4 hnd0 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          (fun hin => hDisjSlot h4 h0 (by omega) hnd4 hnd0 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
          (fun hin => hDisjSlot h4 h1 (by omega) hnd4 hnd1 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
          (fun hin => hDisjSlot h4 h1 (by omega) hnd4 hnd1 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
          (fun hin => hDisjSlot h4 h2 (by omega) hnd4 hnd2 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
          (fun hin => hDisjSlot h4 h2 (by omega) hnd4 hnd2 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
          hFrCpi x hLo
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI4.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI4.2.1; omega)] at hin; omega)
            (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI4.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI4.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
            (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))]
        exact hSMSlotNe2 h4 (by omega) hnd4 x hIn4)
    have hSPL6Own : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + 40) 32 x → sPost.mem x = s0.mem x := fun x hx => by
      have hIn6 := slot_owner_in_full (progId := df.percProgId) hB h6 hnd6 x hx
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; have := hI6.1; rw [ptr_add 40 40 (by have := hI6.2.1; omega)] at hx; omega
      rw [hPostOut012 x hLo
        (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hDisjSlot h6 h2 (by omega) hnd6 hnd2 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
        (fun hin => hDisjSlot h6 h2 (by omega) hnd6 hnd2 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
        hFrCpi x hLo
          (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI6.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI6.2.1; omega)] at hin; omega)
          (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI6.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI6.2.1; omega)] at hin; omega)]
      exact hSMSlotNe2 h6 (by omega) hnd6 x hIn6
    have hSPL6DL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + 80) 8 x → sPost.mem x = s0.mem x := fun x hx => by
      have hIn6 := slot_dataLen_in_full (progId := df.percProgId) hB h6 hnd6 x hx
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; have := hI6.1; rw [ptr_add 80 80 (by have := hI6.2.1; omega)] at hx; omega
      rw [hPostOut012 x hLo
        (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hDisjSlot h6 h2 (by omega) hnd6 hnd2 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
        (fun hin => hDisjSlot h6 h2 (by omega) hnd6 hnd2 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
        hFrCpi x hLo
          (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI6.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI6.2.1; omega)] at hin; omega)
          (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI6.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI6.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
      exact hSMSlotNe2 h6 (by omega) hnd6 x hIn6
    have hSPL6 := spl_slot_nonperc df c metas signers ix sPost hB h6 hnd6 hOwn6 hDL6 hSPL6Own hSPL6DL
    have hrPreNonOthers : ¬ isLiveDexAcct df.percProgId rPre ∧ ¬ isLiveMktAcct df.percProgId rPre ∧
        ¬ isLivePflAcct df.percProgId rPre ∧ ¬ isClosedAcct df.percProgId rPre := by
      rcases hInitCase with ⟨hM0, _⟩ | ⟨hLI, _, _, _⟩
      · have hNL := not_live_of_magic0 df.percProgId hM0; exact ⟨hNL.1, hNL.2.1, hNL.2.2.1, hNL.2.2.2.2⟩
      · exact ⟨fun h => absurd (hLI.2.2.symm.trans h.2.2) (by decide),
               fun h => absurd (hLI.2.2.symm.trans h.2.2) (by decide),
               fun h => absurd (hLI.2.2.symm.trans h.2.2) (by decide),
               fun h => absurd (hLI.2.2.symm.trans h.2.2) (by decide)⟩
    have hVPostNat : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat + amt.toNat := by
      rw [hDPV, u64_add_toNat_noWrap (by rw [← hOldV]; exact hAdd1NW)]
    have hIPostNat : (acctDexTotalInsurance dPost).toNat = (acctDexTotalInsurance dPre).toNat + amt.toNat := by
      rw [hDPI, u64_add_toNat_noWrap (by rw [← hOldI]; exact hAdd2NW)]
    have hMInsPostNat : (acctMktInsurance mPost).toNat = (acctMktInsurance mPre).toNat + amt.toNat := by
      rw [hmIns2, u64_add_toNat_noWrap (by rw [← hOldIns]; exact hAdd3NW)]
    have hMTotPostNat : (acctMktTotalInsShares mPost).toNat =
        (acctMktTotalInsShares mPre).toNat + (if totSh == 0 && decide (ins > 0) then ins.toNat else 0) + minted.toNat := by
      rw [hmTot2]; change newTotSh.toNat = _; rw [hAddTotNat, hDead.2.2, hOldTot4]
    have hShPostNat : (acctInsShares rPost).toNat = (sInit.readU64 (rData + InsOff.shares)).toNat + minted.toNat := by
      rw [hrSh2, u64_add_toNat_noWrap (by rw [← hOldSh6]; exact hAddShNW)]
    have h4BPost : acctDexFourBuckets dPost = acctDexFourBuckets dPre + amt.toNat := by
      unfold acctDexFourBuckets; rw [hDPC, hIPostNat, hDPR, hDPF]; omega
    exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
      (dexConserved_of_inflow df c metas signers ix sPost DirtyKeys hB hMem
        hdPre hdPost hdPostLive hQM hVP hdVltKey hVPostNat h4BPost
        (fun k a1 hd hne0 h1' => by
          rcases hd with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hne0
          · rw [hmPre] at h1'; cases h1'; exact fun h => absurd (hmMag.symm.trans h.2.2) (by decide)
          · rw [hrPre] at h1'; cases h1'; exact hrPreNonOthers.1
          · exact (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).1
          · exact (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).1)
        (fun k a1 hd hne4 hne6 h1' => by
          rcases hd with rfl | rfl | rfl | rfl | rfl
          · rw [hdPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hdOwn.symm.trans hS.1)
          · rw [hmPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hmOwn.symm.trans hS.1)
          · rw [hrPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hrOwn.symm.trans hS.1)
          · exact absurd rfl hne4
          · exact absurd rfl hne6)
        (fun vA hv4 hvSpl4 hvOwn4 hvDel4 => by
          have hOr4 : c.acctOrEmpty (metas[4]'h4).key = vA := by unfold Chain.acctOrEmpty; rw [hv4]
          have hDel4SM : sM.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + 72) = 0 := by
            rw [readU32_eq_of_mem_agree (s2 := s0) (by rw [ptr_add 72 72 (by have := hI4.2.1; omega)]; have := hI4.2.1; omega)
              (fun x hx => hSMSlotNe2 h4 (by omega) hnd4 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 72 72 (by have := hI4.2.1; omega)] at hx; rw [hOr4, hvSpl4.2.1]; omega))]
            have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h4 hnd4 72 (by rw [hOr4, hvSpl4.2.1]; decide)
            rw [hOr4] at hR; exact hR.trans hvDel4
          have hOwn4SM : readPubkey sM (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + 32) = (metas[3]'h3).key := by
            have hK3M : accKey sM (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) = (metas[3]'h3).key := by
              unfold accKey
              exact (readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)]; have := hI3.2.1; omega)
                (fun x hx => hSMSlotNe2 h3 (by omega) hnd3 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)] at hx; omega))).trans hI3.2.2.2.1
            exact (hFrCpiDel0 hDel4SM).1.trans hK3M
          have hOwn4S0 : readPubkey s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + 32) = (metas[3]'h3).key :=
            (readPubkey_eq_of_mem_agree (s2 := sM) (by rw [ptr_add 32 32 (by have := hI4.2.1; omega)]; have := hI4.2.1; omega)
              (fun x hx => (hSMSlotNe2 h4 (by omega) hnd4 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 32 32 (by have := hI4.2.1; omega)] at hx; rw [hOr4, hvSpl4.2.1]; omega)).symm)).trans hOwn4SM
          have hR32 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h4 hnd4 32 (by rw [hOr4, hvSpl4.2.1]; decide)
          rw [hOr4] at hR32
          exact hVaultNotSig ((hvOwn4.symm.trans (hR32.symm.trans hOwn4S0)) ▸ hSig3Mem))
        (fun vA hv6 hvSpl6 hvDel6 => by
          have hOr6 : c.acctOrEmpty (metas[6]'h6).key = vA := by unfold Chain.acctOrEmpty; rw [hv6]
          have hR64_M : sM.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) + 64) = vA.splAmount := by
            rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add 64 64 (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
              (fun x hx => hSMSlotNe2 h6 (by omega) hnd6 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 64 64 (by have := hI6.2.1; omega)] at hx; rw [hOr6, hvSpl6.2.1]; omega))]
            have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h6 hnd6 64 (by rw [hOr6, hvSpl6.2.1]; decide)
            rw [hOr6, show UInt64.ofNat 64 = 64 from rfl] at hR; exact hR
          have hAmt6 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) + 64) = vA.splAmount + amt := by
            rw [readU64_eq_of_mem_agree (s2 := s1) (by rw [ptr_add 64 64 (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
              (fun x hx => by
                have hIn6 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (c.acctOrEmpty (metas[6]'h6).key).data.size x :=
                  slot_data_span_in_full (progId := df.percProgId) (off := 64) (w := 8) hB h6 hnd6 (by rw [hSz6]; decide) x
                    (by unfold inSpanNat at hx; unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; exact hx)
                exact hPostOut012 x (by unfold inSlotFull inSpanNat at hIn6; have := hI6.1; omega)
                  (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                  (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                  (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
                  (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
                  (fun hin => hDisjSlot h6 h2 (by omega) hnd6 hnd2 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
                  (fun hin => hDisjSlot h6 h2 (by omega) hnd6 hnd2 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)))]
            rw [hDstAmt1, hR64_M]
          obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ :=
            spl_slot_post_v1 df c metas signers ix sPost hB h6 hnd6 hWrt6 hv6 hvSpl6 hvDel6 hSPL6Own hSPL6DL
              (fun x hx hNot64 => by
                have hIn6 := slot_data_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; omega) x hx
                have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; have := hI6.1; omega
                rw [hPostOut012 x hLo
                  (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                  (fun hin => hDisjSlot h6 h0 (by omega) hnd6 hnd0 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
                  (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
                  (fun hin => hDisjSlot h6 h1 (by omega) hnd6 hnd1 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
                  (fun hin => hDisjSlot h6 h2 (by omega) hnd6 hnd2 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
                  (fun hin => hDisjSlot h6 h2 (by omega) hnd6 hnd2 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)),
                  hFrCpi x hLo
                    (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
                    hNot64
                    (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
                    (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI6.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
                exact hSMSlotNe2 h6 (by omega) hnd6 x hIn6)
              hAmt6
          exact ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2,
            by rw [hvAmt2, u64_add_toNat_noWrap (by rw [← hR64_M]; exact hDstNWM)]⟩))
      (fun hAll mKey => by
        by_cases hEq1 : mKey = (metas[1]'h1).key
        · subst hEq1
          exact SharePool.receiptPoolBounded_of_mint (delta := minted.toNat) (hAll (metas[1]'h1).key)
            hmPre ⟨hmOwn, hmSz, hmMag⟩ hmPost (Or.inl hmPostLive)
            (by omega) hrPost
            (hInitCase.elim
              (fun ⟨_, hSh0⟩ => Or.inr (by rw [hShPostNat, hSh0]; change 0 + minted.toNat ≤ minted.toNat; omega))
              (fun ⟨hLI, _, hMk1, hShE⟩ => Or.inl ⟨rPre, hrPre, ⟨hLI, hMk1⟩, by rw [hShPostNat, hShE]; exact Nat.le_refl _⟩))
            (fun rKey r2 hNe2 hr2 hRec =>
              commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
                (fun hd => by
                  rcases hd with rfl | rfl | rfl | rfl | rfl
                  · rw [hdPost] at hr2; cases hr2; exact hdNI hRec.1
                  · rw [hmPost] at hr2; cases hr2; exact hmNI hRec.1
                  · exact hNe2 rfl
                  · exact (not_perc_of_splOwner df (hSPL4.2 r2 hr2).1).2.2.2.1 hRec.1
                  · exact (not_perc_of_splOwner df (hSPL6.2 r2 hr2).1).2.2.2.1 hRec.1)
                hr2 (by rw [hRec.1.2.1]; decide))
        · exact receiptPoolBounded_of_pool_shares_mono (hAll mKey)
            (fun rKey r2 hr2 hRec =>
              commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
                (fun hd => by
                  rcases hd with rfl | rfl | rfl | rfl | rfl
                  · rw [hdPost] at hr2; cases hr2; exact hdNI hRec.1
                  · rw [hmPost] at hr2; cases hr2; exact hmNI hRec.1
                  · rw [hrPost] at hr2; cases hr2; exact hEq1 (hRec.2.symm.trans hrMkt2)
                  · exact (not_perc_of_splOwner df (hSPL4.2 r2 hr2).1).2.2.2.1 hRec.1
                  · exact (not_perc_of_splOwner df (hSPL6.2 r2 hr2).1).2.2.2.1 hRec.1)
                hr2 (by rw [hRec.1.2.1]; decide))
            (fun m2 hm2 hLiveM2 =>
              ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
                (fun hd => by
                  rcases hd with rfl | rfl | rfl | rfl | rfl
                  · rw [hdPost] at hm2; cases hm2; exact hdNM hLiveM2
                  · exact hEq1 rfl
                  · rw [hrPost] at hm2; cases hm2; exact hrNM hLiveM2
                  · exact (not_perc_of_splOwner df (hSPL4.2 m2 hm2).1).2.1 hLiveM2
                  · exact (not_perc_of_splOwner df (hSPL6.2 m2 hm2).1).2.1 hLiveM2)
                hm2 (by rw [hLiveM2.2.1]; decide), hLiveM2, Nat.le_refl _⟩)
            (fun m1 hm1 hLC1 =>
              ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
                (fun hd => by
                  rcases hd with rfl | rfl | rfl | rfl | rfl
                  · rw [hdPre] at hm1; cases hm1; exact hLC1.elim (fun h => absurd (hdMag.symm.trans h.2.2) (by decide)) (fun h => absurd (hdMag.symm.trans h.2.2) (by decide))
                  · exact hEq1 rfl
                  · rw [hrPre] at hm1; cases hm1; exact hLC1.elim hrPreNonOthers.2.1 hrPreNonOthers.2.2.2
                  · exact hLC1.elim (not_perc_of_splOwner df (hSPL4.1 m1 hm1).1).2.1 (not_perc_of_splOwner df (hSPL4.1 m1 hm1).1).2.2.2.2
                  · exact hLC1.elim (not_perc_of_splOwner df (hSPL6.1 m1 hm1).1).2.1 (not_perc_of_splOwner df (hSPL6.1 m1 hm1).1).2.2.2.2)
                hm1, hLC1⟩))
      (fun hd a1 a2 h1' h2' hL1 => by
        rcases hd with h | h | h | h | h
        · rw [h, hdPre] at h1'; cases h1'; rw [h, hdPost] at h2'; cases h2'; exact ⟨hdPostLive, hdBF⟩
        · rw [h, hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
        · rw [h, hrPre] at h1'; cases h1'; exact absurd hL1 hrPreNonOthers.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 (h ▸ h1')).1).1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 (h ▸ h1')).1).1)
      (fun mKey a1 a2 hd h1' h2' hL1 _ => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmBF
        · rw [hrPre] at h1'; cases h1'; exact absurd hL1 hrPreNonOthers.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
      (fun k a1 hd h1' hC1 => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hC1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hC1.2.2) (by decide)
        · rw [hrPre] at h1'; cases h1'; exact absurd hC1 hrPreNonOthers.2.2.2
        · exact absurd hC1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.2.2
        · exact absurd hC1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.2.2)
      (fun pKey a1 hd h1' hL1 _ => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
        · rw [hrPre] at h1'; cases h1'; exact absurd hL1 hrPreNonOthers.2.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.1)
      (fun rKey a1 hd h1' hL1 hNotSig => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
        · rw [hrPre] at h1'; cases h1'
          rcases hInitCase with ⟨hM0, _⟩ | ⟨_, hOwn3, _, _⟩
          · exact absurd (hM0.symm.trans hL1.2.2) (by decide)
          · exact absurd (hOwn3 ▸ hSig3Mem) hNotSig
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.2.1)
      (fun mKey a1 a2 hd _ h1' h2' hL1 _ _ hTotPos => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'
          rcases hMintVal with ⟨hT0, _⟩ | ⟨hTPos, hIPos, hMEq⟩
          · rw [hTotShPre] at hT0; rw [hT0] at hTotPos; exact absurd hTotPos (by decide)
          · have hTNe0 : (totSh == 0) = false := by
              cases hb : (totSh == 0) with
              | false => rfl
              | true => exfalso; have := beq_iff_eq.mp hb; rw [this] at hTPos; exact Nat.lt_irrefl 0 hTPos
            rw [hMInsPostNat, hMTotPostNat, hTNe0, Bool.false_and, show (if false = true then ins.toNat else 0) = 0 from rfl, Nat.add_zero, hMEq, hTotShPre, hInsPre]
            exact SharePool.mint_nav_monotone amt.toNat (acctMktTotalInsShares mPre).toNat (acctMktInsurance mPre).toNat hTotPos (hInsPre ▸ hIPos)
        · rw [hrPre] at h1'; cases h1'; exact absurd hL1 hrPreNonOthers.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
      (fun mKey a1 a2 hd h1' h2' hNB1 _ hL2 => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPost] at h2'; cases h2'; exact absurd hL2 hdNM
        · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmNB2 hNB1 hL2
        · rw [hrPost] at h2'; cases h2'; exact absurd hL2 hrNM
        · exact absurd hL2 (not_perc_of_splOwner df (hSPL4.2 a2 h2').1).2.1
        · exact absurd hL2 (not_perc_of_splOwner df (hSPL6.2 a2 h2').1).2.1)
      (fun mKey a1 a2 hd h1' h2' _ hAdl1 hL2 => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPost] at h2'; cases h2'; exact absurd hL2 hdNM
        · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmAdl2 hAdl1 hL2
        · rw [hrPost] at h2'; cases h2'; exact absurd hL2 hrNM
        · exact absurd hL2 (not_perc_of_splOwner df (hSPL4.2 a2 h2').1).2.1
        · exact absurd hL2 (not_perc_of_splOwner df (hSPL6.2 a2 h2').1).2.1)
      (fun mKey a1 a2 hd h1' h2' hL1 _ _ => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmVal2
        · rw [hrPre] at h1'; cases h1'; exact absurd hL1 hrPreNonOthers.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
      (fun _ _ hd hAct => by
        rcases hAct with ⟨a1, h1', hL1, _, _⟩
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
        · rw [hrPre] at h1'; cases h1'; exact absurd hL1 hrPreNonOthers.2.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.1)
      (fun m a1 hd h1' hL1 => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ hD => hmDef2.trans hD⟩
        · rw [hrPre] at h1'; cases h1'; exact absurd hL1 hrPreNonOthers.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
      (fun m a2 hd hNone h2' => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPost] at h2'; cases h2'; exact hdNM
        · rw [hmPre] at hNone; cases hNone
        · rw [hrPost] at h2'; cases h2'; exact hrNM
        · exact (not_perc_of_splOwner df (hSPL4.2 a2 h2').1).2.1
        · exact (not_perc_of_splOwner df (hSPL6.2 a2 h2').1).2.1)

/-! #### 4.4 Op 9 (`WithdrawInsurance`) — Compiled `ChainStepSummary` -/

private theorem op9_zero_payout_branch
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length) (h3 : 3 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hW1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hW2 : metaIsWritable metas (metas[2]'h2).key = true)
    {mPre rPre : ChainAcct}
    (hmPre : c.accts (metas[1]'h1).key = some mPre) (hmOwn : mPre.owner = df.percProgId)
    (hmSz : mPre.data.size = 360) (hmMag : acctMagic mPre = MAGIC_MARKET)
    (hrPre : c.accts (metas[2]'h2).key = some rPre) (hrOwn : rPre.owner = df.percProgId)
    (hrSz : rPre.data.size = 88) (hrMag : acctMagic rPre = MAGIC_INSURANCE)
    (hrOwnKey : acctInsOwner rPre = (metas[3]'h3).key)
    (hrMktKey : acctInsMarket rPre = (metas[1]'h1).key)
    (hSig3Mem : (metas[3]'h3).key ∈ signers)
    (burnSh : UInt64)
    (hBurnLeCur : burnSh.toNat ≤ (acctInsShares rPre).toNat)
    (hBurnLeTot : burnSh.toNat ≤ (acctMktTotalInsShares mPre).toNat)
    (hS2Out12 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hPostTot : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) = acctMktTotalInsShares mPre - burnSh)
    (hPostSh : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) = acctInsShares rPre - burnSh) :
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
  let s0 := serializeTx c metas signers ix df.percProgId
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = rPre := by unfold Chain.acctOrEmpty; rw [hrPre]
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hPD2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
  have hDisjSlot : ∀ {a b : Nat} (ha : a < metas.length) (hb : b < metas.length), a ≠ b →
      ((txAccSpecs c metas signers)[a]'(by rw [txAccSpecs_length]; exact ha)).isDup = false →
      ((txAccSpecs c metas signers)[b]'(by rw [txAccSpecs_length]; exact hb)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) (c.acctOrEmpty (metas[a]'ha).key).data.size x →
           inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b) (c.acctOrEmpty (metas[b]'hb).key).data.size x → False :=
    fun ha hb hab hnda hndb x hxa hxb => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB ha hb hab hnda hndb hxb hxa
  have hInsPre : s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre := by
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 184 (by rw [hOr1, hmSz]; decide); rw [hOr1] at hR; exact hR
  let DirtyKeys : Pubkey → Prop := fun k => k = (metas[1]'h1).key ∨ k = (metas[2]'h2).key
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = s0.mem x := fun x hx hNotD =>
    hS2Out12 x hx
      (fun hin => hNotD 2 h2 hnd2 (Or.inr rfl) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
      (fun hin => hNotD 1 h1 hnd1 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
  have hPostIns : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
      (fun x hx => by
        have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hx; omega
        exact hS2Out12 x (by unfold inSlotFull inSpanNat at hIn1; have := hI1.1; omega)
          (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hx; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    exact hInsPre
  obtain ⟨mPost, hmPost, hmPostLive, hmBF, hmIns2, hmTot2, hmDef2, hmNB2, hmAdl2, hmVal2, hmND, hmNP, hmNI, hmNC⟩ :=
    mkt_ins_mut_post df c metas signers ix sPost hB h1 hnd1 hW1 hmPre ⟨hmOwn, hmSz, hmMag⟩
      (fun x hx hIn1 _ hOutTot =>
        hS2Out12 x hx (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)) hOutTot)
      hPostIns hPostTot
  have hPost2OutSh : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) 8 x →
      sPost.mem x = s0.mem x := fun x hIn2 hNS =>
    hS2Out12 x (by unfold inSlotFull inSpanNat at hIn2; have := hI2.1; omega) hNS
      (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
  obtain ⟨rPost, hrPost, hrPostLive, hrOwn2, hrMkt2, hrSh2, hrND, hrNM, hrNP, hrNC⟩ :=
    ins_post_from_reads df c metas signers ix sPost hB h2 hnd2 hW2 hrPre hrOwn hrSz
      (ownKey := (metas[3]'h3).key) (mktKey := (metas[1]'h1).key)
      (fun x hx => hPost2OutSh x (by unfold inSpanNat at hx; rw [ptr_add 40 40 (by have := hI2.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega)
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI2.2.1; omega)] at hx; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega))
      (by rw [readU32_eq_of_mem_agree (s2 := s0) (by rw [u64_add_0]; have := hI2.2.1; omega)
            (fun x hx => hPost2OutSh x (by unfold inSpanNat at hx; rw [u64_add_0] at hx; unfold inSlotFull inSpanNat; omega)
              (fun hin => by unfold inSpanNat at hx; rw [u64_add_0] at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega))]
          have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h2 hnd2 0 (by rw [hOr2, hrSz]; decide)
          rw [hOr2, show UInt64.ofNat 0 = 0 from rfl] at hR; exact hR.trans hrMag)
      (by rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [ptr_add InsOff.owner 16 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
            (fun x hx => hPost2OutSh x (by unfold inSpanNat at hx; rw [ptr_add InsOff.owner 16 (by have := hI2.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega)
              (fun hin => by unfold inSpanNat at hx; rw [ptr_add InsOff.owner 16 (by have := hI2.2.1; omega)] at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega))]
          have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 16 (by rw [hOr2, hrSz]; decide)
          rw [hOr2] at hR; exact hR.trans hrOwnKey)
      (by rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [ptr_add InsOff.market 48 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
            (fun x hx => hPost2OutSh x (by unfold inSpanNat at hx; rw [ptr_add InsOff.market 48 (by have := hI2.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega)
              (fun hin => by unfold inSpanNat at hx; rw [ptr_add InsOff.market 48 (by have := hI2.2.1; omega)] at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega))]
          have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 48 (by rw [hOr2, hrSz]; decide)
          rw [hOr2] at hR; exact hR.trans hrMktKey)
      hPostSh
  have hMTotPostNat : (acctMktTotalInsShares mPost).toNat = (acctMktTotalInsShares mPre).toNat - burnSh.toNat := by
    rw [hmTot2, u64_sub_toNat_noWrap hBurnLeTot]
  have hShPostNat : (acctInsShares rPost).toNat + burnSh.toNat = (acctInsShares rPre).toNat := by
    rw [hrSh2, u64_sub_toNat_noWrap hBurnLeCur]; omega
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (fun hCons => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdL, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hvLe⟩
      exact ⟨hVT, dA, vA,
        commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
          (fun hd => hd.elim
            (fun h => by rw [h, hmPre] at hdA; cases hdA; exact absurd (hmMag.symm.trans hdL.2.2) (by decide))
            (fun h => by rw [h, hrPre] at hdA; cases hdA; exact absurd (hrMag.symm.trans hdL.2.2) (by decide))) hdA,
        hdL, hQM, hVP, h4B,
        commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
          (fun hd => hd.elim
            (fun h => by rw [h, hmPre] at hvA; cases hvA; exact df.percProgNeSpl (hmOwn.symm.trans hvSpl.1))
            (fun h => by rw [h, hrPre] at hvA; cases hvA; exact df.percProgNeSpl (hrOwn.symm.trans hvSpl.1))) hvA,
        hvSpl, hvM, hvO, hvD, hvLe⟩)
    (fun hAll mKey => by
      by_cases hEq1 : mKey = (metas[1]'h1).key
      · subst hEq1
        exact SharePool.receiptPoolBounded_of_burn (hAll (metas[1]'h1).key)
          hmPre ⟨hmOwn, hmSz, hmMag⟩ hmPost (Or.inl hmPostLive)
          hrPre ⟨⟨hrOwn, hrSz, hrMag⟩, hrMktKey⟩ hBurnLeCur
          (by rw [hMTotPostNat]; exact Nat.le_refl _)
          (fun r2 hr2 _ => by rw [hrPost] at hr2; cases hr2; omega)
          (fun rKey r2 hNe2 hr2 hRec =>
            commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
              (fun hd => hd.elim (fun h => by rw [h, hmPost] at hr2; cases hr2; exact hmNI hRec.1) (fun h => hNe2 h))
              hr2 (by rw [hRec.1.2.1]; decide))
      · exact receiptPoolBounded_of_pool_shares_mono (hAll mKey)
          (fun rKey r2 hr2 hRec =>
            commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
              (fun hd => hd.elim (fun h => by rw [h, hmPost] at hr2; cases hr2; exact hmNI hRec.1) (fun h => by rw [h, hrPost] at hr2; cases hr2; exact hEq1 (hRec.2.symm.trans hrMkt2)))
              hr2 (by rw [hRec.1.2.1]; decide))
          (fun m2 hm2 hLiveM2 =>
            ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
              (fun hd => hd.elim (fun h => hEq1 h) (fun h => by rw [h, hrPost] at hm2; cases hm2; exact hrNM hLiveM2))
              hm2 (by rw [hLiveM2.2.1]; decide), hLiveM2, Nat.le_refl _⟩)
          (fun m1 hm1 hLC1 =>
            ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
              (fun hd => hd.elim (fun h => hEq1 h) (fun h => by rw [h, hrPre] at hm1; cases hm1; exact hLC1.elim (fun h' => absurd (hrMag.symm.trans h'.2.2) (by decide)) (fun h' => absurd (hrMag.symm.trans h'.2.2) (by decide))))
              hm1, hLC1⟩))
    (fun hd a1 _ h1' _ hL1 => by
      rcases hd with h | h
      · rw [h, hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
      · rw [h, hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide))
    (fun mKey a1 a2 hd h1' h2' hL1 _ => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmBF
      · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide))
    (fun k a1 hd h1' hC1 => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hC1.2.2) (by decide)
      · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hC1.2.2) (by decide))
    (fun pKey a1 hd h1' hL1 _ => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
      · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide))
    (fun rKey a1 hd h1' hL1 hNotSig => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
      · rw [hrPre] at h1'; cases h1'; exact absurd (hrOwnKey ▸ hSig3Mem) hNotSig)
    (fun mKey a1 a2 hd _ h1' h2' hL1 _ _ _ => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'
        rw [hmIns2, hMTotPostNat]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide))
    (fun mKey a1 a2 hd h1' h2' hNB1 _ hL2 => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmNB2 hNB1 hL2
      · rw [hrPost] at h2'; cases h2'; exact absurd hL2 hrNM)
    (fun mKey a1 a2 hd h1' h2' _ hAdl1 hL2 => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmAdl2 hAdl1 hL2
      · rw [hrPost] at h2'; cases h2'; exact absurd hL2 hrNM)
    (fun mKey a1 a2 hd h1' h2' hL1 _ _ => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmVal2
      · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide))
    (fun _ _ hd hAct => by
      rcases hAct with ⟨a1, h1', hL1, _, _⟩
      rcases hd with rfl | rfl
      · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
      · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide))
    (fun m a1 hd h1' hL1 => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1'; cases h1'; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ hD => hmDef2.trans hD⟩
      · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide))
    (fun m a2 hd hNone h2' => by
      rcases hd with rfl | rfl
      · rw [hmPre] at hNone; cases hNone
      · rw [hrPost] at h2'; cases h2'; exact hrNM)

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
  let s0 := serializeTx c metas signers ix df.percProgId
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleWithdrawInsurance at hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ixV, progId⟩, sP, hParse, k⟩
  obtain ⟨rfl, hLen8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6, hnd7⟩ := hv.parseStrict8_ok hParse
  have hMLen : 8 ≤ metas.length := by rw [txAccSpecs_length] at hLen8; exact hLen8
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h6 : 6 < metas.length := by omega
  have h7 : 7 < metas.length := by omega
  have ⟨_, k⟩ := bind_require_ok k
  rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, hSig3, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt0, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt2, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk2, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hDexEq, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hOwnEq, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hMktEq, k⟩
  have k := bind_loadU64_ok k; have k := bind_loadU64_ok k
  have ⟨_, k⟩ := bind_require_ok k
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, hNe46, k⟩
  have k := bind_loadU64_ok k
  have k := bind_loadU8_ok k
  have ⟨_, k⟩ := bind_require_ok k
  have k := bind_loadU64_ok k; have k := bind_loadU64_ok k
  have k := bind_loadU64_ok k; have k := bind_loadU64_ok k
  -- Cooldown check (`if !isEmpty then ...`) is pure on account memory
  have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
  have hCpi0 : s0.cpiHandler = defaultCpiHandler := rfl
  have hStHiGe : 800 ≤ STACK_MEM_HI.toNat := by decide
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hCoolEx : ∃ sCool, AccMemUnchanged s0 sCool ∧ StackStep s0 sCool 40 ∧
      sCool.cpiHandler = defaultCpiHandler ∧ sCool.callerProgramId = pubkeyToBytes df.percProgId ∧
      (do let burnShares ← loadU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) 1
          SolanaM.require (decide (burnShares > 0)) PErr.invalidParams
          let curSh ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.shares
          let totSh ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.totalInsShares
          SolanaM.require (decide (curSh ≤ totSh)) PErr.nonzeroState
          SolanaM.require (decide (curSh ≥ burnShares)) PErr.insufficientFunds
          let payout ← Math.mulDiv64 burnShares
            (s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance)) totSh
          storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.shares (curSh - burnShares)
          Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.totalInsShares burnShares
          if payout > 0 then do
            Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.insurance payout
            Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.totalInsurance payout
            Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBalance payout
            let dec ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.decimals
            let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBump
            CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
              (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
              payout dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump
          else pure ()) sCool = .ok () sPost := by
    by_cases hc : (!((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.oiLong) == 0 &&
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.oiShort) == 0 &&
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.rawBasisLong) == 0 &&
        (serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.rawBasisShort) == 0)) = true
    · simp only [hc, ↓reduceIte] at k
      have k := bind_loadU64_ok k; have k := bind_loadU64_ok k
      have ⟨_, k⟩ := bind_require_ok k
      rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨curSlot, sClk, hClk, k⟩
      have k := bind_loadU32_ok k
      have ⟨_, k⟩ := bind_require_ok k
      have hCS := getClockSlot_step curSlot s0 sClk ⟨by rw [hSp0]; omega, by rw [hSp0]; exact Nat.le_refl _⟩ hClk
      have hCM := getClockSlot_meta hClk
      exact ⟨sClk, hCS.2.1, hCS.2.2, hCM.1.trans hCpi0, hCM.2, k⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at k
      exact ⟨s0, AccMemUnchanged.refl s0, StackStep.refl s0 40, hCpi0, rfl, k⟩
  rcases hCoolEx with ⟨sCool, hCoolMem, hCoolSt, hCoolCpi, hCoolCaller, k⟩
  have hCool : AccMemUnchanged s0 sCool ∧ StackStep s0 sCool 40 ∧
      sCool.cpiHandler = defaultCpiHandler ∧ sCool.callerProgramId = pubkeyToBytes df.percProgId :=
    ⟨hCoolMem, hCoolSt, hCoolCpi, hCoolCaller⟩
  have hAbvCool : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sCool.mem x = s0.mem x := fun x hx => hCool.1 x (by omega)
  -- Burn shares & payout `mulDiv64`
  have k := bind_loadU64_ok k
  have ⟨_, k⟩ := bind_require_ok k
  have k := bind_loadU64_ok k
  have k := bind_loadU64_ok k
  have ⟨hCurLeTotB, k⟩ := bind_require_ok k
  have ⟨hBurnLeCurB, k⟩ := bind_require_ok k
  rw [bind_ok_iff] at k; rcases k with ⟨payout, sDiv, hMul, k⟩
  have hDivRoom : StackRoom sCool 8 := ⟨by have := hCool.2.1.1; rw [hSp0] at this; omega, by have := hCool.2.1.2; rw [hSp0] at this; exact this⟩
  have hDivFull := MathSpecs.mulDiv64_full_spec _ _ _ payout sCool sDiv hDivRoom hMul
  have hDivMeta := MathSpecs.mulDiv64_preservesMeta _ _ _ sCool payout sDiv hMul
  have hAbvDiv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sDiv.mem x = s0.mem x := fun x hx =>
    (hDivFull.2.2.2.2.2.2.1 x (UInt64.le_iff_toNat_le.mpr hx)).trans (hAbvCool x hx)
  have hDivMeta' : sDiv.cpiHandler = defaultCpiHandler ∧ sDiv.callerProgramId = pubkeyToBytes df.percProgId ∧
      StackStep s0 sDiv 48 :=
    ⟨hDivMeta.2.2.2.2.2.2.2.trans hCool.2.2.1, hDivMeta.2.2.2.2.2.2.1.trans hCool.2.2.2,
     by have h := hCool.2.1.trans hDivFull.2.2.2.2.1; exact ⟨by have := h.1; omega, h.2⟩⟩
  -- Receipt & Market share debits (`sDiv → s1 → s2`)
  rw [bind_ok_iff] at k; rcases k with ⟨_, s1, hSt1, k⟩; rw [storeU64_ok_iff] at hSt1
  rw [bind_ok_iff] at k; rcases k with ⟨_, s2, hSubTot, k⟩
  -- Slot metadata & pre-state checked accounts
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_live4 hB h0 hnd0 (by decide) hChk0
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag⟩ := slot_checked_live4 hB h1 hnd1 (by decide) hChk1
  obtain ⟨rPre, hrPre, hrOwn, hrSz, hrMag⟩ := slot_checked_live4 hB h2 hnd2 (by decide) hChk2
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = rPre := by unfold Chain.acctOrEmpty; rw [hrPre]
  have hW0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrt0).1
  have hW1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff _ _ _).mp hWrt1).1
  have hW2 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff _ _ _).mp hWrt2).1
  have hSig3Mem : (metas[3]'h3).key ∈ signers := hI3.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff _ _ _).mp hSig3).1
  have hVM' := (prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hVM
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSpan0 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hSpan1 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz])
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hPD2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := hI2.2.1; omega)
  have hPD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (by have := hI4.2.1; omega)
  have hPD6 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (by have := hI6.2.1; omega)
  have hDisjSlot : ∀ {a b : Nat} (ha : a < metas.length) (hb : b < metas.length), a ≠ b →
      ((txAccSpecs c metas signers)[a]'(by rw [txAccSpecs_length]; exact ha)).isDup = false →
      ((txAccSpecs c metas signers)[b]'(by rw [txAccSpecs_length]; exact hb)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) a) (c.acctOrEmpty (metas[a]'ha).key).data.size x →
           inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) b) (c.acctOrEmpty (metas[b]'hb).key).data.size x → False :=
    fun ha hb hab hnda hndb x hxa hxb => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB ha hb hab hnda hndb hxb hxa
  have hdVltKey : acctDexVaultPda dPre = (metas[6]'h6).key := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0 40 (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hR; exact hR.symm.trans (hVM'.2.2.2.2.2.1.symm.trans hI6.2.2.2.1)
  have hrOwnKey : acctInsOwner rPre = (metas[3]'h3).key := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 16 (by rw [hOr2, hrSz]; decide)
    rw [hOr2] at hR; exact hR.symm.trans (((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwnEq).1.symm.trans hI3.2.2.2.1)
  have hrMktKey : acctInsMarket rPre = (metas[1]'h1).key := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 48 (by rw [hOr2, hrSz]; decide)
    rw [hOr2] at hR; exact hR.symm.trans (((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hMktEq).1.symm.trans hI1.2.2.2.1)
  -- Connect `sCool` / `s0` reads to `mPre` and `rPre`
  let burnSh := sCool.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1)
  have hInsPre : s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre := by
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 184 (by rw [hOr1, hmSz]; decide); rw [hOr1] at hR; exact hR
  have hCurShCool : sCool.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) = acctInsShares rPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
      (fun x hx => hAbvCool x (by unfold inSpanNat at hx; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hx; have := hI2.1; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2 80 (by rw [hOr2, hrSz]; decide); rw [hOr2] at hR; exact hR
  have hTotShCool : sCool.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) = acctMktTotalInsShares mPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
      (fun x hx => hAbvCool x (by unfold inSpanNat at hx; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hx; have := hI1.1; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 200 (by rw [hOr1, hmSz]; decide); rw [hOr1] at hR; exact hR
  have hBurnLeCur : burnSh.toNat ≤ (acctInsShares rPre).toNat := by
    have h1' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBurnLeCurB); rw [hCurShCool] at h1'; exact h1'
  have hCurLeTot : (acctInsShares rPre).toNat ≤ (acctMktTotalInsShares mPre).toNat := by
    have h1' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hCurLeTotB); rw [hCurShCool, hTotShCool] at h1'; exact h1'
  have hTotPos : 0 < (acctMktTotalInsShares mPre).toNat := by have := hDivFull.1; rw [hTotShCool] at this; exact this
  have hPayoutEq : payout.toNat = SharePool.redemptionOf burnSh.toNat (acctMktTotalInsShares mPre).toNat (acctMktInsurance mPre).toNat := by
    have := hDivFull.2.1; rw [hInsPre, hTotShCool] at this; exact this
  have ⟨hSubTotLe, hs2Eq, hSubTotR, _, hSubTotF⟩ := DoStep.memLoadSubStoreU64_ok (hSpan1.off_noWrap (by decide) (by decide)).2.1 hSubTot
  have hOldTot1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) = acctMktTotalInsShares mPre := by
    rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
      (fun x hx => by
        have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
          unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hx; omega
        rw [hSt1, mem_writeU64_outside_span _ _ x _ (by rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
          (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))]
        exact hAbvDiv x (by unfold inSlotFull inSpanNat at hIn1; have := hI1.1; omega))]
    have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 200 (by rw [hOr1, hmSz]; decide); rw [hOr1] at hR; exact hR
  have hS2Out12 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) 8 x →
      s2.mem x = s0.mem x := fun x hx hNS hNT => by
    rw [hSubTotF x hNT, hSt1, mem_writeU64_outside_span _ _ x _ (by rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega) hNS]
    exact hAbvDiv x hx
  have hS2Meta : s2.stackSp = sDiv.stackSp ∧ s2.cpiHandler = defaultCpiHandler ∧ s2.callerProgramId = pubkeyToBytes df.percProgId :=
    ⟨by rw [hs2Eq, hSt1]; rfl, by rw [hs2Eq, hSt1]; exact hDivMeta'.1, by rw [hs2Eq, hSt1]; exact hDivMeta'.2.1⟩
  by_cases hPayPos : payout > 0
  · -- Branch A: Positive payout (`payout > 0`), debits `m.insurance`, `d.totalInsurance`, `d.vaultBalance` + signed SPL transfer
    simp only [hPayPos, ↓reduceIte] at k
    rw [bind_ok_iff] at k; rcases k with ⟨_, s3, hSubIns, k⟩
    rw [bind_ok_iff] at k; rcases k with ⟨_, s4, hSubDI, k⟩
    rw [bind_ok_iff] at k; rcases k with ⟨_, s5, hSubDV, k⟩
    have k := bind_loadU8_ok k
    have k := bind_loadU8_ok k
    have ⟨hSubInsLe, hs3Eq, hSubInsR, _, hSubInsF⟩ := DoStep.memLoadSubStoreU64_ok (hSpan1.off_noWrap (by decide) (by decide)).2.1 hSubIns
    have ⟨hSubDILe, hs4Eq, hSubDIR, _, hSubDIF⟩ := DoStep.memLoadSubStoreU64_ok (hSpan0.off_noWrap (by decide) (by decide)).2.1 hSubDI
    have ⟨hSubDVLe, hs5Eq, hSubDVR, _, hSubDVF⟩ := DoStep.memLoadSubStoreU64_ok (hSpan0.off_noWrap (by decide) (by decide)).2.1 hSubDV
    have hS5Out012 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) 8 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) 8 x →
        s5.mem x = s0.mem x := fun x hx h1' h2' h3' h4' h5' => by
      rw [hSubDVF x h1', hSubDIF x h2', hSubInsF x h3']; exact hS2Out12 x hx h5' h4'
    have hS5Meta : s5.stackSp = sDiv.stackSp ∧ s5.cpiHandler = defaultCpiHandler ∧ s5.callerProgramId = pubkeyToBytes df.percProgId :=
      ⟨by rw [hs5Eq, hs4Eq, hs3Eq]; exact hS2Meta.1, by rw [hs5Eq, hs4Eq, hs3Eq]; exact hS2Meta.2.1, by rw [hs5Eq, hs4Eq, hs3Eq]; exact hS2Meta.2.2⟩
    have hS5SlotNe012 : ∀ {j : Nat} (hj : j < metas.length), j ≠ 0 → j ≠ 1 → j ≠ 2 →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
          s5.mem x = s0.mem x := fun hj hj0 hj1 hj2 hndj x hxj =>
      hS5Out012 x (by unfold inSlotFull inSpanNat at hxj; have := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj).1; omega)
        (fun hin => hDisjSlot hj h0 hj0 hndj hnd0 x hxj (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot hj h0 hj0 hndj hnd0 x hxj (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot hj h1 hj1 hndj hnd1 x hxj (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hDisjSlot hj h1 hj1 hndj hnd1 x hxj (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hDisjSlot hj h2 hj2 hndj hnd2 x hxj (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
    have hTok5 : accKey s5 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = splTokenProgId := by
      unfold accKey
      exact (readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI7.2.1; omega)]; have := hI7.2.1; omega)
        (fun x hx => hS5SlotNe012 h7 (by omega) (by omega) (by omega) hnd7 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI7.2.1; omega)] at hx; omega))).trans hVM'.2.2.2.1
    have hNe64 : accKey s5 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) ≠ accKey s5 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) := by
      unfold accKey
      rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
            (fun x hx => hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI6.2.1; omega)] at hx; omega)),
          readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)]; have := hI4.2.1; omega)
            (fun x hx => hS5SlotNe012 h4 (by omega) (by omega) (by omega) hnd4 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)] at hx; omega))]
      exact Ne.symm ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe46).1
    have hD64 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h6 h4 (by omega) hnd6 hnd4
    let bump := s5.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBump)
    rcases cpi_tokenTransferCheckedSigned_ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
        payout _ TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump s5 sPost
        (by rw [hS5Meta.1]; have := hDivMeta'.2.2.1; rw [hSp0] at this; omega)
        (by rw [hS5Meta.1]; have := hDivMeta'.2.2.2; rw [hSp0] at this; exact this)
        hS5Meta.2.1 hTok5 hNe64
        ⟨hI6.1, by have := hI6.2.1; omega⟩ ⟨hI4.1, by have := hI4.2.1; omega⟩
        ⟨hI7.1, by have := hI7.2.1; omega⟩ ⟨hI6.1, by have := hI6.2.1; omega⟩
        ⟨by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.1; omega, by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.2.1; omega⟩
        (hD64.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) k with
      ⟨_, _, _, _, hOwn6_5, hOwn4_5, hDL6_5, hDL4_5, hWrt6_5, hWrt4_5, hAuth5, _, hSrcLe5, hDstNW5, hSrcAmtP, hDstAmtP, hFrCpi, hFrCpiDel0⟩
    have hOwn6 : accOwner s0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId := by
      rw [← hOwn6_5]; unfold accOwner
      exact readPubkey_eq_of_mem_agree (by rw [ownerPtr_toNat_of_lt (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
        (fun x hx => (hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 x (slot_owner_in_full (progId := df.percProgId) hB h6 hnd6 x hx)).symm)
    have hOwn4 : accOwner s0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) = splTokenProgId := by
      rw [← hOwn4_5]; unfold accOwner
      exact readPubkey_eq_of_mem_agree (by rw [ownerPtr_toNat_of_lt (by have := hI4.2.1; omega)]; have := hI4.2.1; omega)
        (fun x hx => (hS5SlotNe012 h4 (by omega) (by omega) (by omega) hnd4 x (slot_owner_in_full (progId := df.percProgId) hB h4 hnd4 x hx)).symm)
    have hDL6 : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accDataLenOffset) = 165 := by
      rw [← hDL6_5]
      exact readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
        (fun x hx => (hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 x (slot_dataLen_in_full (progId := df.percProgId) hB h6 hnd6 x hx)).symm)
    have hDL4 : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 + ABI.accDataLenOffset) = 165 := by
      rw [← hDL4_5]
      exact readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by have := hI4.2.1; omega)]; have := hI4.2.1; omega)
        (fun x hx => (hS5SlotNe012 h4 (by omega) (by omega) (by omega) hnd4 x (slot_dataLen_in_full (progId := df.percProgId) hB h4 hnd4 x hx)).symm)
    have hWrt6 : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + ABI.accIsWritableOffset) ≠ 0 := by
      rw [← hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 _ (by unfold inSlotFull inSpanNat; rw [ptr_add ABI.accIsWritableOffset 2 (by have := hI6.2.1; omega)]; omega)]; exact hWrt6_5
    have hWrt4 : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 + ABI.accIsWritableOffset) ≠ 0 := by
      rw [← hS5SlotNe012 h4 (by omega) (by omega) (by omega) hnd4 _ (by unfold inSlotFull inSpanNat; rw [ptr_add ABI.accIsWritableOffset 2 (by have := hI4.2.1; omega)]; omega)]; exact hWrt4_5
    have hSz6 := spl_slot_size_eq hB h6 hnd6 hDL6
    have hSz4 := spl_slot_size_eq hB h4 hnd4 hDL4
    have hPdaAuth : (metas[6]'h6).key ∈ signers ∨
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (metas[0]'h0).key bump) (pubkeyToBytes df.percProgId) = pubkeyToBytes (metas[6]'h6).key := by
      rcases hAuth5 with hS6 | hPda
      · left; apply hI6.2.2.2.2.2.2.2.1.mp
        rwa [← hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 _ (by unfold inSlotFull inSpanNat; rw [ptr_add ABI.accIsSignerOffset 1 (by have := hI6.2.1; omega)]; omega)]
      · right
        have hK0Eq : readPubkey s5 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) = (metas[0]'h0).key :=
          (readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
            (fun x hx => by
              have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
                unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega
              exact hS5Out012 x (by unfold inSlotFull inSpanNat at hIn0; have := hI0.1; omega)
                (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; omega)
                (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; omega)
                (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
                (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
                (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)))).trans hI0.2.2.2.1
        have hK6Eq : accKey s5 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = (metas[6]'h6).key := by
          unfold accKey
          exact (readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
            (fun x hx => hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [keyPtr_toNat_of_lt (by have := hI6.2.1; omega)] at hx; omega))).trans hI6.2.2.2.1
        rw [hK0Eq, hK6Eq, hS5Meta.2.2] at hPda; exact hPda
    let DirtyKeys : Pubkey → Prop := fun k =>
      k = (metas[0]'h0).key ∨ k = (metas[1]'h1).key ∨ k = (metas[2]'h2).key ∨ k = (metas[4]'h4).key ∨ k = (metas[6]'h6).key
    have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        (∀ (i : Nat) (hi : i < metas.length),
          ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
          DirtyKeys (metas[i]'hi).key →
          ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
              (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
        sPost.mem x = s0.mem x := fun x hx hNotD => by
      rw [hFrCpi x hx
        (fun hin => hNotD 6 h6 hnd6 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => hNotD 4 h4 hnd4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
        (fun hin => hNotD 6 h6 hnd6 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))
        (fun hin => hNotD 4 h4 hnd4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))]
      exact hS5Out012 x hx
        (fun hin => hNotD 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hNotD 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hNotD 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hNotD 1 h1 hnd1 (Or.inr (Or.inl rfl)) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hNotD 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl))) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
    have hPostAg0 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x → sPost.mem x = s5.mem x := fun x hx =>
      hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI0.1; omega)
        (fun hin => hDisjSlot h0 h6 (by omega) hnd0 hnd6 x (by rw [hOr0, hdSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => hDisjSlot h0 h4 (by omega) hnd0 hnd4 x (by rw [hOr0, hdSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
        (fun hin => hDisjSlot h0 h6 (by omega) hnd0 hnd6 x (by rw [hOr0, hdSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))
        (fun hin => hDisjSlot h0 h4 (by omega) hnd0 hnd4 x (by rw [hOr0, hdSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
    have hPostAg1 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x → sPost.mem x = s5.mem x := fun x hx =>
      hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI1.1; omega)
        (fun hin => hDisjSlot h1 h6 (by omega) hnd1 hnd6 x (by rw [hOr1, hmSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => hDisjSlot h1 h4 (by omega) hnd1 hnd4 x (by rw [hOr1, hmSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
        (fun hin => hDisjSlot h1 h6 (by omega) hnd1 hnd6 x (by rw [hOr1, hmSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))
        (fun hin => hDisjSlot h1 h4 (by omega) hnd1 hnd4 x (by rw [hOr1, hmSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
    have hPostAg2 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x → sPost.mem x = s5.mem x := fun x hx =>
      hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := hI2.1; omega)
        (fun hin => hDisjSlot h2 h6 (by omega) hnd2 hnd6 x (by rw [hOr2, hrSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => hDisjSlot h2 h4 (by omega) hnd2 hnd4 x (by rw [hOr2, hrSz]; exact hx) (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
        (fun hin => hDisjSlot h2 h6 (by omega) hnd2 hnd6 x (by rw [hOr2, hrSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))
        (fun hin => hDisjSlot h2 h4 (by omega) hnd2 hnd4 x (by rw [hOr2, hrSz]; exact hx) (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))
    -- Exact pre/post reads on Dex (slot 0), Market (slot 1), Receipt (slot 2)
    have hOldIns2 : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre := by
      rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
        (fun x hx => by
          have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hx; omega
          exact hS2Out12 x (by unfold inSlotFull inSpanNat at hIn1; have := hI1.1; omega)
            (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hx; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega))]
      exact hInsPre
    have hOldDI3 : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre := by
      rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
        (fun x hx => by
          have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; omega
          rw [hSubInsF x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]
          exact hS2Out12 x (by unfold inSlotFull inSpanNat at hIn0; have := hI0.1; omega)
            (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)))]
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 104 (by rw [hOr0, hdSz]; decide); rw [hOr0] at hR; exact hR
    have hOldDV4 : s4.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre := by
      rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
        (fun x hx => by
          have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; omega
          rw [hSubDIF x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
              hSubInsF x (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]
          exact hS2Out12 x (by unfold inSlotFull inSpanNat at hIn0; have := hI0.1; omega)
            (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)))]
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 88 (by rw [hOr0, hdSz]; decide); rw [hOr0] at hR; exact hR
    have hOldC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre := by
      rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
        (fun x hx => by
          have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 128 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; omega
          rw [hPostAg0 x hIn0]
          exact hS5Out012 x (by unfold inSlotFull inSpanNat at hIn0; have := hI0.1; omega)
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0, hdSz]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)))]
      have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 96 (by rw [hOr0, hdSz]; decide); rw [hOr0] at hR; exact hR
    have hPostV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre - payout := by
      rw [readU64_eq_of_mem_agree (s2 := s5) (by rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
        (fun x hx => hPostAg0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hx; omega)),
        hSubDVR, hOldDV4]
    have hPostI : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre - payout := by
      rw [readU64_eq_of_mem_agree (s2 := s4) (by rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
        (fun x hx => by
          rw [hPostAg0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; omega)]
          exact hSubDVF x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)),
        hSubDIR, hOldDI3]
    have hPostIns : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre - payout := by
      rw [readU64_eq_of_mem_agree (s2 := s3) (by rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
        (fun x hx => by
          have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hx; omega
          rw [hPostAg1 x hIn1,
              hSubDVF x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
              hSubDIF x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))]),
        hSubInsR, hOldIns2]
    have hPostTot : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares) = acctMktTotalInsShares mPre - burnSh := by
      rw [readU64_eq_of_mem_agree (s2 := s2) (by rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
        (fun x hx => by
          have hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 360 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hx; omega
          rw [hPostAg1 x hIn1,
              hSubDVF x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
              hSubDIF x (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1, hmSz]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
              hSubInsF x (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add MktOff.totalInsShares 200 (by have := hI1.2.1; omega)] at hx; rw [ptr_add MktOff.insurance 184 (by have := hI1.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]),
        hSubTotR, hOldTot1]
    have hPostSh : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) = acctInsShares rPre - burnSh := by
      rw [readU64_eq_of_mem_agree (s2 := s1) (by rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
        (fun x hx => by
          have hIn2 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x := by
            unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hx; omega
          rw [hPostAg2 x hIn2,
              hSubDVF x (fun hin => hDisjSlot h2 h0 (by omega) hnd2 hnd0 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
              hSubDIF x (fun hin => hDisjSlot h2 h0 (by omega) hnd2 hnd0 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
              hSubInsF x (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin)),
              hSubTotF x (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))]),
        hSt1, SvmState.readU64_writeU64_same, hCurShCool]
    obtain ⟨dPost, hdPost, hdPostLive, hdBF, hQM, hVP, hDPV, hDPC, hDPI, hDPR, hDPF, hdNM, hdNP, hdNI, hdNC⟩ :=
      dex_mut_4b_post df c metas signers ix sPost hB h0 hnd0 hW0 hdPre ⟨hdOwn, hdSz, hdMag⟩
        (fun x hx hIn0 hOut88 => by
          rw [hPostAg0 x (by rw [hdSz] at hIn0; exact hIn0)]
          exact hS5Out012 x hx
            (fun hin => hOut88 (by unfold inSpan at hin; unfold inSpanNat; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; rw [ptr_add 88 88 (by have := hI0.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
            (fun hin => hOut88 (by unfold inSpan at hin; unfold inSpanNat; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; rw [ptr_add 88 88 (by have := hI0.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega))
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h1 (by omega) hnd0 hnd1 x (by rw [hOr0]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
            (fun hin => hDisjSlot h0 h2 (by omega) hnd0 hnd2 x (by rw [hOr0]; exact hIn0) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)))
        hPostV hOldC hPostI
    obtain ⟨mPost, hmPost, hmPostLive, hmBF, hmIns2, hmTot2, hmDef2, hmNB2, hmAdl2, hmVal2, hmND, hmNP, hmNI, hmNC⟩ :=
      mkt_ins_mut_post df c metas signers ix sPost hB h1 hnd1 hW1 hmPre ⟨hmOwn, hmSz, hmMag⟩
        (fun x hx hIn1 hOutIns hOutTot => by
          rw [hPostAg1 x (by rw [hmSz] at hIn1; exact hIn1)]
          exact hS5Out012 x hx
            (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
            (fun hin => hDisjSlot h1 h0 (by omega) hnd1 hnd0 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
            hOutIns hOutTot
            (fun hin => hDisjSlot h1 h2 (by omega) hnd1 hnd2 x (by rw [hOr1]; exact hIn1) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x hin)))
        hPostIns hPostTot
    have hPost2OutSh : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) 88 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares) 8 x →
        sPost.mem x = s0.mem x := fun x hIn2 hNS => by
      rw [hPostAg2 x hIn2]
      exact hS5Out012 x (by unfold inSlotFull inSpanNat at hIn2; have := hI2.1; omega)
        (fun hin => hDisjSlot h2 h0 (by omega) hnd2 hnd0 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h2 h0 (by omega) hnd2 hnd0 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin))
        (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x (by rw [hOr2, hrSz]; exact hIn2) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))
        hNS
    obtain ⟨rPost, hrPost, hrPostLive, hrOwn2, hrMkt2, hrSh2, hrND, hrNM, hrNP, hrNC⟩ :=
      ins_post_from_reads df c metas signers ix sPost hB h2 hnd2 hW2 hrPre hrOwn hrSz
        (ownKey := (metas[3]'h3).key) (mktKey := (metas[1]'h1).key)
        (fun x hx => hPost2OutSh x (by unfold inSpanNat at hx; rw [ptr_add 40 40 (by have := hI2.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega)
          (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI2.2.1; omega)] at hx; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega))
        (by rw [readU32_eq_of_mem_agree (s2 := s0) (by rw [u64_add_0]; have := hI2.2.1; omega)
              (fun x hx => hPost2OutSh x (by unfold inSpanNat at hx; rw [u64_add_0] at hx; unfold inSlotFull inSpanNat; omega)
                (fun hin => by unfold inSpanNat at hx; rw [u64_add_0] at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega))]
            have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h2 hnd2 0 (by rw [hOr2, hrSz]; decide)
            rw [hOr2, show UInt64.ofNat 0 = 0 from rfl] at hR; exact hR.trans hrMag)
        (by rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [ptr_add InsOff.owner 16 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
              (fun x hx => hPost2OutSh x (by unfold inSpanNat at hx; rw [ptr_add InsOff.owner 16 (by have := hI2.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega)
                (fun hin => by unfold inSpanNat at hx; rw [ptr_add InsOff.owner 16 (by have := hI2.2.1; omega)] at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega))]
            have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 16 (by rw [hOr2, hrSz]; decide)
            rw [hOr2] at hR; exact hR.trans hrOwnKey)
        (by rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [ptr_add InsOff.market 48 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
              (fun x hx => hPost2OutSh x (by unfold inSpanNat at hx; rw [ptr_add InsOff.market 48 (by have := hI2.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega)
                (fun hin => by unfold inSpanNat at hx; rw [ptr_add InsOff.market 48 (by have := hI2.2.1; omega)] at hx; unfold inSpan at hin; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hin; omega))]
            have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 48 (by rw [hOr2, hrSz]; decide)
            rw [hOr2] at hR; exact hR.trans hrMktKey)
        hPostSh
    have hSPL6Own : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + 40) 32 x → sPost.mem x = s0.mem x := fun x hx => by
      have hIn6 := slot_owner_in_full (progId := df.percProgId) hB h6 hnd6 x hx
      rw [hFrCpi x (by unfold inSpanNat at hx; have := hI6.1; rw [ptr_add 40 40 (by have := hI6.2.1; omega)] at hx; omega)
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI6.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI6.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI6.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI6.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))]
      exact hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 x hIn6
    have hSPL6DL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 + 80) 8 x → sPost.mem x = s0.mem x := fun x hx => by
      have hIn6 := slot_dataLen_in_full (progId := df.percProgId) hB h6 hnd6 x hx
      rw [hFrCpi x (by unfold inSpanNat at hx; have := hI6.1; rw [ptr_add 80 80 (by have := hI6.2.1; omega)] at hx; omega)
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI6.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI6.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI6.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI6.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
        (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))]
      exact hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 x hIn6
    have hSPL4Own : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 + 40) 32 x → sPost.mem x = s0.mem x := fun x hx => by
      have hIn4 := slot_owner_in_full (progId := df.percProgId) hB h4 hnd4 x hx
      rw [hFrCpi x (by unfold inSpanNat at hx; have := hI4.1; rw [ptr_add 40 40 (by have := hI4.2.1; omega)] at hx; omega)
        (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI4.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI4.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 40 40 (by have := hI4.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI4.2.1; omega)] at hin; omega)]
      exact hS5SlotNe012 h4 (by omega) (by omega) (by omega) hnd4 x hIn4
    have hSPL4DL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 + 80) 8 x → sPost.mem x = s0.mem x := fun x hx => by
      have hIn4 := slot_dataLen_in_full (progId := df.percProgId) hB h4 hnd4 x hx
      rw [hFrCpi x (by unfold inSpanNat at hx; have := hI4.1; rw [ptr_add 80 80 (by have := hI4.2.1; omega)] at hx; omega)
        (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI4.2.1; omega)] at hx; rw [ptr_add 64 64 (by have := hI4.2.1; omega)] at hin; omega)
        (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 80 80 (by have := hI4.2.1; omega)] at hx; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI4.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
      exact hS5SlotNe012 h4 (by omega) (by omega) (by omega) hnd4 x hIn4
    have hSPL6 := spl_slot_nonperc df c metas signers ix sPost hB h6 hnd6 hOwn6 hDL6 hSPL6Own hSPL6DL
    have hSPL4 := spl_slot_nonperc df c metas signers ix sPost hB h4 hnd4 hOwn4 hDL4 hSPL4Own hSPL4DL
    have hVPostNat : (acctDexVaultBalance dPost).toNat + payout.toNat = (acctDexVaultBalance dPre).toNat := by
      have hLe : payout.toNat ≤ (acctDexVaultBalance dPre).toNat := by rw [← hOldDV4]; exact hSubDVLe
      rw [hDPV, u64_sub_toNat_noWrap hLe]; omega
    have hIPostNat : (acctDexTotalInsurance dPost).toNat + payout.toNat = (acctDexTotalInsurance dPre).toNat := by
      have hLe : payout.toNat ≤ (acctDexTotalInsurance dPre).toNat := by rw [← hOldDI3]; exact hSubDILe
      rw [hDPI, u64_sub_toNat_noWrap hLe]; omega
    have hMInsPostNat : (acctMktInsurance mPost).toNat = (acctMktInsurance mPre).toNat - payout.toNat := by
      have hLe : payout.toNat ≤ (acctMktInsurance mPre).toNat := by rw [← hOldIns2]; exact hSubInsLe
      rw [hmIns2, u64_sub_toNat_noWrap hLe]
    have hMTotPostNat : (acctMktTotalInsShares mPost).toNat = (acctMktTotalInsShares mPre).toNat - burnSh.toNat := by
      have hLe : burnSh.toNat ≤ (acctMktTotalInsShares mPre).toNat := by rw [← hOldTot1]; exact hSubTotLe
      rw [hmTot2, u64_sub_toNat_noWrap hLe]
    have hShPostNat : (acctInsShares rPost).toNat + burnSh.toNat = (acctInsShares rPre).toNat := by
      rw [hrSh2, u64_sub_toNat_noWrap hBurnLeCur]; omega
    have h4BPost : acctDexFourBuckets dPost + payout.toNat = acctDexFourBuckets dPre := by
      unfold acctDexFourBuckets; rw [hDPC, hDPR, hDPF]; omega
    exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
      (dexConserved_of_outflow df tcb c metas signers ix sPost DirtyKeys hVaultNotSig hB hMem
        hdPre hdPost hdPostLive hQM hVP hdVltKey hVPostNat h4BPost hPdaAuth
        (fun k a1 hd hne0 h1' => by
          rcases hd with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hne0
          · rw [hmPre] at h1'; cases h1'; exact fun h => absurd (hmMag.symm.trans h.2.2) (by decide)
          · rw [hrPre] at h1'; cases h1'; exact fun h => absurd (hrMag.symm.trans h.2.2) (by decide)
          · exact (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).1
          · exact (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).1)
        (fun k a1 hd hne6 hne4 h1' => by
          rcases hd with rfl | rfl | rfl | rfl | rfl
          · rw [hdPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hdOwn.symm.trans hS.1)
          · rw [hmPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hmOwn.symm.trans hS.1)
          · rw [hrPre] at h1'; cases h1'; exact fun hS => df.percProgNeSpl (hrOwn.symm.trans hS.1)
          · exact absurd rfl hne4
          · exact absurd rfl hne6)
        (fun vA hv6 hvSpl6 hvDel6 => by
          have hOr6 : c.acctOrEmpty (metas[6]'h6).key = vA := by unfold Chain.acctOrEmpty; rw [hv6]
          have hDel6S5 : s5.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) + 72) = 0 := by
            rw [readU32_eq_of_mem_agree (s2 := s0) (by rw [ptr_add 72 72 (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
              (fun x hx => hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 72 72 (by have := hI6.2.1; omega)] at hx; rw [hOr6, hvSpl6.2.1]; omega))]
            have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h6 hnd6 72 (by rw [hOr6, hvSpl6.2.1]; decide)
            rw [hOr6] at hR; exact hR.trans hvDel6
          have hR64_5 : s5.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) + 64) = vA.splAmount := by
            rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add 64 64 (by have := hI6.2.1; omega)]; have := hI6.2.1; omega)
              (fun x hx => hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 64 64 (by have := hI6.2.1; omega)] at hx; rw [hOr6, hvSpl6.2.1]; omega))]
            have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h6 hnd6 64 (by rw [hOr6, hvSpl6.2.1]; decide)
            rw [hOr6, show UInt64.ofNat 64 = 64 from rfl] at hR; exact hR
          have hAmt6 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) + 64) = vA.splAmount - payout := by
            rw [hSrcAmtP, hR64_5]
          obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ :=
            spl_slot_post_v1 df c metas signers ix sPost hB h6 hnd6 hWrt6 hv6 hvSpl6 hvDel6 hSPL6Own hSPL6DL
              (fun x hx hNot64 => by
                have hIn6 := slot_data_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; omega) x hx
                rw [(hFrCpiDel0 hDel6S5).2 x (by unfold inSpanNat at hx; have := hI6.1; omega) hNot64
                  (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_data_span_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; decide) x hin))
                  (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI6.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
                  (fun hin => hDisjSlot h6 h4 (by omega) hnd6 hnd4 x hIn6 (slot_lamports_in_full (progId := df.percProgId) hB h4 hnd4 x hin))]
                exact hS5SlotNe012 h6 (by omega) (by omega) (by omega) hnd6 x hIn6) hAmt6
          have hLe := hSrcLe5; rw [hR64_5] at hLe
          exact ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, by rw [hvAmt2, u64_sub_toNat_noWrap hLe]; omega⟩)
        (fun vA hv4 hvSpl4 hvDel4 => by
          have hOr4 : c.acctOrEmpty (metas[4]'h4).key = vA := by unfold Chain.acctOrEmpty; rw [hv4]
          have hR64_5 : s5.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + 64) = vA.splAmount := by
            rw [readU64_eq_of_mem_agree (s2 := s0) (by rw [ptr_add 64 64 (by have := hI4.2.1; omega)]; have := hI4.2.1; omega)
              (fun x hx => hS5SlotNe012 h4 (by omega) (by omega) (by omega) hnd4 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 64 64 (by have := hI4.2.1; omega)] at hx; rw [hOr4, hvSpl4.2.1]; omega))]
            have hR := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h4 hnd4 64 (by rw [hOr4, hvSpl4.2.1]; decide)
            rw [hOr4, show UInt64.ofNat 64 = 64 from rfl] at hR; exact hR
          have hAmt4 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) + 64) = vA.splAmount + payout := by
            rw [hDstAmtP, hR64_5]
          obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ :=
            spl_slot_post_v1 df c metas signers ix sPost hB h4 hnd4 hWrt4 hv4 hvSpl4 hvDel4 hSPL4Own hSPL4DL
              (fun x hx hNot64 => by
                have hIn4 := slot_data_in_full (progId := df.percProgId) hB h4 hnd4 (by rw [hSz4]; omega) x hx
                rw [hFrCpi x (by unfold inSpanNat at hx; have := hI4.1; omega)
                  (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_data_span_in_full (progId := df.percProgId) hB h6 hnd6 (by rw [hSz6]; decide) x hin))
                  hNot64
                  (fun hin => hDisjSlot h4 h6 (by omega) hnd4 hnd6 x hIn4 (slot_lamports_in_full (progId := df.percProgId) hB h6 hnd6 x hin))
                  (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add ABI.accLamportsOffset 72 (by have := hI4.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
                exact hS5SlotNe012 h4 (by omega) (by omega) (by omega) hnd4 x hIn4) hAmt4
          exact ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, by rw [hvAmt2, u64_add_toNat_noWrap (by rw [← hR64_5]; exact hDstNW5)]⟩))
      (fun hAll mKey => by
        by_cases hEq1 : mKey = (metas[1]'h1).key
        · subst hEq1
          exact SharePool.receiptPoolBounded_of_burn (hAll (metas[1]'h1).key)
            hmPre ⟨hmOwn, hmSz, hmMag⟩ hmPost (Or.inl hmPostLive)
            hrPre ⟨⟨hrOwn, hrSz, hrMag⟩, hrMktKey⟩ hBurnLeCur
            (by rw [hMTotPostNat]; exact Nat.le_refl _)
            (fun r2 hr2 _ => by rw [hrPost] at hr2; cases hr2; omega)
            (fun rKey r2 hNe2 hr2 hRec =>
              commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
                (fun hd => by
                  rcases hd with rfl | rfl | rfl | rfl | rfl
                  · rw [hdPost] at hr2; cases hr2; exact hdNI hRec.1
                  · rw [hmPost] at hr2; cases hr2; exact hmNI hRec.1
                  · exact hNe2 rfl
                  · exact (not_perc_of_splOwner df (hSPL4.2 r2 hr2).1).2.2.2.1 hRec.1
                  · exact (not_perc_of_splOwner df (hSPL6.2 r2 hr2).1).2.2.2.1 hRec.1)
                hr2 (by rw [hRec.1.2.1]; decide))
        · exact receiptPoolBounded_of_pool_shares_mono (hAll mKey)
            (fun rKey r2 hr2 hRec =>
              commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
                (fun hd => by
                  rcases hd with rfl | rfl | rfl | rfl | rfl
                  · rw [hdPost] at hr2; cases hr2; exact hdNI hRec.1
                  · rw [hmPost] at hr2; cases hr2; exact hmNI hRec.1
                  · rw [hrPost] at hr2; cases hr2; exact hEq1 (hRec.2.symm.trans hrMkt2)
                  · exact (not_perc_of_splOwner df (hSPL4.2 r2 hr2).1).2.2.2.1 hRec.1
                  · exact (not_perc_of_splOwner df (hSPL6.2 r2 hr2).1).2.2.2.1 hRec.1)
                hr2 (by rw [hRec.1.2.1]; decide))
            (fun m2 hm2 hLiveM2 =>
              ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
                (fun hd => by
                  rcases hd with rfl | rfl | rfl | rfl | rfl
                  · rw [hdPost] at hm2; cases hm2; exact hdNM hLiveM2
                  · exact hEq1 rfl
                  · rw [hrPost] at hm2; cases hm2; exact hrNM hLiveM2
                  · exact (not_perc_of_splOwner df (hSPL4.2 m2 hm2).1).2.1 hLiveM2
                  · exact (not_perc_of_splOwner df (hSPL6.2 m2 hm2).1).2.1 hLiveM2)
                hm2 (by rw [hLiveM2.2.1]; decide), hLiveM2, Nat.le_refl _⟩)
            (fun m1 hm1 hLC1 =>
              ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
                (fun hd => by
                  rcases hd with rfl | rfl | rfl | rfl | rfl
                  · rw [hdPre] at hm1; cases hm1; exact hLC1.elim (fun h => absurd (hdMag.symm.trans h.2.2) (by decide)) (fun h => absurd (hdMag.symm.trans h.2.2) (by decide))
                  · exact hEq1 rfl
                  · rw [hrPre] at hm1; cases hm1; exact hLC1.elim (fun h => absurd (hrMag.symm.trans h.2.2) (by decide)) (fun h => absurd (hrMag.symm.trans h.2.2) (by decide))
                  · exact hLC1.elim (not_perc_of_splOwner df (hSPL4.1 m1 hm1).1).2.1 (not_perc_of_splOwner df (hSPL4.1 m1 hm1).1).2.2.2.2
                  · exact hLC1.elim (not_perc_of_splOwner df (hSPL6.1 m1 hm1).1).2.1 (not_perc_of_splOwner df (hSPL6.1 m1 hm1).1).2.2.2.2)
                hm1, hLC1⟩))
      (fun hd a1 a2 h1' h2' hL1 => by
        rcases hd with h | h | h | h | h
        · rw [h, hdPre] at h1'; cases h1'; rw [h, hdPost] at h2'; cases h2'; exact ⟨hdPostLive, hdBF⟩
        · rw [h, hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
        · rw [h, hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide)
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 (h ▸ h1')).1).1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 (h ▸ h1')).1).1)
      (fun mKey a1 a2 hd h1' h2' hL1 _ => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmBF
        · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide)
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
      (fun k a1 hd h1' hC1 => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hC1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hC1.2.2) (by decide)
        · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hC1.2.2) (by decide)
        · exact absurd hC1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.2.2
        · exact absurd hC1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.2.2)
      (fun pKey a1 hd h1' hL1 _ => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
        · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide)
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.1)
      (fun rKey a1 hd h1' hL1 hNotSig => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
        · rw [hrPre] at h1'; cases h1'; exact absurd (hrOwnKey ▸ hSig3Mem) hNotSig
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.2.1)
      (fun mKey a1 a2 hd _ h1' h2' hL1 _ _ hTotPos' => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'
          rw [hMInsPostNat, hMTotPostNat, hPayoutEq]
          exact SharePool.burn_nav_monotone burnSh.toNat (acctMktTotalInsShares mPre).toNat (acctMktInsurance mPre).toNat (Nat.le_trans hBurnLeCur hCurLeTot) hTotPos'
        · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide)
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
      (fun mKey a1 a2 hd h1' h2' hNB1 _ hL2 => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPost] at h2'; cases h2'; exact absurd hL2 hdNM
        · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmNB2 hNB1 hL2
        · rw [hrPost] at h2'; cases h2'; exact absurd hL2 hrNM
        · exact absurd hL2 (not_perc_of_splOwner df (hSPL4.2 a2 h2').1).2.1
        · exact absurd hL2 (not_perc_of_splOwner df (hSPL6.2 a2 h2').1).2.1)
      (fun mKey a1 a2 hd h1' h2' _ hAdl1 hL2 => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPost] at h2'; cases h2'; exact absurd hL2 hdNM
        · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmAdl2 hAdl1 hL2
        · rw [hrPost] at h2'; cases h2'; exact absurd hL2 hrNM
        · exact absurd hL2 (not_perc_of_splOwner df (hSPL4.2 a2 h2').1).2.1
        · exact absurd hL2 (not_perc_of_splOwner df (hSPL6.2 a2 h2').1).2.1)
      (fun mKey a1 a2 hd h1' h2' hL1 _ _ => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; rw [hmPost] at h2'; cases h2'; exact hmVal2
        · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide)
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
      (fun _ _ hd hAct => by
        rcases hAct with ⟨a1, h1', hL1, _, _⟩
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; exact absurd (hmMag.symm.trans hL1.2.2) (by decide)
        · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide)
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.2.1)
      (fun m a1 hd h1' hL1 => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at h1'; cases h1'; exact absurd (hdMag.symm.trans hL1.2.2) (by decide)
        · rw [hmPre] at h1'; cases h1'; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ hD => hmDef2.trans hD⟩
        · rw [hrPre] at h1'; cases h1'; exact absurd (hrMag.symm.trans hL1.2.2) (by decide)
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL4.1 a1 h1').1).2.1
        · exact absurd hL1 (not_perc_of_splOwner df (hSPL6.1 a1 h1').1).2.1)
      (fun m a2 hd hNone h2' => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPost] at h2'; cases h2'; exact hdNM
        · rw [hmPre] at hNone; cases hNone
        · rw [hrPost] at h2'; cases h2'; exact hrNM
        · exact (not_perc_of_splOwner df (hSPL4.2 a2 h2').1).2.1
        · exact (not_perc_of_splOwner df (hSPL6.2 a2 h2').1).2.1)
  · -- Branch B: Zero payout (`payout == 0`), only `r.shares` and `m.totalInsShares` updated
    simp only [hPayPos, ↓reduceIte, pure_ok_iff] at k; rcases k with ⟨_, rfl⟩
    exact op9_zero_payout_branch df c metas signers ix sPost hB h1 h2 h3 hnd1 hnd2 hW1 hW2
      hmPre hmOwn hmSz hmMag hrPre hrOwn hrSz hrMag hrOwnKey hrMktKey hSig3Mem burnSh
      hBurnLeCur (by rw [← hOldTot1]; exact hSubTotLe) hS2Out12
      (by rw [hSubTotR, hOldTot1])
      (by rw [readU64_eq_of_mem_agree (s2 := s1) (by rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)]; have := hI2.2.1; omega)
            (fun x hx => hSubTotF x (fun hin => hDisjSlot h2 h1 (by omega) hnd2 hnd1 x
              (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add InsOff.shares 80 (by have := hI2.2.1; omega)] at hx; rw [hOr2, hrSz]; omega)
              (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x hin))),
            hSt1, SvmState.readU64_writeU64_same, hCurShCool])

end Percolator.Verify.HandlerFramesA
