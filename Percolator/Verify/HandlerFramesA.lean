/-
  Percolator.Verify.HandlerFramesA
  Unified `Spec.ChainStepSummary` proofs for **Ops `0, 2, 4, 5, 6, 7, 8, 9`**
  (`InitDex`, `CreateMarket`, `UpdateOracle`, `InitPortfolio`,
   `DepositCollateral`, `WithdrawCollateral`, `DepositInsurance`, `WithdrawInsurance`)
  directly on compiled `Percolator.Program.handle*` + `commitTx` using `LeanSVM.Verify`
  (`HandlerFootprint`, `CommitLift`, `InputCpiSpecs`, `SplTokenSpecs`, `DoStep`, `MathSpecs`),
  `Percolator.Verify.Spec`, and `Percolator.Verify.KernelSpecs`.

  Updated for simplified Core ABI (`MktOff.size = 400`, `MktOff.insuranceAuth@368`,
  7-account `DepositInsurance`/`WithdrawInsurance` with zero share math or receipts,
  `ChainMktMaxFrontValid` + `MktInsStepLaw`).

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 warnings, 0 `maxHeartbeats`/`maxRecDepth` bumps,
  0 `bv_decide`, 0 `native_decide`, 0 `UserSecurity.*` references.
-/
import LeanSVM.Verify.HandlerFootprint
import Percolator.Verify.KernelSpecs

namespace Percolator.Verify.HandlerFramesA

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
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

private theorem readU16_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64} (hNW : p.toNat + 2 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 2 x → s1.mem x = s2.mem x) : s1.readU16 p = s2.readU16 p :=
  readU16_eq_of_memEqRange hNW fun x hx => h x ⟨hx.1, by have : (2 : UInt64).toNat = 2 := rfl; have := hx.2; omega⟩

private theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64} (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 4 x → s1.mem x = s2.mem x) : s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hNW fun x hx => h x ⟨hx.1, by have : (4 : UInt64).toNat = 4 := rfl; have := hx.2; omega⟩

private theorem readU64_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 8 x → s1.mem x = s2.mem x) : s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx => h x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; have := hx.2; omega⟩

private theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64} (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 32 x → s1.mem x = s2.mem x) : readPubkey s1 p = readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hNW fun x hx => h x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; have := hx.2; omega⟩

private theorem prog_checkFreshAccount_ok_iff (acc : AccountView) (progId exactLen : UInt64)
    (s s' : SvmState) :
    Program.checkFreshAccount acc progId exactLen s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s acc = readPubkey s progId ∧
      s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
      s.readU32 (AccountView.dataPtr acc + 0) = 0 ∧ s' = s := by
  unfold Program.checkFreshAccount AccountView.dataLen
  constructor
  · intro h
    rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, _, h1, k1⟩; rcases (prog_requireWritable_ok_iff ..).mp h1 with ⟨hW, rfl⟩
    rcases (bind_ok_iff ..).mp k1 with ⟨⟨⟩, _, h2, k2⟩; rcases (prog_requireKeyEq_ok_iff ..).mp h2 with ⟨hOwn, rfl⟩
    simp only [bind_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, require_ok_iff, beq_iff_eq] at k2
    rcases k2 with ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hLen, rfl⟩, _, _, ⟨rfl, rfl⟩, hMag, rfl⟩; exact ⟨hW, hOwn, hLen, hMag, rfl⟩
  · rintro ⟨hW, hOwn, hLen, hMag, rfl⟩
    refine (bind_ok_iff ..).mpr ⟨(), _, (prog_requireWritable_ok_iff ..).mpr ⟨hW, rfl⟩,
      (bind_ok_iff ..).mpr ⟨(), _, (prog_requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩, ?_⟩⟩
    simp only [bind_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, require_ok_iff, beq_iff_eq]
    exact ⟨_, _, ⟨rfl, rfl⟩, (), _, ⟨hLen, rfl⟩, _, _, ⟨rfl, rfl⟩, hMag, rfl⟩

private theorem prog_checkSysProg_ok_iff (sysProg : AccountView) (s s' : SvmState) :
    Program.checkSysProg sysProg s = .ok () s' ↔ accKey s sysProg = Pubkey.zero ∧ s' = s := by
  unfold Program.checkSysProg accKey; rw [bind_ok_iff]; simp only [prog_pubkeyIsZero_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h0, rfl⟩; exact ⟨of_decide_eq_true h0, rfl⟩
  · rintro ⟨h0, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h0, rfl⟩

private theorem pureM_prog_checkFreshAccount (acc : AccountView) (progId exactLen : UInt64) :
    PureM (Program.checkFreshAccount acc progId exactLen) :=
  fun _ _ _ h => ((prog_checkFreshAccount_ok_iff ..).mp h).2.2.2.2

private theorem pureM_prog_checkSysProg (sysProg : AccountView) :
    PureM (Program.checkSysProg sysProg) :=
  fun _ _ _ h => ((prog_checkSysProg_ok_iff ..).mp h).2

private theorem writeU64_zero_byte (st : SvmState) (p : UInt64) (i : Nat) (hi : i < 8)
    (hp : p.toNat + 8 ≤ 2 ^ 64) : (st.writeU64 p 0).mem (p + UInt64.ofNat i) = 0 := by
  have hNe : ∀ a b : UInt64, a.toNat ≠ b.toNat → (a == b) = false :=
    fun a b h => beq_false_of_ne (fun e => h (congrArg UInt64.toNat e))
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8; dsimp only
  simp only [u64_add_assoc, show (2 : UInt64) + 1 = 3 from rfl, show (4 : UInt64) + 1 = 5 from rfl,
    show (4 : UInt64) + 2 = 6 from rfl, show (6 : UInt64) + 1 = 7 from rfl]
  have h1 := ptr_add (b := p) 1 1 (by omega); have h2 := ptr_add (b := p) 2 2 (by omega)
  have h3 := ptr_add (b := p) 3 3 (by omega); have h4 := ptr_add (b := p) 4 4 (by omega)
  have h5 := ptr_add (b := p) 5 5 (by omega); have h6 := ptr_add (b := p) 6 6 (by omega); have h7 := ptr_add (b := p) 7 7 (by omega)
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hNe p (p+7) (by omega), hNe p (p+6) (by omega), hNe p (p+5) (by omega), hNe p (p+4) (by omega), hNe p (p+3) (by omega), hNe p (p+2) (by omega), hNe p (p+1) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 1 = 1 from rfl, hNe (p+1) (p+7) (by omega), hNe (p+1) (p+6) (by omega), hNe (p+1) (p+5) (by omega), hNe (p+1) (p+4) (by omega), hNe (p+1) (p+3) (by omega), hNe (p+1) (p+2) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 2 = 2 from rfl, hNe (p+2) (p+7) (by omega), hNe (p+2) (p+6) (by omega), hNe (p+2) (p+5) (by omega), hNe (p+2) (p+4) (by omega), hNe (p+2) (p+3) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 3 = 3 from rfl, hNe (p+3) (p+7) (by omega), hNe (p+3) (p+6) (by omega), hNe (p+3) (p+5) (by omega), hNe (p+3) (p+4) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 4 = 4 from rfl, hNe (p+4) (p+7) (by omega), hNe (p+4) (p+6) (by omega), hNe (p+4) (p+5) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 5 = 5 from rfl, hNe (p+5) (p+7) (by omega), hNe (p+5) (p+6) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 6 = 6 from rfl, hNe (p+6) (p+7) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 7 = 7 from rfl, beq_self_eq_true]; rfl

private theorem zeroWordsLoop_zero_bytes (base off nWords : UInt64)
    (hNW : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64) (hOffNW : off.toNat + nWords.toNat * 8 < 2 ^ 64)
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
    rcases (bind_ok_iff ..).mp hok' with ⟨⟨⟩, s1, hst, hrec⟩; rw [storeU64_ok_iff] at hst; subst s1
    have hnw1 : (nw - 1).toNat = k' := by rw [u64_sub_toNat_noWrap (by change 1 ≤ nw.toNat; omega)]; change nw.toNat - 1 = k'; omega
    have ho8 : (o + 8).toNat = o.toNat + 8 := ptr_add 8 8 (by omega)
    by_cases hFirst : x.toNat < (base + o).toNat + 8
    · have hOut : st'.mem x = (st.writeU64 (base + o) 0).mem x := by
        cases k' with
        | zero =>
          unfold Program.zeroWordsLoop at hrec
          have hnw0 : nw - 1 = 0 := UInt64.toNat_inj.mp hnw1
          simp only [hnw0, beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at hrec; rw [hrec.2]
        | succ _ =>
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
        rw [show base + (o + 8) = base + o + 8 from (u64_add_assoc base o 8).symm, ptr_add 8 8 (by have := x.toNat_lt; omega)]
      exact ih (o + 8) (nw - 1) hnw1 (by omega) (by omega) _ _ hrec x ⟨by omega, by unfold inSpanNat at hx; omega⟩

private theorem pubkeyCopy_ok_spec (dst src : Ptr) (s s' : SvmState)
    (hDstNW : dst.toNat + 32 ≤ 2 ^ 64) (_hSrcNW : src.toNat + 32 ≤ 2 ^ 64)
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.slot = s.slot ∧ (∀ x : UInt64, ¬ inSpanNat dst 32 x → s'.mem x = s.mem x) := by
  unfold pubkeyCopy at h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hl0, k0⟩; rcases (rawLoadU64_ok_iff ..).mp hl0 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp k0 with ⟨_, s1, hs1, k1⟩; rw [rawStoreU64_ok_iff] at hs1
  rcases (bind_ok_iff ..).mp k1 with ⟨_, _, hl1, k2⟩; rcases (rawLoadU64_ok_iff ..).mp hl1 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp k2 with ⟨_, s2, hs2, k3⟩; rw [rawStoreU64_ok_iff] at hs2
  rcases (bind_ok_iff ..).mp k3 with ⟨_, _, hl2, k4⟩; rcases (rawLoadU64_ok_iff ..).mp hl2 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp k4 with ⟨_, s3, hs3, k5⟩; rw [rawStoreU64_ok_iff] at hs3
  rcases (bind_ok_iff ..).mp k5 with ⟨_, _, hl3, k6⟩; rcases (rawLoadU64_ok_iff ..).mp hl3 with ⟨rfl, rfl⟩
  rw [rawStoreU64_ok_iff] at k6; subst k6 hs3 hs2 hs1
  have hd8 := ptr_add (b := dst) 8 8 (by omega); have hd16 := ptr_add (b := dst) 16 16 (by omega); have hd24 := ptr_add (b := dst) 24 24 (by omega)
  refine ⟨rfl, rfl, rfl, rfl, fun x hx => ?_⟩
  unfold inSpanNat at hx
  have hO : ∀ (a : SvmState) (p v : UInt64), p.toNat + 8 ≤ 2 ^ 64 → (x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) →
      (a.writeU64 p v).mem x = a.mem x := fun a p v hp hxo =>
    mem_writeU64_outside_span a p x v hp (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  rw [hO _ _ _ (by omega) (by omega), hO _ _ _ (by omega) (by omega), hO _ _ _ (by omega) (by omega), hO _ _ _ (by omega) (by omega)]

private theorem w64_mem_out {s s' : SvmState} {p v : UInt64} (x : UInt64) (h : s' = s.writeU64 p v)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hx : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) : s'.mem x = s.mem x := by
  subst h; exact mem_writeU64_outside_span s p x v hp (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)

private theorem w32_mem_out {s s' : SvmState} {p : UInt64} {v : UInt32} (x : UInt64) (h : s' = s.writeU32 p v)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hx : x.toNat < p.toNat ∨ p.toNat + 4 ≤ x.toNat) : s'.mem x = s.mem x := by
  subst h; exact mem_writeU32_outside s p x v hp (by unfold inSpan; have : (4 : UInt64).toNat = 4 := rfl; omega)

private theorem w16_mem_out {s s' : SvmState} {p : UInt64} {v : UInt16} (x : UInt64) (h : s' = s.writeU16 p v)
    (hp : p.toNat + 2 ≤ 2 ^ 64) (hx : x.toNat < p.toNat ∨ p.toNat + 2 ≤ x.toNat) : s'.mem x = s.mem x := by
  subst h; exact mem_writeU16_outside s p x v hp (by unfold inSpan; have : (2 : UInt64).toNat = 2 := rfl; omega)

private theorem w8_mem_out {s s' : SvmState} {p : UInt64} {v : UInt8} (x : UInt64) (h : s' = s.writeU8 p v)
    (hx : x.toNat ≠ p.toNat) : s'.mem x = s.mem x := by
  subst h; exact mem_writeU8_ne s p x v (fun he => hx (congrArg UInt64.toNat he))

private theorem w64_mem_out_off {s s' : SvmState} {base c v : UInt64} {len : Nat} (x : UInt64)
    (h : s' = s.writeU64 (base + c) v) (hNW : base.toNat + len ≤ 2 ^ 64) (hFit : c.toNat + 8 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have := u64_add_toNat_noWrap (a := base) (b := c) (by omega); exact w64_mem_out x h (by omega) (by omega)

private theorem w32_mem_out_off {s s' : SvmState} {base c : UInt64} {v : UInt32} {len : Nat} (x : UInt64)
    (h : s' = s.writeU32 (base + c) v) (hNW : base.toNat + len ≤ 2 ^ 64) (hFit : c.toNat + 4 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have := u64_add_toNat_noWrap (a := base) (b := c) (by omega); exact w32_mem_out x h (by omega) (by omega)

private theorem w16_mem_out_off {s s' : SvmState} {base c : UInt64} {v : UInt16} {len : Nat} (x : UInt64)
    (h : s' = s.writeU16 (base + c) v) (hNW : base.toNat + len ≤ 2 ^ 64) (hFit : c.toNat + 2 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have := u64_add_toNat_noWrap (a := base) (b := c) (by omega); exact w16_mem_out x h (by omega) (by omega)

private theorem w8_mem_out_off {s s' : SvmState} {base c : UInt64} {v : UInt8} {len : Nat} (x : UInt64)
    (h : s' = s.writeU8 (base + c) v) (hNW : base.toNat + len ≤ 2 ^ 64) (hFit : c.toNat + 1 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have := u64_add_toNat_noWrap (a := base) (b := c) (by omega); exact w8_mem_out x h (by omega)

private theorem not_inSpanNat_of_bounds {p x : UInt64} {n lo hi : Nat}
    (h1 : lo ≤ p.toNat) (h2 : p.toNat + n ≤ hi) (hx : x.toNat < lo ∨ hi ≤ x.toNat) : ¬ inSpanNat p n x := by
  intro h; unfold inSpanNat at h; omega

private theorem do_if_then2_jp_ok {c : Prop} [Decidable c] {m1 m2 : SolanaM Unit} {jp : Unit → SolanaM Unit}
    {s s' : SvmState} (h : (if c then (do m1; let __r ← m2; jp __r) else jp ()) s = .ok () s') :
    ∃ s1, (if c then (do m1; m2) else pure ()) s = .ok () s1 ∧ jp () s1 = .ok () s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    rcases (bind_ok_iff ..).mp h with ⟨⟨⟩, s1, h1, h2⟩; rcases (bind_ok_iff ..).mp h2 with ⟨⟨⟩, s2, h2a, h2b⟩
    exact ⟨s2, (bind_ok_iff ..).mpr ⟨(), s1, h1, h2a⟩, h2b⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

/-! #### 1.1 Unified `mkEmptyEventsSummary` (via `LeanSVM.Verify.HandlerFootprint`) -/

private theorem mktValueEvent_zero_of_unchanged {mKey : Pubkey} {a1 a2 : ChainAcct}
    (hPP : acctMktTotalPosPnl a2 = acctMktTotalPosPnl a1) (hRP : acctMktRealizedPool a2 = acctMktRealizedPool a1)
    (hFr : acctMktInsFronted a2 = acctMktInsFronted a1)
    (hOiL : acctMktOiLong a2 = acctMktOiLong a1) (hOiS : acctMktOiShort a2 = acctMktOiShort a1)
    (hRL : acctMktRawBasisLong a2 = acctMktRawBasisLong a1) (hRS : acctMktRawBasisShort a2 = acctMktRawBasisShort a1)
    (hAL : acctMktAdlLong a2 = acctMktAdlLong a1) (hAS : acctMktAdlShort a2 = acctMktAdlShort a1) :
    (MktValueEvent.zero mKey).valid a1 a2 := by
  unfold MktValueEvent.valid MktValueEvent.zero; dsimp only
  refine ⟨(fun h => by cases h), by rw [hPP, hRP, hFr]; omega,
    fun h => by unfold AdlScaleBound at h ⊢; rw [hOiL, hOiS, hRL, hRS, hAL, hAS]; exact h,
    fun h => by rw [hAL, hAS] at h; exact h.elim (absurd rfl) (absurd rfl),
    fun _ _ => by rw [hAL, hAS]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩

private theorem oracleClamp_of_unchanged_fields {m1 m2 : ChainAcct} {curSlot : UInt64}
    (hP : acctMktMarkPrice m2 = acctMktMarkPrice m1) (hKL : acctMktKLong m2 = acctMktKLong m1)
    (hKS : acctMktKShort m2 = acctMktKShort m1) :
    let effBps := effOracleMaxMoveBps (acctMktLastOracleSlot m1).toNat curSlot.toNat (acctMktMaxMoveBps m1).toNat
    let maxMove := mulDivNat (acctMktMarkPrice m1).toNat effBps BPS_DEN.toNat
    natAbsDiff (acctMktMarkPrice m2).toNat (acctMktMarkPrice m1).toNat ≤ maxMove ∧
    natAbsDiff (acctMktKLong m2).toNat (acctMktKLong m1).toNat ≤ maxMove ∧
    natAbsDiff (acctMktKShort m2).toNat (acctMktKShort m1).toNat ≤ maxMove ∧
    ((acctMktMarkPrice m2 ≠ acctMktMarkPrice m1 ∨ acctMktKLong m2 ≠ acctMktKLong m1 ∨
      acctMktKShort m2 ≠ acctMktKShort m1) →
      (acctMktLastOracleSlot m1).toNat < (acctMktLastOracleSlot m2).toNat ∧ acctMktLastOracleSlot m2 = curSlot) :=
  ⟨by rw [hP, natAbsDiff_self]; exact Nat.zero_le _, by rw [hKL, natAbsDiff_self]; exact Nat.zero_le _,
   by rw [hKS, natAbsDiff_self]; exact Nat.zero_le _,
   fun h => by rcases h with h | h | h; exact absurd hP h; exact absurd hKL h; exact absurd hKS h⟩

private abbrev EmptyEventsGoal (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState) : Prop :=
  ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
    sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
    (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧ (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
    (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 → acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
    (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 → ¬ isLiveMktAcct df.percProgId a2)

private theorem mkEmptyEventsSummary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (DirtyKeys : Pubkey → Prop) (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDexCons : ChainDexConserved df c → ChainDexConserved df (commitTx c metas signers sPost))
    (hDexFrz : DirtyKeys df.dexKey → ∀ a1 a2, c.accts df.dexKey = some a1 → (commitTx c metas signers sPost).accts df.dexKey = some a2 →
      isLiveDexAcct df.percProgId a1 → isLiveDexAcct df.percProgId a2 ∧ ∀ i, DexBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i)
    (hMktFrz : ∀ mKey a1 a2, DirtyKeys mKey → c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 → ∀ i, MktBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i)
    (hClosed : ∀ k a1, DirtyKeys k → c.accts k = some a1 → isClosedAcct df.percProgId a1 →
      ∃ a2, (commitTx c metas signers sPost).accts k = some a2 ∧ isClosedAcct df.percProgId a2)
    (hPflGate : ∀ pKey a1, DirtyKeys pKey → c.accts pKey = some a1 → isLivePflAcct df.percProgId a1 → acctPflOwner a1 ∉ signers →
      ∃ a2, (commitTx c metas signers sPost).accts pKey = some a2 ∧ isLivePflAcct df.percProgId a2 ∧
        acctPflOwner a2 = acctPflOwner a1 ∧ acctPflDex a2 = acctPflDex a1 ∧ acctPflMatcherCtx a2 = acctPflMatcherCtx a1)
    (hMaxFront : ∀ mKey a1 a2, DirtyKeys mKey → c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      ChainMktMaxFrontValid df.percProgId a1 → ChainMktMaxFrontValid df.percProgId a2)
    (hInsStep : ∀ mKey a1 a2, DirtyKeys mKey → c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      ChainMktMaxFrontValid df.percProgId a1 → MktInsStepLaw df.percProgId signers a1 a2)
    (hOracle : ∀ mKey m1 m2, DirtyKeys mKey → c.accts mKey = some m1 → (commitTx c metas signers sPost).accts mKey = some m2 →
      isLiveMktAcct df.percProgId m1 → isLiveMktAcct df.percProgId m2 → ChainMktAdlProRataInv df.percProgId m1 →
      (acctMktOiLong m1 ≠ 0 ∨ acctMktOiShort m1 ≠ 0 ∨ acctMktRawBasisLong m1 ≠ 0 ∨ acctMktRawBasisShort m1 ≠ 0) →
      let effBps := effOracleMaxMoveBps (acctMktLastOracleSlot m1).toNat c.slot.toNat (acctMktMaxMoveBps m1).toNat
      let maxMove := mulDivNat (acctMktMarkPrice m1).toNat effBps BPS_DEN.toNat
      natAbsDiff (acctMktMarkPrice m2).toNat (acctMktMarkPrice m1).toNat ≤ maxMove ∧
      natAbsDiff (acctMktKLong m2).toNat (acctMktKLong m1).toNat ≤ maxMove ∧ natAbsDiff (acctMktKShort m2).toNat (acctMktKShort m1).toNat ≤ maxMove ∧
      ((acctMktMarkPrice m2 ≠ acctMktMarkPrice m1 ∨ acctMktKLong m2 ≠ acctMktKLong m1 ∨ acctMktKShort m2 ≠ acctMktKShort m1) →
        (acctMktLastOracleSlot m1).toNat < (acctMktLastOracleSlot m2).toNat ∧ acctMktLastOracleSlot m2 = c.slot))
    (hNoBk : ∀ mKey a1 a2, DirtyKeys mKey → c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      ChainMktNoBankruptcyNoAdl df.percProgId a1 → ChainMktAdlProRataInv df.percProgId a1 → ChainMktNoBankruptcyNoAdl df.percProgId a2)
    (hAdlPr : ∀ mKey a1 a2, DirtyKeys mKey → c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      ChainMktNoBankruptcyNoAdl df.percProgId a1 → ChainMktAdlProRataInv df.percProgId a1 → ChainMktAdlProRataInv df.percProgId a2)
    (hMktVal : ∀ mKey a1 a2, DirtyKeys mKey → c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 → acctMktDex a1 = df.dexKey →
      ChainMktNoBankruptcyNoAdl df.percProgId a1 → ChainMktAdlProRataInv df.percProgId a1 → ChainMktMaxFrontValid df.percProgId a1 → (MktValueEvent.zero mKey).valid a1 a2)
    (hPflEv : ∀ u pKey, DirtyKeys pKey → ChainActivePflOk df u pKey c →
      ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey c (commitTx c metas signers sPost) signers ev)
    (hMktLife : ∀ m a1, DirtyKeys m → c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧ (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2) ∧
        (isLiveMktAcct df.percProgId a2 → acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 = 0))
    (hNoNoneMkt : ∀ m a2, DirtyKeys m → c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 → ¬ isLiveMktAcct df.percProgId a2) :
    EmptyEventsGoal df c metas signers sPost := by
  have hUnch : ∀ {k a1}, ¬ DirtyKeys k → c.accts k = some a1 → (commitTx c metas signers sPost).accts k = some a1 :=
    fun hd h1 => commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1
  exact ⟨{
    dexConservedPres := hDexCons
    dirtyKeys := dirtyKeysWithNew c metas DirtyKeys
    untouchedPres := fun _ hClean => commitTx_eq_of_not_dirtyKeysWithNew c metas signers ix df.percProgId sPost DirtyKeys hB hMem hClean
    dexBirthFrozen := fun a1 a2 h1 h2 hL => (Classical.em (DirtyKeys df.dexKey)).elim (fun hd => hDexFrz hd a1 a2 h1 h2 hL) (fun hd => by rw [hUnch hd h1] at h2; cases h2; exact ⟨hL, fun _ _ => rfl⟩)
    mktBirthFrozen := fun k a1 a2 h1 h2 h1L h2L => (Classical.em (DirtyKeys k)).elim (fun hd => hMktFrz k a1 a2 hd h1 h2 h1L h2L) (fun hd => by rw [hUnch hd h1] at h2; cases h2; exact fun _ _ => rfl)
    closedAbsorbing := fun k a1 h1 hCl => (Classical.em (DirtyKeys k)).elim (fun hd => hClosed k a1 hd h1 hCl) (fun hd => ⟨a1, hUnch hd h1, hCl⟩)
    pflOwnerGated := fun k a1 h1 hL hNS => (Classical.em (DirtyKeys k)).elim (fun hd => hPflGate k a1 hd h1 hL hNS) (fun hd => ⟨a1, hUnch hd h1, hL, rfl, rfl, rfl⟩)
    mktMaxFrontPres := fun k a1 a2 h1 h2 hMF => (Classical.em (DirtyKeys k)).elim (fun hd => hMaxFront k a1 a2 hd h1 h2 hMF) (fun hd => by rw [hUnch hd h1] at h2; cases h2; exact hMF)
    mktInsStep := fun k a1 a2 h1 h2 hMF => (Classical.em (DirtyKeys k)).elim (fun hd => hInsStep k a1 a2 hd h1 h2 hMF) (fun hd => by rw [hUnch hd h1] at h2; cases h2; exact mktInsStepLaw_of_unchanged rfl rfl)
    settleRecords := [], settleRecordsValid := (fun _ h => nomatch h), settleCrossMktIso := (fun _ h => nomatch h)
    oracleMarkClamped := fun k m1 m2 h1 h2 h1L h2L hA hNE => (Classical.em (DirtyKeys k)).elim (fun hd => hOracle k m1 m2 hd h1 h2 h1L h2L hA hNE) (fun hd => by rw [hUnch hd h1] at h2; cases h2; exact oracleClamp_of_unchanged_fields rfl rfl rfl)
    mktEvents := [], mktShortfallFromSettle := (fun _ h => nomatch h)
    mktNoBankruptcyNoAdlPres := fun k a1 a2 h1 h2 hNB hA => (Classical.em (DirtyKeys k)).elim (fun hd => hNoBk k a1 a2 hd h1 h2 hNB hA) (fun hd => by rw [hUnch hd h1] at h2; cases h2; exact hNB)
    mktAdlProRataPres := fun k a1 a2 h1 h2 hNB hA => (Classical.em (DirtyKeys k)).elim (fun hd => hAdlPr k a1 a2 hd h1 h2 hNB hA) (fun hd => by rw [hUnch hd h1] at h2; cases h2; exact hA)
    mktValueConserved := fun k a1 a2 h1 h2 h1L h2L hD hNB hA hMF =>
      (Classical.em (DirtyKeys k)).elim (fun hd => ⟨MktValueEvent.zero k, Or.inr rfl, rfl, hMktVal k a1 a2 hd h1 h2 h1L h2L hD hNB hA hMF⟩)
        (fun hd => by rw [hUnch hd h1] at h2; cases h2; exact ⟨MktValueEvent.zero k, Or.inr rfl, rfl, MktValueEvent.zero_valid k a1⟩)
    pflBoundedEvent := fun u k hOk =>
      (Classical.em (DirtyKeys k)).elim (fun hd => hPflEv u k hd hOk)
        (fun hd => by rcases hOk with ⟨a1, h1, hL, hD, hO⟩; exact ⟨.noop, ⟨a1, a1, h1, hUnch hd h1, hL, hL, hD, hO, rfl, rfl, allLegsBytesEq_refl a1⟩⟩)
  }, rfl, rfl,
    fun m a1 h1 hL1 => (Classical.em (DirtyKeys m)).elim (fun hd => by obtain ⟨a2, h2, hLC, _⟩ := hMktLife m a1 hd h1 hL1; exact ⟨a2, h2, hLC⟩) (fun hd => ⟨a1, hUnch hd h1, Or.inl hL1⟩),
    fun m a1 a2 h1 h2 hL1 hL2 hD1 hD2 => (Classical.em (DirtyKeys m)).elim (fun hd => by obtain ⟨a2', h2', _, hDef⟩ := hMktLife m a1 hd h1 hL1; rw [h2'] at h2; cases h2; exact hD2 (hDef hL2 hD1)) (fun hd => by rw [hUnch hd h1] at h2; cases h2; exact hD2 hD1),
    fun m a2 hNone h2 hL2 => (Classical.em (DirtyKeys m)).elim (fun hd => hNoNoneMkt m a2 hd hNone h2 hL2)
      (fun hd => by have h1 := commitTx_not_dirtyKey_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h2 (by rw [hL2.2.1]; decide); rw [hNone] at h1; cases h1)⟩

/-! #### 1.2 `serializeTx` Non-Dup Slot Geometry & Checked Account Bridges -/

private theorem slot_nonDup_data_spanValid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {len : UInt64} (hSz : (c.acctOrEmpty (metas[i]'hi).key).data.size = len.toNat) :
    SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) len := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact ⟨by have := hI.1; omega, by have := hI.2.1; rw [hSz] at this; omega⟩

private theorem slot_data_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {n : Nat} (hn : n ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) (x : UInt64)
    (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) n x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega

private theorem slot_data_span_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) (x : UInt64)
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + off) w x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  have hOff := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) (b := off) (by have := hI.2.1; omega)
  unfold inSpan at hx; unfold inSlotFull inSpanNat; omega

private theorem slot_hdr_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {off : UInt64} {n : Nat} (hFit : off.toNat + n ≤ 88) (x : UInt64)
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + off) n x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hOff := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (b := off) (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega

private theorem slot_lamports_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length) (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) (x : UInt64) (hx : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accLamportsOffset) 8 x) : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x :=
  slot_hdr_in_full (progId := progId) hB hi hnd (by decide) x hx

private theorem slot_owner_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length) (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) (x : UInt64) (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 40) 32 x) : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x :=
  slot_hdr_in_full (progId := progId) hB hi hnd (by decide) x hx

private theorem slot_dataLen_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length) (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) (x : UInt64) (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 80) 8 x) : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x :=
  slot_hdr_in_full (progId := progId) hB hi hnd (by decide) x hx

private theorem slot_realloc_data_in_full {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length) (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false) (n : Nat) (hn : n ≤ ABI.maxPermittedDataIncrease.toNat) (x : UInt64) (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) n x) : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega

private theorem slot_checked_fresh4 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length) (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {exactLen : UInt64} (hLenGe4 : 4 ≤ exactLen.toNat) (hChk : Program.checkFreshAccount (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) exactLen (serializeTx c metas signers ix progId) = .ok () (serializeTx c metas signers ix progId)) :
    metaIsWritable metas (metas[i]'hi).key = true ∧ ∃ a : ChainAcct, c.accts (metas[i]'hi).key = some a ∧ a.owner = progId ∧ a.data.size = exactLen.toNat ∧ acctMagic a = 0 := by
  rcases (prog_checkFreshAccount_ok_iff ..).mp hChk with ⟨hW, hOwn, hLen, hMag, _⟩
  obtain ⟨a, ha, hAown, hAsz, hAmag, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB hi hnd hLenGe4 ((prog_checkOwnedMagic_ok_iff ..).mpr ⟨hOwn, hLen, hMag, rfl⟩)
  exact ⟨metaIsWritable_of_slot_writable c metas signers ix progId hB hi hnd hW, a, ha, hAown, hAsz, hAmag⟩

private theorem slot_byte_eq_of_mem_agree {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {k : Pubkey} {a aPost : ChainAcct} {j : Nat} (hB : AgaveTxBounds c metas signers ix) (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) (hOld : c.accts k = some a)
    (hPostByte : ∀ i : Nat, i < a.data.size → byteArrayRead aPost.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    {i : Nat} (hi : i < a.data.size) (hMemEq : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) =
      (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i)) :
    byteArrayRead aPost.data i = byteArrayRead a.data i := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hPre := serializeTx_slot_readU8 c metas signers ix progId hB hj hnd i (by rw [hOr]; exact hi)
  rw [hOr] at hPre; rw [hPostByte i hi, hMemEq]; exact hPre

private theorem readU64_zero_of_zero_bytes {s : SvmState} {p : Ptr}
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hz : ∀ x : UInt64, inSpanNat p 8 x → s.mem x = 0) : s.readU64 p = 0 := by
  rw [readU64_eq_of_mem_agree (s2 := SvmState.empty) hp (fun x hx => hz x hx)]
  simp only [SvmState.readU64, SvmState.readU32, SvmState.empty]; decide

private theorem not_live_of_magic0 (progId : Pubkey) {a : ChainAcct} (h : acctMagic a = 0) :
    ¬ isLiveDexAcct progId a ∧ ¬ isLiveMktAcct progId a ∧ ¬ isLivePflAcct progId a ∧ ¬ isClosedAcct progId a :=
  ⟨fun hL => absurd (h.symm.trans hL.2.2) (by decide), fun hL => absurd (h.symm.trans hL.2.2) (by decide),
   fun hL => absurd (h.symm.trans hL.2.2) (by decide), fun hL => absurd (h.symm.trans hL.2.2) (by decide)⟩

private theorem not_live_of_size0 (progId : Pubkey) {a : ChainAcct} (h : a.data.size = 0) :
    ¬ isLiveDexAcct progId a ∧ ¬ isLiveMktAcct progId a ∧ ¬ isLivePflAcct progId a ∧
    ¬ isClosedAcct progId a ∧ ¬ a.isInitSplTokenV1 :=
  ⟨fun hD => by have := hD.2.1; rw [h] at this; exact absurd this (by decide),
   fun hM => by have := hM.2.1; rw [h] at this; exact absurd this (by decide),
   fun hP => by have := hP.2.1; rw [h] at this; exact absurd this (by decide),
   fun hC => by have := hC.2.1; rw [h] at this; exact absurd this (by decide),
   fun hS => by have := hS.2.1; rw [h] at this; exact absurd this (by decide)⟩

private theorem spl_slot_size_eq
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hDL : (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165) :
    (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj); have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have h1 := congrArg UInt64.toNat (hI.2.2.2.2.2.2.1.symm.trans hDL)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1; exact h1

private theorem slot_hdr_agree_of_memOut {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hHdr : ∀ x : UInt64, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 40) 48 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
    (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hnd
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 40 40 (by have := hI.2.1; omega)
  have h80 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) 80 80 (by have := hI.2.1; omega)
  exact ⟨fun x hx => hHdr x (by unfold inSpanNat at hx ⊢; omega), fun x hx => hHdr x (by unfold inSpanNat at hx ⊢; omega)⟩

private abbrev SplCpiFrame (s0 s1 : SvmState) (src dst : AccountView) (wSrc : UInt64 := 65) : Prop :=
  ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ inSpan (AccountView.dataPtr src + 64) wSrc x → ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
    ¬ inSpan (src + ABI.accLamportsOffset) 8 x → ¬ inSpan (dst + ABI.accLamportsOffset) 8 x → s1.mem x = s0.mem x

private abbrev SplCpiTail (s0 s1 : SvmState) (src dst auth : AccountView) (amt : UInt64) : Prop :=
  (readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth ∨ s0.readU32 (AccountView.dataPtr src + 72) = 1) ∧
  amt.toNat ≤ (s0.readU64 (AccountView.dataPtr src + 64)).toNat ∧ (s0.readU64 (AccountView.dataPtr dst + 64)).toNat + amt.toNat < 2 ^ 64 ∧
  s1.readU64 (AccountView.dataPtr src + 64) = s0.readU64 (AccountView.dataPtr src + 64) - amt ∧
  s1.readU64 (AccountView.dataPtr dst + 64) = s0.readU64 (AccountView.dataPtr dst + 64) + amt ∧
  SplCpiFrame s0 s1 src dst ∧
  (s0.readU32 (AccountView.dataPtr src + 72) = 0 → readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth ∧ SplCpiFrame s0 s1 src dst 8)

/-! ===========================================================================
    SECTION 2: COMPACT UNIFIED CPI SPECS (`tokenTransferChecked*`, `systemTransfer`)
    (Handles BOTH non-native & native wSOL + `delOpt ∈ {0,1}`; Op 0 vault creation
     reuses `LeanSVM.Verify.SplTokenSpecs` directly!)
    =========================================================================== -/

private theorem memReadBytes_add (mem : UInt64 → UInt8) (p : UInt64) :
    ∀ n m : Nat, memReadBytes mem p (n + m) = memReadBytes mem p n ++ memReadBytes mem (p + UInt64.ofNat n) m
  | 0, _ => by simp [memReadBytes]
  | n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by omega]; simp only [memReadBytes, List.cons_append, memReadBytes_add mem (p + 1) n m]
    congr 2; rw [u64_add_assoc]; congr 1; apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat']; omega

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
  have hLo : (memReadU64 mem p).toUInt32 = memReadU32 mem p := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i h; simp [memReadU64, h]
  have hHi : (memReadU64 mem p >>> 32).toUInt32 = memReadU32 mem (p + 4) := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i h
    simp [memReadU64, h, show ¬ (32 + i < 32) by omega, show 32 + i < 64 by omega]
  have hs : ∀ (v : UInt64),
      v.toUInt8 = v.toUInt32.toUInt8 ∧ (v >>> 8).toUInt8 = (v.toUInt32 >>> 8).toUInt8 ∧
      (v >>> 16).toUInt8 = (v.toUInt32 >>> 16).toUInt8 ∧ (v >>> 24).toUInt8 = (v.toUInt32 >>> 24).toUInt8 ∧
      (v >>> 32).toUInt8 = (v >>> 32).toUInt32.toUInt8 ∧ (v >>> 40).toUInt8 = ((v >>> 32).toUInt32 >>> 8).toUInt8 ∧
      (v >>> 48).toUInt8 = ((v >>> 32).toUInt32 >>> 16).toUInt8 ∧ (v >>> 56).toUInt8 = ((v >>> 32).toUInt32 >>> 24).toUInt8 := fun v => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
            show 32 + (8 + i) = 40 + i by omega, show 32 + (16 + i) = 48 + i by omega, show 32 + (24 + i) = 56 + i by omega])
  have hS := hs (memReadU64 mem p)
  have hbL := byte_of_u32 (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3))
  have hbH := byte_of_u32 (mem (p + 4)) (mem (p + 5)) (mem (p + 6)) (mem (p + 7))
  simp only [memReadBytes, u64ToLeBytes, u64_add_assoc]
  rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2, hLo, hHi]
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

/-- Complete `defaultCpiHandler` `TransferChecked` (op 12) spec covering BOTH non-native & native wSOL
    AND both `delOpt = 0` & `delOpt = 1`. -/
private theorem defaultCpiHandler_splTransferChecked_both_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64) (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDisjSD : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8)
    (hDisjSL_SD : spansDisjoint src.lamportsPtr 8 (src.dataPtr + 64) 8)
    (hDisjSL_DD : spansDisjoint src.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hDisjDL_SD : spansDisjoint dst.lamportsPtr 8 (src.dataPtr + 64) 8)
    (hDisjDL_DD : spansDisjoint dst.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧ cpiCalleeIsWritable mem inv 2 dst = true ∧
    cpiCalleeIsSigner mem inv 3 auth = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧ memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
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
  have hGen := defaultCpiHandler_splTransferChecked_general_frame mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk hSrcDNW hDstDNW hSrcLNW hDstLNW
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
      have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 && memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c && memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by rw [hw0, hw1, hw2, hw3]; decide
      have hLen1 : ¬ (inv.dataLen < 1) := fun h => by
        have := UInt64.lt_iff_toNat_lt.mp h; have := UInt64.le_iff_toNat_le.mp hLen; have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
      have hLen10 : ¬ (inv.dataLen < 10) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; have := UInt64.le_iff_toNat_le.mp hLen; omega
      unfold defaultCpiHandler at hOk
      simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
        show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
      by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
          mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
          !memEq32 mem src.dataPtr mint.keyPtr) = true
      · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
      · simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
        let amt := memReadU64 mem (inv.dataPtr + 1)
        let isDel := !memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
          memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
        let m0 := if isDel then let newDel := memReadU64 mem (src.dataPtr + 121) - amt
          let md := memWriteU64 mem (src.dataPtr + 121) newDel; if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md else mem
        let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
        let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
        let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
        by_cases h1 : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
            cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
            memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
            (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
            memEq32 mem src.dataPtr dst.dataPtr)) = true
        · simp only [h1, ↓reduceIte] at hOk; cases hOk
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hOk
          by_cases h2 : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
          · simp only [h2, ↓reduceIte] at hOk; cases hOk
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hOk
            by_cases h3 : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr && !isDel) = true
            · simp only [isDel, amt] at h3; simp only [h3, ↓reduceIte] at hOk; cases hOk
            · simp only [isDel, amt] at h3; simp only [h3, Bool.false_eq_true, ↓reduceIte] at hOk
              by_cases h4 : (memReadU64 mem (src.dataPtr + 64) < amt)
              · simp only [amt] at h4; simp only [h4, ↓reduceIte] at hOk; cases hOk
              · simp only [amt] at h4; simp only [h4, hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
                have hNatT : (memReadU32 mem (src.dataPtr + 109) != 0) = true := bne_iff_ne.mpr hNN
                change (if dstAmt + amt < dstAmt then (1, mem)
                  else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
                    if (decide (memReadU64 m2 src.lamportsPtr < amt) || decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true then (1, mem)
                    else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt)) dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt))
                  else (0, m2)) = (0, mem') at hOk
                by_cases hOv : dstAmt + amt < dstAmt
                · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
                · simp -zeta only [hOv, hNatT, ↓reduceIte] at hOk
                  by_cases hLamBad : (decide (memReadU64 m2 src.lamportsPtr < amt) || decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true
                  · simp -zeta only [hLamBad, ↓reduceIte] at hOk; cases hOk
                  · simp -zeta only [hLamBad, Bool.false_eq_true, ↓reduceIte] at hOk
                    injection hOk with _ hm'; subst hm'
                    have hSD8 : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 := by
                      unfold spansDisjoint at hDisjSD ⊢; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
                    have hDstEq : dstAmt = memReadU64 mem (dst.dataPtr + 64) := by
                      show memReadU64 m1 (dst.dataPtr + 64) = _
                      rw [memReadU64_writeU64_disjoint m0 _ _ _ (by omega) hDstDNW hSD8]
                      show memReadU64 m0 (dst.dataPtr + 64) = _
                      by_cases hD : isDel = true
                      · simp only [m0, hD, ↓reduceIte]
                        have hS72 : (src.dataPtr + 72).toNat = (src.dataPtr + 64).toNat + 8 := by rw [show src.dataPtr + 72 = (src.dataPtr + 64) + 8 by rw [u64_add_assoc]; rfl, ptr_add 8 8 (by omega)]
                        have hS121 : (src.dataPtr + 121).toNat = (src.dataPtr + 64).toNat + 57 := by rw [show src.dataPtr + 121 = (src.dataPtr + 64) + 57 by rw [u64_add_assoc]; rfl, ptr_add 57 57 (by omega)]
                        have hMd := memReadU64_writeU64_disjoint mem (src.dataPtr + 121) (dst.dataPtr + 64) (memReadU64 mem (src.dataPtr + 121) - amt) (by omega) hDstDNW
                          (by unfold spansDisjoint at hDisjSD ⊢; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
                        split
                        · rw [memReadU64_eq_readU64 (s := { SvmState.empty with mem := memZeroBytes _ (src.dataPtr + 72) 36 }),
                              readU64_eq_of_mem_agree (s1 := { SvmState.empty with mem := memZeroBytes _ (src.dataPtr + 72) 36 })
                                (s2 := { SvmState.empty with mem := memWriteU64 mem (src.dataPtr + 121) (memReadU64 mem (src.dataPtr + 121) - amt) }) hDstDNW
                                (fun x hx => memZeroBytes_outside _ _ x 36 (by omega) (by unfold inSpanNat at hx ⊢; unfold spansDisjoint at hDisjSD; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))]
                          exact hMd
                        · exact hMd
                      · simp [m0, hD]
                    have hNoOvNat : (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 := by
                      rw [hDstEq] at hOv; exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hOv)
                    refine ⟨hNoOvNat, ?_, ?_, fun hDel0 x hx1 hx2 hx3 hx4 => ?_⟩
                    · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW (by omega) hDisjDL_SD,
                          memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW (by omega) hDisjSL_SD,
                          memReadU64_writeU64_disjoint m1 _ _ _ hDstDNW (by omega) (spansDisjoint_symm hSD8), memReadU64_writeU64_same]
                    · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW hDstDNW hDisjDL_DD,
                          memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW hDstDNW hDisjSL_DD, memReadU64_writeU64_same, hDstEq]
                    · have hDelF : isDel = false := by simp [isDel, hDel0]
                      rw [memWriteU64_outside _ _ x _ hDstLNW hx4, memWriteU64_outside _ _ x _ hSrcLNW hx3]
                      change memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt) x = mem x
                      rw [memWriteU64_outside _ _ x _ hDstDNW hx2]
                      change memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt) x = mem x
                      rw [memWriteU64_outside _ _ x _ (by omega) hx1]; change m0 x = mem x; simp [m0, hDelF]
  exact ⟨hW0, hW2, hS3, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hAuth, hAmtLe,
    hNatSpec.1, hNatSpec.2.1, hNatSpec.2.2.1, hGenFrame, fun hDel0 => ⟨hAuth.resolve_right (by rw [hDel0]; decide), hNatSpec.2.2.2 hDel0⟩⟩

private def decodeOneCpiInfo (mem : UInt64 → UInt8) (p : UInt64) : CpiAccountInfo :=
  { infoPtr := p, keyPtr := memReadU64 mem p, lamportsPtr := memReadU64 mem (p + 8),
    dataLen := memReadU64 mem (p + 16), dataPtr := memReadU64 mem (p + 24),
    ownerPtr := memReadU64 mem (p + 32), isSigner := mem (p + 48) != 0, isWritable := mem (p + 49) != 0 }

private theorem signedBySeeds_of_cpi_nonSigner {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {idx : Nat} {info : CpiAccountInfo} (hF : info.isSigner = false)
    (hS : cpiCalleeIsSigner mem inv idx info = true) :
    cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = true := by
  unfold cpiCalleeIsSigner at hS
  split at hS; · cases hS
  simp only [hF, Bool.false_or] at hS
  cases hm : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
  | none => simp [hm] at hS
  | some m => simp only [hm, Bool.and_eq_true] at hS; exact hS.2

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
    (s0 sAcc sPost : SvmState) (hSpLo : 344 ≤ sAcc.stackSp.toNat) (hSpHi : sAcc.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : sAcc.cpiHandler = defaultCpiHandler) (hCaller : sAcc.callerProgramId = s0.callerProgramId)
    (hA0 : sAcc.readU64 accs4Ptr = src) (hA1 : sAcc.readU64 (accs4Ptr + 8) = mint)
    (hA2 : sAcc.readU64 (accs4Ptr + 16) = dst) (hA3 : sAcc.readU64 (accs4Ptr + 24) = auth)
    (hOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sAcc.mem x = s0.mem x)
    (hTok : accKey s0 tokProg = splTokenProgId) (hSrcNeDst : accKey s0 src ≠ accKey s0 dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 253 < 2 ^ 64) (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 253 < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64) (hAuthOk : ACC_MEM_LO.toNat ≤ auth.toNat ∧ auth.toNat + 88 < 2 ^ 64)
    (hDisj : src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat)
    (hOk : mirrorExecXfer tokProg accs4Ptr amt dec signersPtr sAcc = .ok () sPost) :
    let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
    let buf := sAcc.stackSp - 344
    sPost.cpiHandler = defaultCpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧ StackStep sAcc sPost 344 ∧
    accOwner s0 src = splTokenProgId ∧ accOwner s0 dst = splTokenProgId ∧
    s0.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s0.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s0.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    (s0.mem (auth + ABI.accIsSignerOffset) ≠ 0 ∨
      ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat buf 344 x → sPrep.mem x = sAcc.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr auth) signersPtr signersLen = true) ∧
    SplCpiTail s0 sPost src dst auth amt := by
  unfold mirrorExecXfer at hOk
  have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk; have hOk := bind_loadU64_ok hOk
  rw [u64_add_0, hA0, hA1, hA2, hA3] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨b, _, hAl, hOk⟩
  rw [stackAlloc_ok_iff, show ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 by decide] at hAl; rcases hAl with ⟨hbEq, rfl⟩
  have hbNat : b.toNat = sAcc.stackSp.toNat - 344 := by rw [hbEq]; exact u64_sub_toNat_noWrap (by change 344 ≤ sAcc.stackSp.toNat; omega)
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hbHi : b.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD0, hD0, hOk⟩; rw [storeU8_ok_iff] at hD0
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD1, hD1, hOk⟩; rw [storeU64_ok_iff] at hD1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD2, hD2, hOk⟩; rw [storeU8_ok_iff] at hD2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM0, hM0, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM2, hM2, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sM3, hM3, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI0, hI0, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI2, hI2, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, sI3, hI3, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, _, hSys, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hEqP⟩; subst hEqP; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 32 = 72 from rfl,
    show (40 : UInt64) + 48 = 88 from rfl, show (104 : UInt64) + 56 = 160 from rfl,
    show (104 : UInt64) + 112 = 216 from rfl, show (104 : UInt64) + 168 = 272 from rfl] at hM1 hM2 hM3 hI1 hI2 hI3
  have hP : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 344 → (b + c).toNat = b.toNat + n :=
    fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hS_M0 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [hP 40 40 rfl (by decide)]; omega) hM0
  have hS_M1 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [hP 56 56 rfl (by decide)]; omega) hM1
  have hS_M2 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [hP 72 72 rfl (by decide)]; omega) hM2
  have hS_M3 := writeMeta_ok_spec _ _ _ _ _ _ (by rw [hP 88 88 rfl (by decide)]; omega) hM3
  have hS_I0 := writeAccountInfo_ok_spec _ _ _ _ (by rw [hP 104 104 rfl (by decide)]; omega) hI0
  have hS_I1 := writeAccountInfo_ok_spec _ _ _ _ (by rw [hP 160 160 rfl (by decide)]; omega) hI1
  have hS_I2 := writeAccountInfo_ok_spec _ _ _ _ (by rw [hP 216 216 rfl (by decide)]; omega) hI2
  have hS_I3 := writeAccountInfo_ok_spec _ _ _ _ (by rw [hP 272 272 rfl (by decide)]; omega) hI3
  have hS_Ix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hSub : ∀ (c : UInt64) (len : Nat) (x : UInt64), c.toNat + len ≤ 344 → ¬ inSpanNat b 344 x → ¬ inSpanNat (b + c) len x :=
    fun c len x _ hx hin => hx ⟨by have := hin.1; rw [hP c c.toNat rfl (by omega)] at this; omega,
      by have := hin.2; rw [hP c c.toNat rfl (by omega)] at this; omega⟩
  have h328 := hP 328 328 rfl (by decide)
  have h329 : (b + 328 + 1).toNat = b.toNat + 329 := by rw [ptr_add 1 1 (by omega), h328]
  have h337 : (b + 328 + 9).toNat = b.toNat + 337 := by rw [ptr_add 9 9 (by omega), h328]
  have hWData : ∀ x, ¬ inSpanNat (b + 328) 10 x → sD2.mem x = sAcc.mem x := fun x hx => by
    rw [w8_mem_out x hD2 (fun he => hx ⟨by rw [he, h337, h328]; omega, by rw [he, h337, h328]; omega⟩),
        w64_mem_out x hD1 (by omega) (by unfold inSpanNat at hx; rw [h329, h328] at *; omega),
        w8_mem_out x hD0 (by rw [u64_add_0]; intro he; exact hx ⟨by rw [he]; omega, by rw [he]; omega⟩)]
  have hPrepOut : ∀ x, ¬ inSpanNat b 344 x → sPrep.mem x = sAcc.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hSub 272 51 x (by decide) hx), hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hSub 216 51 x (by decide) hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hSub 160 51 x (by decide) hx), hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hSub 104 51 x (by decide) hx),
        hS_M3.2.2.2.2.2.2.2 x (hSub 88 10 x (by decide) hx), hS_M2.2.2.2.2.2.2.2 x (hSub 72 10 x (by decide) hx),
        hS_M1.2.2.2.2.2.2.2 x (hSub 56 10 x (by decide) hx), hS_M0.2.2.2.2.2.2.2 x (hSub 40 10 x (by decide) hx),
        hWData x (hSub 328 10 x (by decide) hx)]
  have hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx => (hPrepOut x (by unfold inSpanNat; omega)).trans (hOutAcc x hx)
  have hStepAbv : ∀ (st1 st2 : SvmState) (c : UInt64) (len : Nat), c.toNat + len ≤ 344 →
      (∀ x, ¬ inSpanNat (b + c) len x → st2.mem x = st1.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st1.mem x = s0.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st2.mem x = s0.mem x) := fun _ _ c _ _ h1 h2 x hx => by
    rw [h1 x fun hin => by unfold inSpanNat at hin; rw [hP c c.toNat rfl (by omega)] at hin; omega]; exact h2 x hx
  have hAbvM3 := hStepAbv _ _ 88 10 (by decide) hS_M3.2.2.2.2.2.2.2 (hStepAbv _ _ 72 10 (by decide) hS_M2.2.2.2.2.2.2.2
    (hStepAbv _ _ 56 10 (by decide) hS_M1.2.2.2.2.2.2.2 (hStepAbv _ _ 40 10 (by decide) hS_M0.2.2.2.2.2.2.2
      (fun x hx => (hWData x (by unfold inSpanNat; rw [h328]; omega)).trans (hOutAcc x hx)))))
  have hAbvI0 := hStepAbv _ _ 104 51 (by decide) hS_I0.2.2.2.2.2.2.2.2.2.2.2 hAbvM3
  have hAbvI1 := hStepAbv _ _ 160 51 (by decide) hS_I1.2.2.2.2.2.2.2.2.2.2.2 hAbvI0
  have hAbvI2 := hStepAbv _ _ 216 51 (by decide) hS_I2.2.2.2.2.2.2.2.2.2.2.2 hAbvI1
  have hPrepMeta : sPrep.stackSp = b ∧ sPrep.cpiHandler = defaultCpiHandler ∧ sPrep.callerProgramId = s0.callerProgramId :=
    ⟨by rw [hS_Ix.1, hS_I3.1, hS_I2.1, hS_I1.1, hS_I0.1, hS_M3.1, hS_M2.1, hS_M1.1, hS_M0.1, hD2, hD1, hD0]; rfl,
     by rw [hS_Ix.2.1, hS_I3.2.1, hS_I2.2.1, hS_I1.2.1, hS_I0.2.1, hS_M3.2.1, hS_M2.2.1, hS_M1.2.1, hS_M0.2.1, hD2, hD1, hD0]; exact hCpi,
     by rw [hS_Ix.2.2.1, hS_I3.2.2.1, hS_I2.2.2.1, hS_I1.2.2.1, hS_I0.2.2.1, hS_M3.2.2.1, hS_M2.2.2.1, hS_M1.2.2.1, hS_M0.2.2.1, hD2, hD1, hD0]; exact hCaller⟩
  obtain ⟨_, _, _, propMem, hCall, hSpP, hCpiP, hCallerP, _, hMemP⟩ := sysInvokeSignedC_ok0_elim b (b + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep sPost hSys
  rw [hPrepMeta.2.1] at hCall
  let inv := decodeCpiInvocation sPrep.mem b (b + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sPrep.callerProgramId sPrep.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := by change memReadU64 sPrep.mem b = _; rw [memReadU64_eq_readU64]; exact hS_Ix.2.2.2.2.1
  have hInvData : inv.dataPtr = b + 328 := by change memReadU64 sPrep.mem (b + 24) = _; rw [memReadU64_eq_readU64]; exact hS_Ix.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 10 := by change memReadU64 sPrep.mem (b + 32) = _; rw [memReadU64_eq_readU64]; exact hS_Ix.2.2.2.2.2.2.2.2.1
  have hRSub : ∀ (c1 : UInt64) (l1 : Nat) (c2 : UInt64) (l2 : Nat), c1.toNat + l1 ≤ 344 → c2.toNat + l2 ≤ 344 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) → ∀ x, inSpanNat (b + c1) l1 x → ¬ inSpanNat (b + c2) l2 x :=
    fun c1 l1 c2 l2 _ _ hd x hx hin => by unfold inSpanNat at hx hin; rw [hP c1 c1.toNat rfl (by omega)] at hx; rw [hP c2 c2.toNat rfl (by omega)] at hin; omega
  have hDataEq : ∀ x, inSpanNat (b + 328) 10 x → sPrep.mem x = sD2.mem x := fun x hx => by
    rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [h328] at hx; omega),
        hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 272 51 (by decide) (by decide) (by decide) x hx),
        hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 216 51 (by decide) (by decide) (by decide) x hx),
        hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 160 51 (by decide) (by decide) (by decide) x hx),
        hS_I0.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 328 10 104 51 (by decide) (by decide) (by decide) x hx),
        hS_M3.2.2.2.2.2.2.2 x (hRSub 328 10 88 10 (by decide) (by decide) (by decide) x hx),
        hS_M2.2.2.2.2.2.2.2 x (hRSub 328 10 72 10 (by decide) (by decide) (by decide) x hx),
        hS_M1.2.2.2.2.2.2.2 x (hRSub 328 10 56 10 (by decide) (by decide) (by decide) x hx),
        hS_M0.2.2.2.2.2.2.2 x (hRSub 328 10 40 10 (by decide) (by decide) (by decide) x hx)]
  have hOp12 : sPrep.mem inv.dataPtr = 12 := by
    rw [hInvData, hDataEq _ ⟨Nat.le_refl _, by omega⟩,
        w8_mem_out _ hD2 (by rw [h328, h337]; omega),
        w64_mem_out _ hD1 (by omega) (by rw [h328, h329]; omega), hD0, u64_add_0, mem_writeU8_same]
  have hAmt : memReadU64 sPrep.mem (inv.dataPtr + 1) = amt := by
    rw [hInvData, memReadU64_eq_readU64, readU64_eq_of_mem_agree (s2 := sD1) (by omega) (fun x hx => by
      rw [hDataEq x (by unfold inSpanNat at hx ⊢; rw [h329, h328] at *; omega),
          w8_mem_out x hD2 (by unfold inSpanNat at hx; rw [h337, h329] at *; omega)]), hD1, SvmState.readU64_writeU64_same]
  have hMkInfo : ∀ (stI : SvmState) (c : UInt64) (acc : AccountView), c.toNat + 56 ≤ 328 →
      (∀ x, inSpanNat (b + c) 51 x → sPrep.mem x = stI.mem x) →
      stI.readU64 (b + c) = AccountView.keyPtr acc → stI.readU64 (b + c + 8) = acc + ABI.accLamportsOffset →
      stI.readU64 (b + c + 16) = s0.readU64 (acc + ABI.accDataLenOffset) →
      stI.readU64 (b + c + 24) = AccountView.dataPtr acc → stI.readU64 (b + c + 32) = AccountView.ownerPtr acc →
      stI.mem (b + c + 48) = s0.mem (acc + ABI.accIsSignerOffset) → stI.mem (b + c + 49) = s0.mem (acc + ABI.accIsWritableOffset) →
      decodeOneCpiInfo sPrep.mem (b + c) =
        ({ infoPtr := b + c, keyPtr := AccountView.keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
           dataLen := s0.readU64 (acc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr acc, ownerPtr := AccountView.ownerPtr acc,
           isSigner := s0.mem (acc + ABI.accIsSignerOffset) != 0, isWritable := s0.mem (acc + ABI.accIsWritableOffset) != 0 } : CpiAccountInfo) := by
    intro stI c acc hc hEq h0 h8 h16 h24 h32 h48 h49
    have hbc := hP c c.toNat rfl (by omega)
    have hR : ∀ o : UInt64, o.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (b + c + o) = stI.readU64 (b + c + o) := fun o ho => by
      have hbo := u64_add_toNat_noWrap (a := b + c) (b := o) (by omega)
      rw [memReadU64_eq_readU64]; exact readU64_eq_of_mem_agree (by omega) fun x hx => hEq x (by unfold inSpanNat at hx ⊢; omega)
    unfold decodeOneCpiInfo
    rw [show memReadU64 sPrep.mem (b + c) = stI.readU64 (b + c) from by simpa [u64_add_0] using hR 0 (by decide),
        hR 8 (by decide), hR 16 (by decide), hR 24 (by decide), hR 32 (by decide),
        hEq _ (by unfold inSpanNat; rw [ptr_add 48 48 (by omega)]; omega),
        hEq _ (by unfold inSpanNat; rw [ptr_add 49 49 (by omega)]; omega), h0, h8, h16, h24, h32, h48, h49]
  have hAccH : ∀ (st : SvmState) (acc : AccountView), ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → st.mem x = s0.mem x) →
      st.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset) ∧
      st.mem (acc + ABI.accIsSignerOffset) = s0.mem (acc + ABI.accIsSignerOffset) ∧
      st.mem (acc + ABI.accIsWritableOffset) = s0.mem (acc + ABI.accIsWritableOffset) := fun st acc hL hNW hA =>
    ⟨readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by omega)]; omega) (fun x hx => hA x (by unfold inSpanNat at hx; rw [ptr_add ABI.accDataLenOffset 80 (by omega)] at hx; omega)),
     hA _ (by rw [ptr_add ABI.accIsSignerOffset 1 (by omega)]; omega), hA _ (by rw [ptr_add ABI.accIsWritableOffset 2 (by omega)]; omega)⟩
  have hH0 := hAccH sM3 src hSrcOk.1 (by omega) hAbvM3
  have hH2 := hAccH sI1 dst hDstOk.1 (by omega) hAbvI1
  have hH3 := hAccH sI2 auth hAuthOk.1 (by omega) hAbvI2
  let i0 : CpiAccountInfo := CpiAccountInfo.mk (b + 104) (AccountView.keyPtr src) (src + ABI.accLamportsOffset)
    (s0.readU64 (src + ABI.accDataLenOffset)) (AccountView.dataPtr src) (AccountView.ownerPtr src)
    (s0.mem (src + ABI.accIsSignerOffset) != 0) (s0.mem (src + ABI.accIsWritableOffset) != 0)
  let i1 : CpiAccountInfo := decodeOneCpiInfo sPrep.mem (b + 160)
  let i2 : CpiAccountInfo := CpiAccountInfo.mk (b + 216) (AccountView.keyPtr dst) (dst + ABI.accLamportsOffset)
    (s0.readU64 (dst + ABI.accDataLenOffset)) (AccountView.dataPtr dst) (AccountView.ownerPtr dst)
    (s0.mem (dst + ABI.accIsSignerOffset) != 0) (s0.mem (dst + ABI.accIsWritableOffset) != 0)
  let i3 : CpiAccountInfo := CpiAccountInfo.mk (b + 272) (AccountView.keyPtr auth) (auth + ABI.accLamportsOffset)
    (s0.readU64 (auth + ABI.accDataLenOffset)) (AccountView.dataPtr auth) (AccountView.ownerPtr auth)
    (s0.mem (auth + ABI.accIsSignerOffset) != 0) (s0.mem (auth + ABI.accIsWritableOffset) != 0)
  have hInfos : inv.infos = [i0, i1, i2, i3] := by
    have hD : inv.infos = [decodeOneCpiInfo sPrep.mem (b + 104), decodeOneCpiInfo sPrep.mem (b + 160),
        decodeOneCpiInfo sPrep.mem (b + 216), decodeOneCpiInfo sPrep.mem (b + 272)] := by
      show decodeCpiInfos sPrep.mem (b + 104) 4 = _
      simp only [decodeCpiInfos, decodeOneCpiInfo, u64_add_assoc, show (104 : UInt64) + 56 = 160 from rfl,
        show (160 : UInt64) + 56 = 216 from rfl, show (216 : UInt64) + 56 = 272 from rfl]
    rw [hD, hMkInfo sI0 104 src (by decide) (fun x hx => by
          rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hP 104 104 rfl (by decide)] at hx; omega),
              hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 272 51 (by decide) (by decide) (by decide) x hx),
              hS_I2.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 216 51 (by decide) (by decide) (by decide) x hx),
              hS_I1.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 104 51 160 51 (by decide) (by decide) (by decide) x hx)])
          hS_I0.2.2.2.2.1 hS_I0.2.2.2.2.2.1 (hS_I0.2.2.2.2.2.2.1.trans hH0.1) hS_I0.2.2.2.2.2.2.2.1 hS_I0.2.2.2.2.2.2.2.2.1
          (hS_I0.2.2.2.2.2.2.2.2.2.1.trans hH0.2.1) (hS_I0.2.2.2.2.2.2.2.2.2.2.1.trans hH0.2.2),
        hMkInfo sI2 216 dst (by decide) (fun x hx => by
          rw [hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hP 216 216 rfl (by decide)] at hx; omega),
              hS_I3.2.2.2.2.2.2.2.2.2.2.2 x (hRSub 216 51 272 51 (by decide) (by decide) (by decide) x hx)])
          hS_I2.2.2.2.2.1 hS_I2.2.2.2.2.2.1 (hS_I2.2.2.2.2.2.2.1.trans hH2.1) hS_I2.2.2.2.2.2.2.2.1 hS_I2.2.2.2.2.2.2.2.2.1
          (hS_I2.2.2.2.2.2.2.2.2.2.1.trans hH2.2.1) (hS_I2.2.2.2.2.2.2.2.2.2.2.1.trans hH2.2.2),
        hMkInfo sI3 272 auth (by decide) (fun x hx =>
          hS_Ix.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hx hin; rw [hP 272 272 rfl (by decide)] at hx; omega))
          hS_I3.2.2.2.2.1 hS_I3.2.2.2.2.2.1 (hS_I3.2.2.2.2.2.2.1.trans hH3.1) hS_I3.2.2.2.2.2.2.2.1 hS_I3.2.2.2.2.2.2.2.2.1
          (hS_I3.2.2.2.2.2.2.2.2.2.1.trans hH3.2.1) (hS_I3.2.2.2.2.2.2.2.2.2.2.1.trans hH3.2.2)]
  have hPkAbv : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey sPrep p = readPubkey s0 p :=
    fun _ _ hNW => readPubkey_eq_of_mem_agree hNW fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hU64Abv : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → sPrep.readU64 p = s0.readU64 p :=
    fun _ _ hNW => readU64_eq_of_mem_agree hNW fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hSD := dataPtr_toNat_of_lt (a := src) (by omega); have hDD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hS64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by rw [ptr_add 64 64 (by omega), hSD]
  have hD64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by rw [ptr_add 64 64 (by omega), hDD]
  have hS72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by rw [ptr_add 72 72 (by omega), hSD]
  have hS32 : (AccountView.dataPtr src + 32).toNat = src.toNat + 120 := by rw [ptr_add 32 32 (by omega), hSD]
  have hSL := ptr_add (b := src) ABI.accLamportsOffset 72 (by omega); have hDL := ptr_add (b := dst) ABI.accLamportsOffset 72 (by omega)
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
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h65 : (65 : UInt64).toNat = 65 := rfl
  rcases defaultCpiHandler_splTransferChecked_both_ok sPrep.mem propMem inv i0 i1 i2 i3 []
      hProgSpl (by rw [hInvDLen]; decide) hOp12 hInfos hNotSelf
      (by change (AccountView.dataPtr src + 64).toNat + 65 ≤ _; omega) (by change (AccountView.dataPtr dst + 64).toNat + 8 ≤ _; omega)
      (by change (src + ABI.accLamportsOffset).toNat + 8 ≤ _; omega) (by change (dst + ABI.accLamportsOffset).toNat + 8 ≤ _; omega)
      (by unfold spansDisjoint; dsimp only [i0, i2]; omega) (by unfold spansDisjoint; dsimp only [i0]; omega)
      (by unfold spansDisjoint; dsimp only [i0, i2]; omega) (by unfold spansDisjoint; dsimp only [i0, i2]; omega)
      (by unfold spansDisjoint; dsimp only [i2]; omega) hCall with
    ⟨hW0, hW2, hS3, hSOwn, hDOwn, hSSz, hDSz, hAuth, hAmtLe, hDstNoOv, hSPost, hDPost, hGenFr, hDel0Fr⟩
  rw [hAmt] at hAmtLe hDstNoOv hSPost hDPost
  have hW0M := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 i0 hW0
  have hW2M := cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 2 i2 hW2
  have hBalPost : ∀ (info : CpiAccountInfo) (acc : AccountView), info ∈ inv.infos →
      cpiMetaAllowsWrite sPrep.mem inv info = true → memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true →
      info.dataLen = 165 → info.dataPtr = AccountView.dataPtr acc → acc.toNat + 253 < 2 ^ 64 →
      sPost.readU64 (AccountView.dataPtr acc + 64) = memReadU64 propMem (AccountView.dataPtr acc + 64) := by
    intro info acc hMem hWm hOw hLen hDP hAccNW
    have hDN := dataPtr_toNat_of_lt (a := acc) (by omega); have hD64N := ptr_add (b := AccountView.dataPtr acc) 64 64 (by omega)
    rw [readU64_eq_of_mem_agree (s2 := { SvmState.empty with mem := propMem }) (by omega) fun x hx => by
      rw [hMemP x]; have hIn : x - info.dataPtr < info.dataLen := by
        rw [hDP, hLen]; unfold inSpanNat at hx; exact UInt64.lt_iff_toNat_lt.mpr (by rw [u64_sub_toNat_noWrap (by omega)]; have : (165 : UInt64).toNat = 165 := rfl; omega)
      rw [cpiAddrWritable_of_owned_data sPrep.mem propMem inv info x hMem hWm hOw (by rw [hLen]; decide) hIn]; rfl]; rfl
  have hWrtOf : ∀ (idx : Nat) (acc : AccountView) (info : CpiAccountInfo),
      info.isWritable = (s0.mem (acc + ABI.accIsWritableOffset) != 0) →
      cpiCalleeIsWritable sPrep.mem inv idx info = true → s0.mem (acc + ABI.accIsWritableOffset) ≠ 0 := fun _ _ info hIW hW => by
    unfold cpiCalleeIsWritable at hW; cases hF : info.isWritable with
    | false => simp [hF] at hW
    | true => rw [hIW] at hF; exact bne_iff_ne.mp hF
  have hOwnerEq : ∀ acc : AccountView, ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      memEq32 sPrep.mem (AccountView.ownerPtr acc) inv.progKeyPtr = true → accOwner s0 acc = splTokenProgId := fun acc hL hNW hEq => by
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hEq
    rw [hInvProg, hPkAbv _ (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega),
        hPkAbv _ (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)] at h1; exact h1.trans hTok
  have hBalS := hU64Abv (AccountView.dataPtr src + 64) (by omega) (by omega)
  have hBalD := hU64Abv (AccountView.dataPtr dst + 64) (by omega) (by omega)
  have hDelEq : sPrep.readU32 (AccountView.dataPtr src + 72) = s0.readU32 (AccountView.dataPtr src + 72) :=
    readU32_eq_of_mem_agree (by omega) fun x hx => hAbv x (by unfold inSpanNat at hx; omega)
  have hOwnAuth0 : memEq32 sPrep.mem (i0.dataPtr + 32) i3.keyPtr = true → readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth := fun h => by
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp h; dsimp only [i0, i3] at h1
    rwa [hPkAbv _ (by omega) (by omega), hPkAbv _ (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)] at h1
  refine ⟨hCpiP.trans hPrepMeta.2.1, hCallerP.trans hPrepMeta.2.2,
    by unfold StackStep; rw [hSpP, hPrepMeta.1, hbNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    hOwnerEq src hSrcOk.1 (by omega) hSOwn, hOwnerEq dst hDstOk.1 (by omega) hDOwn, hSSz, hDSz,
    hWrtOf 0 src i0 rfl hW0, hWrtOf 2 dst i2 rfl hW2, ?_, hAuth.imp hOwnAuth0 (fun h => hDelEq.symm.trans h),
    by rw [← hBalS]; exact hAmtLe, by rw [← hBalD]; exact hDstNoOv,
    by rw [hBalPost i0 src (by rw [hInfos]; simp) hW0M hSOwn hSSz rfl hSrcOk.2, hSPost, memReadU64_eq_readU64, hBalS],
    by rw [hBalPost i2 dst (by rw [hInfos]; simp) hW2M hDOwn hDSz rfl hDstOk.2, hDPost, memReadU64_eq_readU64, hBalD],
    fun x hx h1 h2 h3 h4 => by rw [hMemP x, hGenFr x h1 h2 h3 h4, ite_self]; exact hAbv x hx,
    fun hDel0 => by
      have ⟨hOwnA, hFr0⟩ := hDel0Fr (hDelEq.trans hDel0)
      exact ⟨hOwnAuth0 hOwnA, fun x hx h1' h2' h3' h4' => by rw [hMemP x, hFr0 x h1' h2' h3' h4', ite_self]; exact hAbv x hx⟩⟩
  · by_cases hSg : s0.mem (auth + ABI.accIsSignerOffset) = 0
    · right; refine ⟨sPrep, by rw [← hbEq]; exact hPrepOut, ?_⟩
      have hSd := signedBySeeds_of_cpi_nonSigner (mem := sPrep.mem) (inv := inv) (idx := 3) (info := i3) (by simp [i3, hSg]) hS3
      change cpiSignedBySeeds sPrep.mem sPrep.callerProgramId (AccountView.keyPtr auth) signersPtr (if signersPtr == 0 then 0 else 1) = true at hSd
      rwa [hPrepMeta.2.2] at hSd
    · exact Or.inl hSg

private theorem cpi_tokenTransferChecked_ok
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s s' : SvmState)
    (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : accKey s tokProg = splTokenProgId) (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 253 < 2 ^ 64) (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 253 < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64) (hAuthOk : ACC_MEM_LO.toNat ≤ auth.toNat ∧ auth.toNat + 88 < 2 ^ 64)
    (hDisj : src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat)
    (hOk : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ StackStep s s' 376 ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    SplCpiTail s s' src dst auth amt := by
  have hDef : CPI.tokenTransferChecked tokProg src mint dst auth amt dec =
      (do let a ← stackAlloc 32; storeU64 a 0 src; storeU64 a 8 mint; storeU64 a 16 dst; storeU64 a 24 auth; mirrorExecXfer tokProg a amt dec 0) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨a, _, hAl, hOk⟩
  rw [stackAlloc_ok_iff, show ((32 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 32 by decide] at hAl; rcases hAl with ⟨haEq, rfl⟩
  have haNat : a.toNat = s.stackSp.toNat - 32 := by rw [haEq]; exact u64_sub_toNat_noWrap (by change 32 ≤ s.stackSp.toNat; omega)
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, h1, hOk⟩; rw [storeU64_ok_iff] at h1; rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, h2, hOk⟩; rw [storeU64_ok_iff] at h2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, h3, hOk⟩; rw [storeU64_ok_iff] at h3; rcases (bind_ok_iff ..).mp hOk with ⟨_, sA, h4, hExec⟩; rw [storeU64_ok_iff] at h4
  have hsA : sA = writePubkey { s with stackSp := a } a ⟨src, mint, dst, auth⟩ := by rw [h4, h3, h2, h1, u64_add_0]; rfl
  have hR := readPubkey_writePubkey_same { s with stackSp := a } a ⟨src, mint, dst, auth⟩ (by omega)
  unfold readPubkey at hR; injection hR with r0 r1 r2 r3
  rcases cpi_execXfer_ok tokProg src mint dst auth a amt 0 dec s sA s' (by rw [hsA]; change 344 ≤ a.toNat; omega)
      (by rw [hsA]; change a.toNat ≤ _; omega) (by rw [hsA]; exact hCpi) (by rw [hsA]; rfl)
      (by rw [hsA]; exact r0) (by rw [hsA]; exact r1) (by rw [hsA]; exact r2) (by rw [hsA]; exact r3)
      (fun x hx => by rw [hsA]; exact mem_writePubkey_outside_span _ a x _ (by omega) (by unfold inSpan; have : (32 : UInt64).toNat = 32 := rfl; omega))
      hTok hSrcNeDst hSrcOk hDstOk hTokOk hAuthOk hDisj hExec with
    ⟨c1, c2, hSt, c4, c5, c6, c7, c8, c9, hSigOr, c10, c11, c12, c13, c14, c15, c16⟩
  have hSig : s.mem (auth + ABI.accIsSignerOffset) ≠ 0 := hSigOr.elim id fun ⟨_, _, hSeed⟩ => by
    simp only [beq_self_eq_true, ↓reduceIte, cpiSignedBySeeds_eq_false_of_zero] at hSeed; cases hSeed
  have hSt1 : StackStep s sA 32 := by unfold StackStep; rw [hsA]; change s.stackSp.toNat - 32 ≤ a.toNat ∧ a.toNat ≤ s.stackSp.toNat; omega
  exact ⟨c1, c2, by have h := hSt1.trans hSt; exact ⟨by have := h.1; omega, h.2⟩, c4, c5, c6, c7, c8, c9, hSig, c10, c11, c12, c13, c14, c15, c16⟩

private theorem cpi_tokenTransferCheckedSigned_ok
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hSpLo : 449 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : accKey s tokProg = splTokenProgId) (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 253 < 2 ^ 64) (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 253 < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64) (hPdaOk : ACC_MEM_LO.toNat ≤ pda.toNat ∧ pda.toNat + 88 < 2 ^ 64)
    (hKeyOk : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat ∧ keySeedPtr.toNat + 32 < 2 ^ 64)
    (hDisj : src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ StackStep s s' 448 ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    (s.mem (pda + ABI.accIsSignerOffset) ≠ 0 ∨ pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) s.callerProgramId = pubkeyToBytes (accKey s pda)) ∧
    SplCpiTail s s' src dst pda amt := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
      (do let a ← stackAlloc 104; storeU64 a 0 src; storeU64 a 8 mint; storeU64 a 16 dst; storeU64 a 24 pda
          storeU32 (a + 32) 0 tagU32; storeU8 (a + 32) 4 bump
          storeU64 (a + 40) 0 (a + 32); storeU64 (a + 40) 8 4; storeU64 (a + 40) 16 keySeedPtr
          storeU64 (a + 40) 24 32; storeU64 (a + 40) 32 (a + 32 + 4); storeU64 (a + 40) 40 1
          storeU64 (a + 88) 0 (a + 40); storeU64 (a + 88) 8 3; mirrorExecXfer tokProg a amt dec (a + 88)) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨a, _, hAl, hOk⟩
  rw [stackAlloc_ok_iff, show ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 by decide] at hAl; rcases hAl with ⟨haEq, rfl⟩
  have haNat : a.toNat = s.stackSp.toNat - 104 := by rw [haEq]; exact u64_sub_toNat_noWrap (by change 104 ≤ s.stackSp.toNat; omega)
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have haNW : a.toNat + 104 ≤ STACK_MEM_HI.toNat := by omega
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, h1, hOk⟩; rw [storeU64_ok_iff] at h1; rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, h2, hOk⟩; rw [storeU64_ok_iff] at h2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, h3, hOk⟩; rw [storeU64_ok_iff] at h3; rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, h4, hOk⟩; rw [storeU64_ok_iff] at h4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s5, h5, hOk⟩; rw [storeU32_ok_iff] at h5; rcases (bind_ok_iff ..).mp hOk with ⟨_, s6, h6, hOk⟩; rw [storeU8_ok_iff] at h6
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s7, h7, hOk⟩; rw [storeU64_ok_iff] at h7; rcases (bind_ok_iff ..).mp hOk with ⟨_, s8, h8, hOk⟩; rw [storeU64_ok_iff] at h8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s9, h9, hOk⟩; rw [storeU64_ok_iff] at h9; rcases (bind_ok_iff ..).mp hOk with ⟨_, s10, h10, hOk⟩; rw [storeU64_ok_iff] at h10
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s11, h11, hOk⟩; rw [storeU64_ok_iff] at h11; rcases (bind_ok_iff ..).mp hOk with ⟨_, s12, h12, hOk⟩; rw [storeU64_ok_iff] at h12
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s13, h13, hOk⟩; rw [storeU64_ok_iff] at h13; rcases (bind_ok_iff ..).mp hOk with ⟨_, sA, h14, hExec⟩; rw [storeU64_ok_iff] at h14
  simp only [u64_add_0, u64_add_assoc, show (32 : UInt64) + 4 = 36 from rfl, show (40 : UInt64) + 8 = 48 from rfl,
    show (40 : UInt64) + 16 = 56 from rfl, show (40 : UInt64) + 24 = 64 from rfl,
    show (40 : UInt64) + 32 = 72 from rfl, show (40 : UInt64) + 40 = 80 from rfl, show (88 : UInt64) + 8 = 96 from rfl] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have hO : ∀ c : UInt64, c.toNat ≤ 104 → (a + c).toNat = a.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hD : ∀ (st : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 104 → q.toNat + 8 ≤ 104 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → (st.writeU64 (a + q) v).readU64 (a + p) = st.readU64 (a + p) :=
    fun st p q v hp hq hd => readU64_writeU64_disjoint_span st _ _ v (by rw [hO q (by omega)]; omega) (by rw [hO p (by omega)]; omega)
      (by unfold spansDisjoint; rw [hO p (by omega), hO q (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hS6_st : ∀ x : UInt64, x.toNat < a.toNat + 40 → sA.mem x = s6.mem x := fun x hx => by
    have hM : ∀ (st : SvmState) (q v : UInt64), 40 ≤ q.toNat → q.toNat + 8 ≤ 104 → (st.writeU64 (a + q) v).mem x = st.mem x :=
      fun st q v _ _ => mem_writeU64_outside_span st _ x v (by rw [hO q (by omega)]; omega) (by unfold inSpan; rw [hO q (by omega)]; omega)
    rw [h14, hM _ 96 _ (by decide) (by decide), h13, hM _ 88 _ (by decide) (by decide), h12, hM _ 80 _ (by decide) (by decide),
        h11, hM _ 72 _ (by decide) (by decide), h10, hM _ 64 _ (by decide) (by decide), h9, hM _ 56 _ (by decide) (by decide),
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
  have hAMeta : sA.stackSp = a ∧ sA.cpiHandler = defaultCpiHandler ∧ sA.callerProgramId = s.callerProgramId :=
    ⟨by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, hs4]; rfl, by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, hs4]; exact hCpi,
     by rw [h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, hs4]; rfl⟩
  rcases cpi_execXfer_ok tokProg src mint dst pda a amt (a + 88) dec s sA s'
      (by rw [hAMeta.1]; omega) (by rw [hAMeta.1]; omega) hAMeta.2.1 hAMeta.2.2
      (by simpa [u64_add_0, hs4] using (hR_le32 0 (by decide)).trans (by rw [u64_add_0, hs4]; exact r0))
      (by rw [hR_le32 8 (by decide), hs4]; exact r1) (by rw [hR_le32 16 (by decide), hs4]; exact r2) (by rw [hR_le32 24 (by decide), hs4]; exact r3)
      hOutA hTok hSrcNeDst hSrcOk hDstOk hTokOk hPdaOk hDisj hExec with
    ⟨c1, c2, hSt, c4, c5, c6, c7, c8, c9, hSigOr, c10, c11, c12, c13, c14, c15, c16⟩
  have hSt1 : StackStep s sA 104 := by unfold StackStep; rw [hAMeta.1, haNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
  refine ⟨c1, c2, by have h := hSt1.trans hSt; exact ⟨by have := h.1; omega, h.2⟩, c4, c5, c6, c7, c8, c9, ?_, c10, c11, c12, c13, c14, c15, c16⟩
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
    have hF1 : memReadU64 sPrep.mem (a + 88) = a + 40 := by rw [hRPrep 88 (by decide), h14, hD _ 88 96 _ (by decide) (by decide) (by decide), h13, SvmState.readU64_writeU64_same]
    have hF2 : memReadU64 sPrep.mem (a + 88 + 8) = 3 := by rw [u64_add_assoc, show (88 : UInt64) + 8 = 96 from rfl, hRPrep 96 (by decide), h14, SvmState.readU64_writeU64_same]
    simp only [hF1, hF2, show decide ((3 : UInt64) > MAX_PDA_SEEDS) = false by decide, show ((3 : UInt64) != 0) = true by decide,
      beq_false_of_ne (hNe 40 (by decide)), Bool.true_and, Bool.false_or, Bool.or_false] at hSeeds
    split at hSeeds; · cases hSeeds
    simp only [show (3 : UInt64).toNat = 3 from rfl] at hSeeds
    have hG0 : memReadU64 sPrep.mem (a + 40) = a + 32 := by rw [hRPrep 40 (by decide), h14, hD _ 40 96 _ (by decide) (by decide) (by decide), h13, hD _ 40 88 _ (by decide) (by decide) (by decide), h12, hD _ 40 80 _ (by decide) (by decide) (by decide), h11, hD _ 40 72 _ (by decide) (by decide) (by decide), h10, hD _ 40 64 _ (by decide) (by decide) (by decide), h9, hD _ 40 56 _ (by decide) (by decide) (by decide), h8, hD _ 40 48 _ (by decide) (by decide) (by decide), h7, SvmState.readU64_writeU64_same]
    have hG1 : memReadU64 sPrep.mem (a + 40 + 8) = 4 := by rw [u64_add_assoc, show (40 : UInt64) + 8 = 48 from rfl, hRPrep 48 (by decide), h14, hD _ 48 96 _ (by decide) (by decide) (by decide), h13, hD _ 48 88 _ (by decide) (by decide) (by decide), h12, hD _ 48 80 _ (by decide) (by decide) (by decide), h11, hD _ 48 72 _ (by decide) (by decide) (by decide), h10, hD _ 48 64 _ (by decide) (by decide) (by decide), h9, hD _ 48 56 _ (by decide) (by decide) (by decide), h8, SvmState.readU64_writeU64_same]
    have hG2 : memReadU64 sPrep.mem (a + 40 + 16) = keySeedPtr := by rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hRPrep 56 (by decide), h14, hD _ 56 96 _ (by decide) (by decide) (by decide), h13, hD _ 56 88 _ (by decide) (by decide) (by decide), h12, hD _ 56 80 _ (by decide) (by decide) (by decide), h11, hD _ 56 72 _ (by decide) (by decide) (by decide), h10, hD _ 56 64 _ (by decide) (by decide) (by decide), h9, SvmState.readU64_writeU64_same]
    have hG3 : memReadU64 sPrep.mem (a + 40 + 16 + 8) = 32 := by rw [u64_add_assoc, u64_add_assoc, show (40 : UInt64) + (16 + 8) = 64 from rfl, hRPrep 64 (by decide), h14, hD _ 64 96 _ (by decide) (by decide) (by decide), h13, hD _ 64 88 _ (by decide) (by decide) (by decide), h12, hD _ 64 80 _ (by decide) (by decide) (by decide), h11, hD _ 64 72 _ (by decide) (by decide) (by decide), h10, SvmState.readU64_writeU64_same]
    have hG4 : memReadU64 sPrep.mem (a + 40 + 16 + 16) = a + 36 := by rw [u64_add_assoc, u64_add_assoc, show (40 : UInt64) + (16 + 16) = 72 from rfl, hRPrep 72 (by decide), h14, hD _ 72 96 _ (by decide) (by decide) (by decide), h13, hD _ 72 88 _ (by decide) (by decide) (by decide), h12, hD _ 72 80 _ (by decide) (by decide) (by decide), h11, SvmState.readU64_writeU64_same]
    have hG5 : memReadU64 sPrep.mem (a + 40 + 16 + 16 + 8) = 1 := by rw [u64_add_assoc, u64_add_assoc, u64_add_assoc, show (40 : UInt64) + (16 + (16 + 8)) = 80 from rfl, hRPrep 80 (by decide), h14, hD _ 80 96 _ (by decide) (by decide) (by decide), h13, hD _ 80 88 _ (by decide) (by decide) (by decide), h12, SvmState.readU64_writeU64_same]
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
            rw [hGeA x (by omega), hS6_st x (by omega), w8_mem_out x h6 (by rw [hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega)]), h5, readU32_writeU32_same]
    have hBmp : sPrep.mem (a + 36) = bump := by
      rw [hGeA _ (by rw [hO 36 (by decide)]; omega), hS6_st _ (by rw [hO 36 (by decide)]; have : (36 : UInt64).toNat = 36 := rfl; omega), h6, mem_writeU8_same]
    have hAbvP : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx => (hGeA x (by omega)).trans (hOutA x hx)
    split at hSeeds; · cases hSeeds
    have hSeeds := ((Bool.and_eq_true _ _).mp hSeeds).1
    rw [beq_iff_eq, memReadBytes_4_eq_u32, hTag, memReadBytes_32_eq_pubkey, memReadBytes_32_eq_pubkey,
        readPubkey_eq_of_mem_agree (s2 := s) (by omega) (fun x hx => hAbvP x (by unfold inSpanNat at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hAbvP x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))] at hSeeds
    simp only [memReadBytes, hBmp] at hSeeds; unfold pdaDerive pda3SeedsBytes accKey; simpa only [List.append_assoc] using hSeeds

private theorem cpi_systemTransfer_ok
    (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) (s s' : SvmState)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSys : accKey s sysProg = Pubkey.zero)
    (hSysOk : ACC_MEM_LO.toNat ≤ sysProg.toNat ∧ sysProg.toNat + 88 < 2 ^ 64)
    (hFromOk : ACC_MEM_LO.toNat ≤ fromAcc.toNat ∧ fromAcc.toNat + 88 < 2 ^ 64)
    (hToOk : ACC_MEM_LO.toNat ≤ toAcc.toNat ∧ toAcc.toNat + 88 < 2 ^ 64)
    (hDisj : fromAcc.toNat + 88 ≤ toAcc.toNat ∨ toAcc.toNat + 88 ≤ fromAcc.toNat)
    (hOk : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ StackStep s s' 200 ∧
    s.readU64 (fromAcc + ABI.accDataLenOffset) = 0 ∧ accOwner s fromAcc = Pubkey.zero ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (fromAcc + ABI.accLamportsOffset) 8 x → ¬ inSpan (toAcc + ABI.accLamportsOffset) 8 x → s'.mem x = s.mem x := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold CPI.systemTransfer at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨buf, _, hAl, hOk⟩
  rw [stackAlloc_ok_iff, show ((200 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 200 by decide] at hAl; rcases hAl with ⟨hbEq, rfl⟩
  have hbNat : buf.toNat = s.stackSp.toNat - 200 := by rw [hbEq]; exact u64_sub_toNat_noWrap (by change 200 ≤ s.stackSp.toNat; omega)
  have hbHi : buf.toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  rcases (bind_ok_iff ..).mp hOk with ⟨_, d1, hd1, hOk⟩; rw [storeU32_ok_iff] at hd1; rcases (bind_ok_iff ..).mp hOk with ⟨_, d2, hd2, hOk⟩; rw [storeU64_ok_iff] at hd2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, m1, hm1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, m2, hm2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, a1, ha1, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨_, a2, ha2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sMid, hix, hOk⟩; rcases (bind_ok_iff ..).mp hOk with ⟨rc, _, hSysCall, hReq⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst hs'; have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hO : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 200 → (buf + c).toNat = buf.toNat + n := fun c n hc hn => by rw [u64_add_toNat_noWrap (by omega), hc]
  have hO40 := hO 40 40 rfl (by decide); have hO56 := hO 56 56 rfl (by decide); have hO72 := hO 72 72 rfl (by decide); have hO80 := hO 80 80 rfl (by decide)
  have hO88 := hO 88 88 rfl (by decide); have hO104 := hO 104 104 rfl (by decide); have hO128 := hO 128 128 rfl (by decide); have hO136 := hO 136 136 rfl (by decide)
  have hO184 := hO 184 184 rfl (by decide); have hO188 := hO 188 188 rfl (by decide)
  simp only [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, show (72 : UInt64) + 56 = 128 from rfl] at hm2 ha2
  have wm1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm1; have wm2 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm2
  have wa1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha1; have wa2 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha2
  have wix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hix
  have hd1' : d1 = { s with stackSp := buf }.writeU32 (buf + 184) 2 := by rw [hd1, u64_add_0]
  have hd2' : d2 = d1.writeU64 (buf + 188) lamports := by rw [hd2, u64_add_assoc, show (184 : UInt64) + 4 = 188 from rfl]
  have hD2Meta : d2.stackSp = buf ∧ d2.cpiHandler = s.cpiHandler ∧ d2.callerProgramId = s.callerProgramId := by rw [hd2', hd1']; exact ⟨rfl, rfl, rfl⟩
  have hMidMeta : sMid.stackSp = buf ∧ sMid.cpiHandler = defaultCpiHandler ∧ sMid.callerProgramId = s.callerProgramId :=
    ⟨by rw [wix.1, wa2.1, wa1.1, wm2.1, wm1.1]; exact hD2Meta.1,
     by rw [wix.2.1, wa2.2.1, wa1.2.1, wm2.2.1, wm1.2.1, hD2Meta.2.1]; exact hCpi,
     by rw [wix.2.2.1, wa2.2.2.1, wa1.2.2.1, wm2.2.2.1, wm1.2.2.1]; exact hD2Meta.2.2⟩
  have hBufLtAcc : buf.toNat + 200 < ACC_MEM_LO.toNat := Nat.lt_of_le_of_lt hbHi hStackLt
  have hBufLt64 : buf.toNat + 200 < 2 ^ 64 := Nat.lt_of_le_of_lt hbHi hStackLt64
  have hOutBuf : ∀ (p : UInt64) (n : Nat) (x : UInt64), p.toNat + n ≤ buf.toNat + 200 → ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat p n x :=
    fun _ _ _ hpn hx hin => Nat.not_lt_of_ge (Nat.le_trans hpn (Nat.le_trans (Nat.le_of_lt hBufLtAcc) hx)) hin.2
  have hAccM2 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → m2.mem x = s.mem x := fun x hx =>
    (wm2.2.2.2.2.2.2.2 x (hOutBuf _ 10 x (by omega) hx)).trans ((wm1.2.2.2.2.2.2.2 x (hOutBuf _ 10 x (by omega) hx)).trans
    ((w64_mem_out x hd2' (by omega) (Or.inr (by omega))).trans (w32_mem_out (s := { s with stackSp := buf }) x hd1' (by omega) (Or.inr (by omega)))))
  have hMidOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx =>
    (wix.2.2.2.2.2.2.2.2.2 x (hOutBuf _ 40 x (by omega) hx)).trans ((wa2.2.2.2.2.2.2.2.2.2.2.2 x (hOutBuf _ 51 x (by omega) hx)).trans
    ((wa1.2.2.2.2.2.2.2.2.2.2.2 x (hOutBuf _ 51 x (by omega) hx)).trans (hAccM2 x hx)))
  obtain ⟨_, _, _, propMem, hCall, hSpP, hCpiP, hCallerP, _, hMemP⟩ := sysInvokeSignedC_ok0_elim buf (buf + 72) 2 0 0 sMid s' hSysCall
  rw [hMidMeta.2.1] at hCall
  let inv := decodeCpiInvocation sMid.mem buf (buf + 72) 2 0 0 sMid.callerProgramId sMid.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by change memReadU64 sMid.mem buf = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.1
  have hInvData : inv.dataPtr = buf + 184 := by change memReadU64 sMid.mem (buf + 24) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 12 := by change memReadU64 sMid.mem (buf + 32) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.2.1
  have hInvOp : memReadU32 sMid.mem inv.dataPtr = 2 := by
    have hOut184 : ∀ (p : UInt64) (n : Nat) (x : UInt64), p.toNat + n ≤ buf.toNat + 184 → inSpanNat (buf + 184) 4 x → ¬ inSpanNat p n x :=
      fun _ _ _ hpn hx hin => Nat.not_lt_of_ge (Nat.le_trans hpn (hO184 ▸ hx.1)) hin.2
    have h184NW : (buf + 184).toNat + 4 ≤ 2 ^ 64 := by rw [hO184]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show 184 + 4 ≤ 200 by decide) _) hBufLt64)
    have h188NW : (buf + 188).toNat + 8 ≤ 2 ^ 64 := by rw [hO188]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show 188 + 8 ≤ 200 by decide) _) hBufLt64)
    have h184Eq : sMid.readU32 (buf + 184) = d1.readU32 (buf + 184) :=
      readU32_eq_of_mem_agree h184NW fun x hx =>
        (wix.2.2.2.2.2.2.2.2.2 x (hOut184 _ 40 x (Nat.add_le_add_left (show 40 ≤ 184 by decide) _) hx)).trans
        ((wa2.2.2.2.2.2.2.2.2.2.2.2 x (hOut184 _ 51 x (by rw [hO128]; exact Nat.add_le_add_left (show 128 + 51 ≤ 184 by decide) _) hx)).trans
        ((wa1.2.2.2.2.2.2.2.2.2.2.2 x (hOut184 _ 51 x (by rw [hO72]; exact Nat.add_le_add_left (show 72 + 51 ≤ 184 by decide) _) hx)).trans
        ((wm2.2.2.2.2.2.2.2 x (hOut184 _ 10 x (by rw [hO56]; exact Nat.add_le_add_left (show 56 + 10 ≤ 184 by decide) _) hx)).trans
        ((wm1.2.2.2.2.2.2.2 x (hOut184 _ 10 x (by rw [hO40]; exact Nat.add_le_add_left (show 40 + 10 ≤ 184 by decide) _) hx)).trans
         (w64_mem_out x hd2' h188NW (Or.inl (Nat.lt_of_lt_of_le hx.2 (by rw [hO184, hO188]; exact Nat.le_refl _))))))))
    rw [hInvData, memReadU32_eq_readU32, h184Eq, hd1', readU32_writeU32_same]
  have hIsSys : isSystemProgInv sMid.mem inv := by
    rw [isSystemProgInv_iff_readPubkey, hInvProg, readPubkey_eq_of_mem_agree (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
      (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))]; exact hSys
  let i0 := decodeOneCpiInfo sMid.mem (buf + 72); let i1 := decodeOneCpiInfo sMid.mem (buf + 128)
  have hMidA1 : ∀ p : UInt64, buf.toNat + 72 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 123 → sMid.readU64 p = a1.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_mem_agree (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hp2 (Nat.add_le_add_left (show 123 ≤ 200 by decide) _)) hBufLt64)) fun x hx =>
      (wix.2.2.2.2.2.2.2.2.2 x (fun hin => Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left (show 40 ≤ 72 by decide) _) (Nat.le_trans hp1 hx.1)) hin.2)).trans
      (wa2.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by have h1 := hin.1; rw [hO128] at h1; exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left (show 123 ≤ 128 by decide) _) h1) (Nat.lt_of_lt_of_le hx.2 hp2)))
  have hi0Lam : i0.lamportsPtr = fromAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _; have h80 : (buf + 72 + 8).toNat = buf.toNat + 80 := by rw [u64_add_assoc, show (72 : UInt64) + 8 = 80 from rfl, hO80]
    rw [memReadU64_eq_readU64, hMidA1 _ (by rw [h80]; exact Nat.add_le_add_left (show 72 ≤ 80 by decide) _) (by rw [h80]; exact Nat.add_le_add_left (show 80 + 8 ≤ 123 by decide) _), wa1.2.2.2.2.2.1]
  have hi0DL : i0.dataLen = s.readU64 (fromAcc + ABI.accDataLenOffset) := by
    have hDL : m2.readU64 (fromAcc + ABI.accDataLenOffset) = s.readU64 (fromAcc + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by omega)]; omega) (fun x hx => hAccM2 x (by unfold inSpanNat at hx; rw [ptr_add ABI.accDataLenOffset 80 (by omega)] at hx; omega))
    have h88 : (buf + 72 + 16).toNat = buf.toNat + 88 := by rw [u64_add_assoc, show (72 : UInt64) + 16 = 88 from rfl, hO88]
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [h88]; exact Nat.add_le_add_left (show 72 ≤ 88 by decide) _) (by rw [h88]; exact Nat.add_le_add_left (show 88 + 8 ≤ 123 by decide) _), wa1.2.2.2.2.2.2.1, hDL]
  have hi0Own : i0.ownerPtr = AccountView.ownerPtr fromAcc := by
    have h104 : (buf + 72 + 32).toNat = buf.toNat + 104 := by rw [u64_add_assoc, show (72 : UInt64) + 32 = 104 from rfl, hO104]
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [h104]; exact Nat.add_le_add_left (show 72 ≤ 104 by decide) _) (by rw [h104]; exact Nat.add_le_add_left (show 104 + 8 ≤ 123 by decide) _), wa1.2.2.2.2.2.2.2.2.1]
  have hi1Lam : i1.lamportsPtr = toAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _; have h136 : (buf + 128 + 8).toNat = buf.toNat + 136 := by rw [u64_add_assoc, show (128 : UInt64) + 8 = 136 from rfl, hO136]
    have h136NW : (buf + 128 + 8).toNat + 8 ≤ 2 ^ 64 := by rw [h136]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (show 136 + 8 ≤ 200 by decide) _) hBufLt64)
    rw [memReadU64_eq_readU64, readU64_eq_of_mem_agree (s2 := a2) h136NW (fun x hx => wix.2.2.2.2.2.2.2.2.2 x (fun hin => Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left (show 40 ≤ 136 by decide) _) (h136 ▸ hx.1)) hin.2)), wa2.2.2.2.2.2.1]
  have hInfosSys : inv.infos = [i0, i1] := by show decodeCpiInfos sMid.mem (buf + 72) 2 = _; simp only [decodeCpiInfos, i0, i1, decodeOneCpiInfo, u64_add_assoc, show (72 : UInt64) + 56 = 128 from rfl]
  have hFL := ptr_add (b := fromAcc) ABI.accLamportsOffset 72 (by omega); have hTL := ptr_add (b := toAcc) ABI.accLamportsOffset 72 (by omega)
  rcases defaultCpiHandler_systemTransfer_frame_ok sMid.mem propMem inv i0 i1 [] hIsSys (by rw [hInvDLen]; decide) hInvOp hInfosSys
      (by rw [hi0Lam, hi1Lam]; unfold spansDisjoint; rw [hFL, hTL]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj with h | h <;> omega)
      (by rw [hi0Lam, hFL]; omega) (by rw [hi1Lam, hTL]; omega) hCall with ⟨_, _, _, hDL0, hOwn0, _, _, _, _, hFrame⟩
  have hFromOwn : accOwner s fromAcc = Pubkey.zero := by
    have h1 := (memIsZero32_iff_readPubkey sMid i0.ownerPtr).mp hOwn0
    rwa [hi0Own, readPubkey_eq_of_mem_agree (s2 := s) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega) (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [ownerPtr_toNat_of_lt (by omega)] at hx; omega))] at h1
  exact ⟨hCpiP.trans hMidMeta.2.1, hCallerP.trans hMidMeta.2.2, by unfold StackStep; rw [hSpP, hMidMeta.1, hbNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    hi0DL.symm.trans hDL0, hFromOwn, fun x hx hNF hNT => by rw [hMemP x, hFrame x (fun h => h.elim (fun h1 => hNF (hi0Lam ▸ h1)) (fun h2 => hNT (hi1Lam ▸ h2))), ite_self]; exact hMidOutAcc x hx⟩

/-! ===========================================================================
    SECTION 3: NON-SPL HANDLER SUMMARIES (Ops `5, 4, 2, 0`)
    =========================================================================== -/

private theorem dexConserved_of_dexCounter_and_fresh
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) {k0 k1 : Pubkey} {dPre dPost a1Pre : ChainAcct}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        ((metas[i]'hi).key = k0 ∨ (metas[i]'hi).key = k1) →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hdPre : c.accts k0 = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre)
    (hdPost : (commitTx c metas signers sPost).accts k0 = some dPost) (hdPostLive : isLiveDexAcct df.percProgId dPost)
    (ha1Pre : c.accts k1 = some a1Pre) (ha1Sz : a1Pre.data.size ≠ 165) (ha1NotDex : ¬ isLiveDexAcct df.percProgId a1Pre)
    (hByteEq : ∀ i : Nat, i < 128 → (i < 72 ∨ 88 ≤ i) → byteArrayRead dPost.data i = byteArrayRead dPre.data i) :
    ChainDexConserved df c → ChainDexConserved df (commitTx c metas signers sPost) := fun hCons => by
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1
  rcases hCons with ⟨hVT, dA, vA, hdA, hdL, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
  have hvNotD : ¬ DirtyKeys df.vaultTokKey := by
    rintro (h | h)
    · rw [h, hdPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hdLive.2.1] at this; exact absurd this (by decide)
    · rw [h, ha1Pre] at hvA; cases hvA; exact ha1Sz hvSpl.2.1
  have hvPost := commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotD hvA
  by_cases hEq : df.dexKey = k0
  · rw [hEq, hdPre] at hdA; cases hdA
    have hEqB : ∀ off : Nat, off + 8 ≤ 128 → 88 ≤ off → byteArrayReadU64 dPost.data off = byteArrayReadU64 dPre.data off :=
      fun off hfit hout => Spec.byteArrayReadU64_eq_of_bytes fun j hj => hByteEq (off + j) (by omega) (Or.inr (by omega))
    have hEqPk : ∀ off : Nat, off + 32 ≤ 72 → byteArrayReadPubkey dPost.data off = byteArrayReadPubkey dPre.data off :=
      fun off hfit => Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hByteEq (off + j) (by omega) (Or.inl (by omega))
    exact ⟨hVT, dPost, vA, by rw [hEq]; exact hdPost, hdPostLive, by unfold acctDexQuoteMint; rw [hEqPk _ (by decide)]; exact hQM,
      by unfold acctDexVaultPda; rw [hEqPk _ (by decide)]; exact hVP,
      by unfold acctDexFourBuckets acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards acctDexVaultBalance
         rw [hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide)]; exact h4B,
      hvPost, hvSpl, hvM, hvO, hvD, by unfold acctDexVaultBalance; rw [hEqB _ (by decide) (by decide)]; exact hLe⟩
  · have hdNotD : ¬ DirtyKeys df.dexKey := by rintro (h | h); exact hEq h; rw [h, ha1Pre] at hdA; cases hdA; exact ha1NotDex hdL
    exact ⟨hVT, dA, vA, commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotD hdA,
      hdL, hQM, hVP, h4B, hvPost, hvSpl, hvM, hvO, hvD, hLe⟩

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
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨_, _, _, _, _⟩, _, hP, hCall⟩
  rcases hv.parseStrict3_ok hP with ⟨rfl, hLen3, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2⟩
  have hMLen : 3 ≤ metas.length := by rw [txAccSpecs_length] at hLen3; exact hLen3
  obtain ⟨h0, h1, h2⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length := ⟨by omega, by omega, by omega⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChkD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hCall with ⟨_, hChkF, hCall⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWrtD).1
  obtain ⟨dPre, hdPre, hdLive, hdV, _, hNW0, _⟩ := Spec.requireDexAcct_ok rfl hB h0 hnd0 hChkD
  obtain ⟨hWrt1, fPre, hfPre, _, hfSz, hfMag⟩ := slot_checked_fresh4 hB h1 hnd1 (by decide) hChkF
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0; have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1; have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hfV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.size := slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz])
  have hCall := bind_loadU64_ok hCall
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨⟩, s1, hs1, hCall⟩; rw [storeU64_ok_iff] at hs1; rcases (bind_ok_iff ..).mp hCall with ⟨⟨⟩, s2, hs2, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨⟩, s3, hs3, hCall⟩; rw [storeU32_ok_iff] at hs3; rcases (bind_ok_iff ..).mp hCall with ⟨⟨⟩, s4, hs4, hCall⟩; rw [storeU8_ok_iff] at hs4
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨⟩, s5, hs5, hCall⟩; rw [storeU64_ok_iff] at hs5; rcases (bind_ok_iff ..).mp hCall with ⟨⟨⟩, s6, hs6, hs7⟩
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)
  have hP0D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hFD : fData.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hFNW : fData.toNat + 976 < 2 ^ 64 := by have : PflOff.size.toNat = 976 := rfl; have h2 := hfV.2; change fData.toNat + PflOff.size.toNat < 2 ^ 64 at h2; omega
  have hZW := zeroWordsLoop_writesWithin fData 0 (PflOff.size >>> 3) (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); omega) (by decide) s1 () s2 hs2
  have hPC6 := pubkeyCopy_ok_spec _ _ s5 s6 (by rw [ptr_add (b := fData) PflOff.dex 24 (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.2.1; omega) hs6
  have hPC7 := pubkeyCopy_ok_spec _ _ s6 sPost (by rw [ptr_add (b := fData) PflOff.owner 56 (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by have := hI2.2.1; omega)]; have := hI2.2.1; omega) hs7
  have hD80 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.nextPortfolioId 80 (by have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega)
  have hMemOut : ∀ x : UInt64, ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextPortfolioId) 8 x → ¬ inSpanNat fData 976 x → sPost.mem x = sPre.mem x := fun x hND hNF => by
    have hxO : x.toNat < fData.toNat ∨ fData.toNat + 976 ≤ x.toNat := by unfold inSpanNat at hNF; omega
    rw [hPC7.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := fData) PflOff.owner 56 (by omega)]; omega) (by rw [ptr_add (b := fData) PflOff.owner 56 (by omega)]; omega) hxO),
        hPC6.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := fData) PflOff.dex 24 (by omega)]; omega) (by rw [ptr_add (b := fData) PflOff.dex 24 (by omega)]; omega) hxO),
        w64_mem_out_off x hs5 (Nat.le_of_lt hFNW) (by decide) hxO, w8_mem_out_off x hs4 (Nat.le_of_lt hFNW) (by decide) hxO, w32_mem_out_off x hs3 (Nat.le_of_lt hFNW) (by decide) hxO,
        hZW x (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); rw [this]; exact hNF), hs1,
        mem_writeU64_outside_span _ _ x _ (by rw [hD80]; have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega) hND]
  have hOut1_of_0 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty k0).data.size x → ¬ inSpanNat fData 976 x := fun x hx hin =>
    inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1 (slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin) hx
  have hOut0_of_1 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty k1).data.size x → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextPortfolioId) 8 x := fun x hx hin =>
    inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin) hx
  have hHdr0 := slot_hdr_agree_of_memOut hB h0 hnd0 fun x hx =>
    hMemOut x (by unfold inSpanNat at hx; unfold inSpan; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; rw [hD80, hP0D]; omega)
      (hOut1_of_0 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; omega))
  have hHdr1 := slot_hdr_agree_of_memOut hB h1 hnd1 fun x hx =>
    hMemOut x (hOut0_of_1 x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)] at hx; omega))
      (by unfold inSpanNat at hx ⊢; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)] at hx; omega)
  obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, hdPByte, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hWrt0 hHdr0.1 hHdr0.2
  obtain ⟨fPost, hfPost, _, hfPSz, _, _, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 fPre hB hfPre 1 h1 rfl hnd1 hWrt1 hHdr1.1 hHdr1.2
  have hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 80 ∨ 88 ≤ i) → byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    apply slot_byte_eq_of_mem_agree hB h0 rfl hnd0 hdPre hdPByte hi
    have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (k := i) (by rw [hdLive.2.1] at hi; have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega)
    exact hMemOut _ (by unfold inSpan; rw [hD80, hAi]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (hOut1_of_0 _ (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (Nat.le_refl _) _ ⟨by change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat ≤ _; rw [hAi]; omega, by change _ < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + _; rw [hAi, hOr0]; omega⟩))
  have hdPostLive : isLiveDexAcct df.percProgId dPost := ⟨hdPOwn.trans hdLive.1, hdPSz.trans hdLive.2.1, by unfold acctMagic; rw [Spec.byteArrayReadU32_eq_of_bytes fun j hj => hdByteEq (0 + j) (by rw [hdLive.2.1]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by omega))]; exact hdLive.2.2⟩
  have hNotLiveF := not_live_of_magic0 df.percProgId hfMag
  have hfNotMkt : ¬ isLiveMktAcct df.percProgId fPost := fun h => by have := h.2.1; rw [hfPSz, hfSz] at this; exact absurd this (by decide)
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) → sPost.mem x = sPre.mem x := fun x _ hNo =>
    hMemOut x (fun hin => hNo 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin))
      (fun hin => hNo 1 h1 hnd1 (Or.inr rfl) (slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; decide) x hin))
  have hNoMkt1 : ∀ k a1, DirtyKeys k → c.accts k = some a1 → ¬ isLiveMktAcct df.percProgId a1 := fun _ _ hd h1 => hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; exact isLiveDexAcct_not_mkt hdLive) (fun h => by rw [h, hfPre] at h1; cases h1; exact hNotLiveF.2.1)
  have hNoMkt2 : ∀ k a2, DirtyKeys k → (commitTx c metas signers sPost).accts k = some a2 → ¬ isLiveMktAcct df.percProgId a2 := fun _ _ hd h2 => hd.elim (fun h => by rw [h, hdPost] at h2; cases h2; exact isLiveDexAcct_not_mkt hdPostLive) (fun h => by rw [h, hfPost] at h2; cases h2; exact hfNotMkt)
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (dexConserved_of_dexCounter_and_fresh df c metas signers ix sPost hB hMem hdPre hdLive hdPost hdPostLive hfPre (by rw [hfSz]; decide) hNotLiveF.1 (fun i hi ho => hdByteEq i (by rw [hdLive.2.1]; exact hi) (ho.imp (by omega) id)))
    (fun hd _ _ h1 h2 hL1 => hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2; exact ⟨hdPostLive, fun i hi => hdByteEq i (by unfold DexBirthFrozenOff at hi; rw [hdLive.2.1]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by unfold DexBirthFrozenOff at hi; omega))⟩) (fun h => by rw [h, hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.1))
    (fun _ _ _ hd h1 _ hL1 _ => absurd hL1 (hNoMkt1 _ _ hd h1))
    (fun _ _ hd h1 hC => hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; exact absurd hC (isLiveDexAcct_not_closed hdLive)) (fun h => by rw [h, hfPre] at h1; cases h1; exact absurd hC hNotLiveF.2.2.2))
    (fun _ _ hd h1 hL _ => hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; exact absurd hL (isLiveDexAcct_not_pfl hdLive)) (fun h => by rw [h, hfPre] at h1; cases h1; exact absurd hL hNotLiveF.2.2.1))
    (fun _ _ _ hd _ h2 _ hL2 => absurd hL2 (hNoMkt2 _ _ hd h2)) (fun _ _ _ hd h1 _ _ hL1 _ => absurd hL1 (hNoMkt1 _ _ hd h1))
    (fun _ _ _ hd h1 _ hL1 _ _ _ => absurd hL1 (hNoMkt1 _ _ hd h1)) (fun _ _ _ hd _ h2 _ _ hL2 => absurd hL2 (hNoMkt2 _ _ hd h2))
    (fun _ _ _ hd _ h2 _ _ hL2 => absurd hL2 (hNoMkt2 _ _ hd h2)) (fun _ _ _ hd h1 _ hL1 _ _ _ _ _ => absurd hL1 (hNoMkt1 _ _ hd h1))
    (fun _ _ hd ⟨_, h1, hL1, _, _⟩ => hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; exact absurd hL1 (isLiveDexAcct_not_pfl hdLive)) (fun h => by rw [h, hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.2.1))
    (fun _ _ hd h1 hL1 => absurd hL1 (hNoMkt1 _ _ hd h1)) (fun _ _ hd hNone _ => hd.elim (fun h => by rw [h, hdPre] at hNone; cases hNone) (fun h => by rw [h, hfPre] at hNone; cases hNone))

/-! #### 3.2 Op 4 (`UpdateOracle`) — Compiled `ChainStepSummary` (400 B `Market`, `OracleMarkClamped`) -/

private def UpdateOracleWriteSet (mData : Ptr) (isEmpty : Bool) (x : UInt64) : Prop :=
  inSpan (mData + MktOff.markPrice) 8 x ∨ inSpan (mData + MktOff.lastOracleSlot) 8 x ∨
  inSpan (mData + MktOff.lastRampSlot) 8 x ∨ inSpan (mData + MktOff.kLong) 8 x ∨
  inSpan (mData + MktOff.kShort) 8 x ∨ inSpan (mData + MktOff.premiumEwma) 8 x ∨
  (isEmpty = true ∧ x = mData + MktOff.deficitMode)

private theorem updateOracleWriteSet_sub_mkt {mData x : UInt64} {isEmpty : Bool} (hm : MktPtrValid mData) (h : UpdateOracleWriteSet mData isEmpty x) : inSpanNat mData MktOff.size.toNat x := by
  have hS : MktOff.size.toNat = 400 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIn : ∀ c : UInt64, c.toNat + 8 ≤ 400 → inSpan (mData + c) 8 x → inSpanNat mData MktOff.size.toNat x := fun c hc hx => by
    unfold inSpan at hx; rw [u64_add_toNat_noWrap (by have := hm.2; omega), h8] at hx; exact ⟨by omega, by omega⟩
  rcases h with h | h | h | h | h | h | ⟨_, rfl⟩
  · exact hIn _ (by decide) h
  · exact hIn _ (by decide) h
  · exact hIn _ (by decide) h
  · exact hIn _ (by decide) h
  · exact hIn _ (by decide) h
  · exact hIn _ (by decide) h
  · unfold inSpanNat; rw [u64_add_toNat_noWrap (by have := hm.2; have : MktOff.deficitMode.toNat = 5 := rfl; omega)]; have : MktOff.deficitMode.toNat = 5 := rfl; exact ⟨by omega, by omega⟩

private theorem updateOracleWriteSet_not_at {mData : UInt64} {isEmpty : Bool} (hm : MktPtrValid mData) (i : Nat) (hi : i < 400)
    (hOut : ¬ (80 ≤ i ∧ i < 96) ∧ ¬ (120 ≤ i ∧ i < 128) ∧ ¬ (256 ≤ i ∧ i < 272) ∧ ¬ (352 ≤ i ∧ i < 360)) (hDef : isEmpty = true → i ≠ 5) :
    ¬ UpdateOracleWriteSet mData isEmpty (mData + UInt64.ofNat i) := by
  have hS : MktOff.size.toNat = 400 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAi := u64_add_ofNat_toNat_noWrap (a := mData) (k := i) (by have := hm.2; omega)
  have hNo : ∀ c : UInt64, c.toNat + 8 ≤ 400 → (i < c.toNat ∨ c.toNat + 8 ≤ i) → ¬ inSpan (mData + c) 8 (mData + UInt64.ofNat i) := fun c hc hd hx => by
    unfold inSpan at hx; rw [u64_add_toNat_noWrap (by have := hm.2; omega), hAi, h8] at hx; omega
  rintro (h | h | h | h | h | h | ⟨hE, hEq⟩)
  · exact hNo MktOff.markPrice (by decide) (by have : MktOff.markPrice.toNat = 80 := rfl; omega) h
  · exact hNo MktOff.lastOracleSlot (by decide) (by have : MktOff.lastOracleSlot.toNat = 88 := rfl; omega) h
  · exact hNo MktOff.lastRampSlot (by decide) (by have : MktOff.lastRampSlot.toNat = 120 := rfl; omega) h
  · exact hNo MktOff.kLong (by decide) (by have : MktOff.kLong.toNat = 256 := rfl; omega) h
  · exact hNo MktOff.kShort (by decide) (by have : MktOff.kShort.toNat = 264 := rfl; omega) h
  · exact hNo MktOff.premiumEwma (by decide) (by have : MktOff.premiumEwma.toNat = 352 := rfl; omega) h
  · have hN := congrArg UInt64.toNat hEq; rw [hAi, u64_add_toNat_noWrap (by have := hm.2; have : MktOff.deficitMode.toNat = 5 := rfl; omega)] at hN; have : MktOff.deficitMode.toNat = 5 := rfl; exact hDef hE (by omega)

private abbrev oracleFinalDo (mData : Ptr) (curSlot newPrice effFundE6 : UInt64) (effFundSign : UInt8) : SolanaM Unit := do
  storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
  log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6

private abbrev oracleFundDo (mData : Ptr) (curSlot newPrice oiL oiS rL rS adlL adlS effFundE6 : UInt64) (effFundSign : UInt8) : SolanaM Unit := do
  if effFundE6 > 0 then
    if effFundSign == 0 then
      let dkL ← if rL == 0 then pure effFundE6 else Math.mulDiv64Ceil oiL effFundE6 rL
      Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS effFundE6 ADL_ONE)
    else
      let dkS ← if rS == 0 then pure effFundE6 else Math.mulDiv64Ceil oiS effFundE6 rS
      Program.subU64At mData MktOff.kShort dkS; Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL effFundE6 ADL_ONE)
  oracleFinalDo mData curSlot newPrice effFundE6 effFundSign

private abbrev oracleAfterNotDo (mData : Ptr) (curSlot newPrice oldPrice oiL oiS rL rS effFundE6 : UInt64) (effFundSign : UInt8) : SolanaM Unit := do
  let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
  let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
  if newPrice > oldPrice then
    Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diff ADL_ONE)
    let dkS ← if rS == 0 then pure diff else Math.mulDiv64Ceil oiS diff rS
    Program.subU64At mData MktOff.kShort dkS
  else if oldPrice > newPrice then
    let dkL ← if rL == 0 then pure diff else Math.mulDiv64Ceil oiL diff rL
    Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diff ADL_ONE)
  oracleFundDo mData curSlot newPrice oiL oiS rL rS adlL adlS effFundE6 effFundSign

private theorem updateOracle_tail_spec (mData : Ptr) (isEmpty : Bool)
    (curSlot newPrice oldPrice oiL oiS rL rS effFundE6 : UInt64) (effFundSign : UInt8)
    (s1 sPost : SvmState) (hm : MktPtrValid mData) (hSp1 : StackRoom s1 160)
    (hOk : (do
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      oracleAfterNotDo mData curSlot newPrice oldPrice oiL oiS rL rS effFundE6 effFundSign) s1 = .ok () sPost) :
    memEqOutside sPost.mem s1.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
  let W := MemStackOr (UpdateOracleWriteSet mData isEmpty)
  have hK : ∀ (o v : UInt64) (st st' : SvmState), (o = MktOff.kLong ∨ o = MktOff.kShort) →
      (Program.addU64At mData o v st = .ok () st' ∨ Program.subU64At mData o v st = .ok () st') →
      memEqOutside st'.mem st.mem W ∧ st'.stackSp = st.stackSp := fun o v st st' ho h => by
    have hNW : (mData + o).toNat + 8 ≤ 2 ^ 64 := by rcases ho with rfl | rfl <;> exact (hm.off_noWrap (off := _) (w := 8) (by decide) (by decide)).2.1
    have hIn : ∀ x, inSpan (mData + o) 8 x → W x := fun x hx =>
      Or.inr (by rcases ho with rfl | rfl; exact Or.inr (Or.inr (Or.inr (Or.inl hx))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
    rcases h with hA | hS
    · rcases (prog_addU64At_ok_iff ..).mp hA with ⟨_, rfl⟩; exact ⟨fun x hx => mem_writeU64_outside_span _ _ x _ hNW (fun hin => hx (hIn x hin)), rfl⟩
    · rcases (prog_subU64At_ok_iff ..).mp hS with ⟨_, rfl⟩; exact ⟨fun x hx => mem_writeU64_outside_span _ _ x _ hNW (fun hin => hx (hIn x hin)), rfl⟩
  have hMD : ∀ (a b d q : UInt64) (st st' : SvmState), StackRoom st 8 →
      (Math.mulDiv64 a b d st = .ok q st' ∨ Math.mulDiv64Ceil a b d st = .ok q st') →
      memEqOutside st'.mem st.mem W ∧ StackStep st st' 8 := fun a b d q st st' hSp h => by
    rcases h with h1 | h2
    · have ⟨_, _, _, _, hSt, hFr, _, _⟩ := mulDiv64_full_spec a b d q st st' hSp h1; exact ⟨memEqOutside_weaken hFr (fun _ h => Or.inl h), hSt⟩
    · have ⟨_, _, _, _, _, hSt, hFr, _, _⟩ := mulDiv64Ceil_full_spec a b d q st st' hSp h2; exact ⟨memEqOutside_weaken hFr (fun _ h => Or.inl h), hSt⟩
  have hFinal : ∀ (s4 : SvmState), oracleFinalDo mData curSlot newPrice effFundE6 effFundSign s4 = .ok () sPost → memEqOutside sPost.mem s4.mem W := fun s4 hF => by
    rcases (bind_ok_iff ..).mp hF with ⟨_, s5, hs5, hF⟩; rw [storeU64_ok_iff] at hs5
    rcases (bind_ok_iff ..).mp hF with ⟨_, s6, hs6, hF⟩; rw [storeU64_ok_iff] at hs6
    have hF := bind_loadU64_ok hF
    have ⟨hL, _⟩ := log64_spec _ _ _ _ _ s6 sPost hF
    intro x hx; rw [hL, hs6, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastOracleSlot) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        hs5, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.markPrice) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inl h)))]
  have hSubAdd : ∀ (oSub oAdd aSub bSub dSub aAdd bAdd : UInt64) (usePure : Bool) (st : SvmState)
      (k : SolanaM Unit), (oSub = MktOff.kLong ∨ oSub = MktOff.kShort) → (oAdd = MktOff.kLong ∨ oAdd = MktOff.kShort) → StackRoom st 24 →
      (do let dkS ← if usePure then pure bSub else Math.mulDiv64Ceil aSub bSub dSub
          Program.subU64At mData oSub dkS; Program.addU64At mData oAdd (← Math.mulDiv64 aAdd bAdd ADL_ONE); k) st = .ok () sPost →
      ∃ st', memEqOutside st'.mem st.mem W ∧ StackStep st st' 16 ∧ k st' = .ok () sPost := by
    intro oSub oAdd aSub bSub dSub aAdd bAdd usePure st k hoS hoA hSp hR
    have h1 : ∃ dkS sA, memEqOutside sA.mem st.mem W ∧ StackStep st sA 8 ∧
        (do Program.subU64At mData oSub dkS; Program.addU64At mData oAdd (← Math.mulDiv64 aAdd bAdd ADL_ONE); k) sA = .ok () sPost := by
      cases usePure
      · simp only [Bool.false_eq_true, ↓reduceIte] at hR; rcases (bind_ok_iff ..).mp hR with ⟨dkS, sA, hC, hRest⟩
        have ⟨hW, hSt⟩ := hMD aSub bSub dSub dkS st sA (hSp.mono (by omega)) (Or.inr hC); exact ⟨dkS, sA, hW, hSt, hRest⟩
      · simp only [↓reduceIte] at hR; rcases (bind_ok_iff ..).mp hR with ⟨dkS, sA, hP, hRest⟩; rw [pure_ok_iff] at hP; rw [hP.2] at hRest
        exact ⟨dkS, st, memEqOutside_refl _ _, StackStep.refl st 8, hRest⟩
    rcases h1 with ⟨dkS, sA, hWA, hStA, hRest⟩
    rcases (bind_ok_iff ..).mp hRest with ⟨_, sB, hS, hRest⟩; have ⟨hWB, hSpB⟩ := hK oSub dkS sA sB hoS (Or.inr hS)
    have hRoomB : StackRoom sB 8 := by have := hStA.room_after (need := 8) (hSp.mono (by omega)); unfold StackRoom at this ⊢; rw [hSpB]; exact this
    rcases (bind_ok_iff ..).mp hRest with ⟨dkA, sC, hM, hRest⟩; have ⟨hWC, hStC⟩ := hMD aAdd bAdd ADL_ONE dkA sB sC hRoomB (Or.inl hM)
    rcases (bind_ok_iff ..).mp hRest with ⟨_, sD, hA, hRest⟩; have ⟨hWD, hSpD⟩ := hK oAdd dkA sC sD hoA (Or.inl hA)
    have hStB : StackStep st sB 8 := by unfold StackStep at hStA ⊢; rw [hSpB]; exact hStA
    exact ⟨sD, memEqOutside_trans hWD (memEqOutside_trans hWC (memEqOutside_trans hWB hWA)),
      by have := hStB.trans hStC; unfold StackStep at this ⊢; rw [hSpD]; exact this, hRest⟩
  have hFund : ∀ (adlL adlS : UInt64) (s3 : SvmState), StackRoom s3 40 →
      oracleFundDo mData curSlot newPrice oiL oiS rL rS adlL adlS effFundE6 effFundSign s3 = .ok () sPost →
      memEqOutside sPost.mem s3.mem W := fun adlL adlS s3 hSp3 hR => by
    unfold oracleFundDo at hR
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
      oracleAfterNotDo mData curSlot newPrice oldPrice oiL oiS rL rS effFundE6 effFundSign s2 = .ok () sPost →
      memEqOutside sPost.mem s2.mem W := fun s2 hSp2 hR => by
    unfold oracleAfterNotDo at hR; have hR := bind_loadU64_ok hR; have hR := bind_loadU64_ok hR
    by_cases hGt : newPrice > oldPrice
    · simp only [hGt, ↓reduceIte] at hR
      rcases (bind_ok_iff ..).mp hR with ⟨dkL, s2a, hM1, hR⟩; have ⟨hW2a, hSt2a⟩ := hMD _ _ ADL_ONE dkL s2 s2a (hSp2.mono (by omega)) (Or.inl hM1)
      rcases (bind_ok_iff ..).mp hR with ⟨_, s2b, hA1, hR⟩; have ⟨hW2b, hSp2b⟩ := hK MktOff.kLong dkL s2a s2b (Or.inl rfl) (Or.inl hA1)
      have hRoom2b : StackRoom s2b 100 := by have := hSt2a.room_after (need := 100) (hSp2.mono (by omega)); unfold StackRoom at this ⊢; rw [hSp2b]; exact this
      have h2c : ∃ dkS s2c, memEqOutside s2c.mem s2b.mem W ∧ StackStep s2b s2c 8 ∧
          (do Program.subU64At mData MktOff.kShort dkS
              oracleFundDo mData curSlot newPrice oiL oiS rL rS (s2.readU64 (mData + MktOff.adlLong)) (s2.readU64 (mData + MktOff.adlShort)) effFundE6 effFundSign) s2c = .ok () sPost := by
        split at hR
        · next hRS => rcases (bind_ok_iff ..).mp hR with ⟨dkS, s2c, hP, hR⟩; rw [pure_ok_iff] at hP; rw [hP.2] at hR; exact ⟨dkS, s2b, memEqOutside_refl _ _, StackStep.refl s2b 8, hR⟩
        · next hRS => rcases (bind_ok_iff ..).mp hR with ⟨dkS, s2c, hC1, hR⟩; have ⟨hW, hSt⟩ := hMD _ _ rS dkS s2b s2c (hRoom2b.mono (by omega)) (Or.inr hC1); exact ⟨dkS, s2c, hW, hSt, hR⟩
      rcases h2c with ⟨dkS, s2c, hW2c, hSt2c, hR⟩
      rcases (bind_ok_iff ..).mp hR with ⟨_, s3, hS1, hR⟩; have ⟨hW3, hSp3⟩ := hK MktOff.kShort dkS s2c s3 (Or.inr rfl) (Or.inr hS1)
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
    rcases (bind_ok_iff ..).mp hOk with ⟨curNot, s2a, hMul, hOk⟩; have ⟨hW2a, hSt2a⟩ := hMD _ _ POS_SCALE curNot s1 s2a (hSp1.mono (by omega)) (Or.inr hMul)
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
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨_, _, _, _⟩, _, hP, hCall⟩
  rcases hv.parseStrict2_ok hP with ⟨rfl, hLen2, rfl, rfl, rfl, rfl, hnd0, _⟩
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  let k0 := (metas[0]'h0).key
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChkM, hCall⟩
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWrtM).1
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag, hmSpan, _, _, _⟩ := Spec.requireOwnedMagicAcct_ok rfl hB h0 hnd0 (by decide) hChkM
  have hm : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) := ⟨hmSpan.1, hmSpan.2⟩
  have hmLive : isLiveMktAcct df.percProgId mPre := ⟨hmOwn, hmSz, hmMag⟩
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hOr0 : c.acctOrEmpty k0 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hCall := bind_loadU8_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨curSlot, sCk, hCk, hCall⟩
  have ⟨hCurEq, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sCk (hSp0.mono (by omega)) hCk
  have hRoomCk : StackRoom sCk 215 := hStCk.room_after (need := 215) (hSp0.mono (by omega))
  have hCall := bind_loadU64_ok hCall; have ⟨hCurGtLastB, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU8_ok hCall; have hCall := bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  let lastSlot := sCk.readU64 (mData + MktOff.lastOracleSlot)
  let oldPrice := sCk.readU64 (mData + MktOff.markPrice)
  let newPrice := sCk.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  let diff := if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice
  have hCurGtLast : lastSlot.toNat < curSlot.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hCurGtLastB)
  have hDiffNat : natAbsDiff newPrice.toNat oldPrice.toNat = diff.toNat := by
    unfold natAbsDiff; dsimp only [diff]
    by_cases h : newPrice ≥ oldPrice
    · have hLe : oldPrice.toNat ≤ newPrice.toNat := UInt64.le_iff_toNat_le.mp h
      simp only [h, ↓reduceIte, u64_sub_toNat_noWrap hLe]; split <;> omega
    · have hLt : newPrice.toNat < oldPrice.toNat := Nat.lt_of_not_ge fun hle => h (UInt64.le_iff_toNat_le.mpr hle)
      simp only [h, ↓reduceIte, u64_sub_toNat_noWrap (Nat.le_of_lt hLt)]; split <;> omega
  let isEmpty := (sCk.readU64 (mData + MktOff.oiLong) == 0 && sCk.readU64 (mData + MktOff.oiShort) == 0 &&
                  sCk.readU64 (mData + MktOff.rawBasisLong) == 0 && sCk.readU64 (mData + MktOff.rawBasisShort) == 0)
  have hMPre : ∀ off : UInt64, off.toNat + 8 ≤ 400 → sCk.readU64 (mData + off) = byteArrayReadU64 mPre.data off.toNat := fun off ho => by
    have hS : MktOff.size.toNat = 400 := rfl
    have hNW := (hm.off_noWrap (off := off) (w := 8) (by omega) (by decide)).2.1
    have hOff := (hm.off_noWrap (off := off) (w := 8) (by omega) (by decide)).1
    have hEq := readU64_eq_of_mem_agree (s1 := sCk) (s2 := sPre) hNW fun x hx =>
      hAccCk x (by unfold inSpanNat at hx; have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); have := hm.1; omega)
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 off.toNat (by rw [hOr0, hmSz]; omega)
    rw [hOr0, UInt64.ofNat_toNat] at hPre; exact hEq.trans hPre
  have hBranch : memEqOutside sPost.mem sCk.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) ∧
      (isEmpty = true → sPost.readU8 (mData + MktOff.deficitMode) = 0 ∨ sPost.readU8 (mData + MktOff.deficitMode) = sPre.readU8 (mData + MktOff.deficitMode)) ∧
      (isEmpty = false →
        (sCk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sCk.readU64 (mData + MktOff.rawBasisLong)).toNat →
        (sCk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sCk.readU64 (mData + MktOff.rawBasisShort)).toNat →
        (sCk.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat → (sCk.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat →
        let effBps := effOracleMaxMoveBps lastSlot.toNat curSlot.toNat (sCk.readU64 (mData + MktOff.maxMoveBps)).toNat
        let maxMove := mulDivNat oldPrice.toNat effBps BPS_DEN.toNat
        sPost.readU64 (mData + MktOff.markPrice) = newPrice ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = curSlot ∧
        natAbsDiff (sPost.readU64 (mData + MktOff.markPrice)).toNat oldPrice.toNat ≤ maxMove ∧
        natAbsDiff (sPost.readU64 (mData + MktOff.kLong)).toNat (sCk.readU64 (mData + MktOff.kLong)).toNat ≤ maxMove ∧
        natAbsDiff (sPost.readU64 (mData + MktOff.kShort)).toNat (sCk.readU64 (mData + MktOff.kShort)).toNat ≤ maxMove) := by
    let W := MemStackOr (UpdateOracleWriteSet mData isEmpty)
    by_cases hE : isEmpty = true
    · have hE' := hE; dsimp only [isEmpty, mData, specs] at hE'; simp only [hE', ↓reduceIte] at hCall
      have ⟨_, hCall⟩ := bind_require_ok hCall
      rcases (bind_ok_iff ..).mp hCall with ⟨_, s1, hs1, hCall⟩; rw [storeU64_ok_iff] at hs1
      have hCall := bind_loadU64_ok hCall; rcases do_if_jp_ok hCall with ⟨s2, hs2, hCall⟩
      rcases (bind_ok_iff ..).mp hCall with ⟨_, s3, hs3, hTail⟩; rw [storeU64_ok_iff] at hs3
      have hS1 : memEqOutside s1.mem sCk.mem W ∧ s1.stackSp = sCk.stackSp :=
        ⟨fun x hx => by rw [hs1]; exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))), by rw [hs1]; rfl⟩
      have hS2 : memEqOutside s2.mem s1.mem W ∧ s2.stackSp = s1.stackSp ∧
          (s2.readU8 (mData + MktOff.deficitMode) = 0 ∨ s2.readU8 (mData + MktOff.deficitMode) = sPre.readU8 (mData + MktOff.deficitMode)) := by
        rcases (do_when_ok_iff ..).mp hs2 with ⟨_, hW⟩ | ⟨_, rfl⟩
        · rw [storeU8_ok_iff] at hW
          exact ⟨fun x hx => by rw [hW]; exact mem_writeU8_ne _ _ x _ (fun he => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hE, he⟩)))))))),
            by rw [hW]; rfl, Or.inl (by rw [hW, readU8_writeU8_same])⟩
        · refine ⟨memEqOutside_refl _ _, rfl, Or.inr ?_⟩
          have hD5 := (hm.off_noWrap (off := MktOff.deficitMode) (w := 1) (by decide) (by decide)).1
          have h120 := (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).1
          change s2.mem _ = sPre.mem _
          rw [hs1, mem_writeU64_outside_span _ _ _ _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1
                (by unfold inSpan; rw [hD5, h120]; have : MktOff.deficitMode.toNat = 5 := rfl; have : MktOff.lastRampSlot.toNat = 120 := rfl; omega),
              hAccCk _ (by change ¬ ((AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.deficitMode).toNat < STACK_MEM_HI.toNat); rw [hD5]; have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); have := hm.1; omega)]
      have hS3 : memEqOutside s3.mem s2.mem W ∧ s3.stackSp = s2.stackSp :=
        ⟨fun x hx => by rw [hs3]; exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))), by rw [hs3]; rfl⟩
      have hRoom3 : StackRoom s3 160 := by unfold StackRoom; rw [hS3.2, hS2.2.1, hS1.2]; exact hRoomCk.mono (by omega)
      refine ⟨memEqOutside_trans (updateOracle_tail_spec mData isEmpty _ _ _ _ _ _ _ _ _ s3 sPost hm hRoom3 hTail) (memEqOutside_trans hS3.1 (memEqOutside_trans hS2.1 hS1.1)), fun _ => ?_, fun hF => by rw [hE] at hF; cases hF⟩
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
    · have hE' := hE; dsimp only [isEmpty, mData, specs] at hE'; simp only [hE', Bool.false_eq_true, ↓reduceIte] at hCall
      have hCall := bind_loadU64_ok hCall
      rcases (bind_ok_iff ..).mp hCall with ⟨maxAllowed, s1, hMul, hCall⟩
      have ⟨_, hMaxEq, _, _, hSt1, hFr1, _, _⟩ := mulDiv64_full_spec _ _ BPS_DEN maxAllowed sCk s1 (hRoomCk.mono (by omega)) hMul
      have hRoom1 : StackRoom s1 200 := hSt1.room_after (need := 200) (hRoomCk.mono (by omega))
      have hCall := bind_loadU64_ok hCall
      let rawMaxMove := sCk.readU64 (mData + MktOff.maxMoveBps)
      let effMaxMove := if (curSlot == lastSlot + 1) && decide (rawMaxMove > 1) then rawMaxMove >>> 1 else rawMaxMove
      have hEffBpsEq : effMaxMove.toNat = effOracleMaxMoveBps lastSlot.toNat curSlot.toNat rawMaxMove.toNat := by
        have hLast1 : (lastSlot + 1).toNat = lastSlot.toNat + 1 := ptr_add 1 1 (by have := curSlot.toNat_lt; omega)
        have hShr : (rawMaxMove >>> 1).toNat = rawMaxMove.toNat / 2 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
        unfold effOracleMaxMoveBps; dsimp only [effMaxMove]
        by_cases hC : curSlot.toNat = lastSlot.toNat + 1 ∧ 1 < rawMaxMove.toNat
        · have hB1 : (curSlot == lastSlot + 1) = true := beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hLast1]; exact hC.1))
          have hB2 : decide (rawMaxMove > 1) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (show (1 : UInt64).toNat < rawMaxMove.toNat from hC.2))
          simp only [hC.1, hC.2, and_self, hB1, hB2, Bool.and_self, ↓reduceIte, hShr]
        · have hBf : ((curSlot == lastSlot + 1) && decide (rawMaxMove > 1)) = false := by
            cases hb1 : (curSlot == lastSlot + 1)
            · rfl
            · cases hb2 : decide (rawMaxMove > 1)
              · rfl
              · exfalso; apply hC; refine ⟨?_, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hb2)⟩
                have := congrArg UInt64.toNat (beq_iff_eq.mp hb1); rw [hLast1] at this; exact this
          simp only [hC, hBf, Bool.false_eq_true, ↓reduceIte]
      have hMaxAllowedEq : maxAllowed.toNat = mulDivNat oldPrice.toNat (effOracleMaxMoveBps lastSlot.toNat curSlot.toNat rawMaxMove.toNat) BPS_DEN.toNat := by
        rw [hMaxEq, MathSpecs.floorMulDiv_eq_mulDivNat, hEffBpsEq]
      have hFieldPres : ∀ (s3 : SvmState),
          memEqOutside s3.mem sCk.mem (MemStackOr (fun x => inSpan (mData + MktOff.premiumEwma) 8 x ∨ inSpan (mData + MktOff.lastRampSlot) 8 x)) →
          ∀ o : UInt64, (o = MktOff.adlLong ∨ o = MktOff.adlShort ∨ o = MktOff.kLong ∨ o = MktOff.kShort) →
          s3.readU64 (mData + o) = sCk.readU64 (mData + o) := fun s3 hM3 o ho => by
        have hFit : o.toNat + 8 ≤ MktOff.size.toNat := by rcases ho with rfl | rfl | rfl | rfl <;> decide
        have hO := hm.off_noWrap (off := o) (w := 8) hFit (by decide)
        apply readU64_eq_of_memEqRange hO.2.1; intro x hx; apply hM3 x
        rintro (hSt | hP | hR)
        · have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
          unfold inSpan at hx; have := hm.1; omega
        · rcases ho with rfl | rfl | rfl | rfl <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx hP
        · rcases ho with rfl | rfl | rfl | rfl <;> exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx hR
      have hRest : memEqOutside sPost.mem s1.mem W ∧
          ((sCk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sCk.readU64 (mData + MktOff.rawBasisLong)).toNat →
           (sCk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sCk.readU64 (mData + MktOff.rawBasisShort)).toNat →
           (sCk.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat → (sCk.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat →
           sPost.readU64 (mData + MktOff.markPrice) = newPrice ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = curSlot ∧
           natAbsDiff (sPost.readU64 (mData + MktOff.markPrice)).toNat oldPrice.toNat ≤ maxAllowed.toNat ∧
           natAbsDiff (sPost.readU64 (mData + MktOff.kLong)).toNat (sCk.readU64 (mData + MktOff.kLong)).toNat ≤ maxAllowed.toNat ∧
           natAbsDiff (sPost.readU64 (mData + MktOff.kShort)).toNat (sCk.readU64 (mData + MktOff.kShort)).toNat ≤ maxAllowed.toNat) := by
        let WPre := MemStackOr (fun x => inSpan (mData + MktOff.premiumEwma) 8 x ∨ inSpan (mData + MktOff.lastRampSlot) 8 x)
        have hTailClamp : ∀ (s3 : SvmState) (fe : UInt64) (fs : UInt8), StackRoom s3 160 → memEqOutside s3.mem s1.mem W → memEqOutside s3.mem sCk.mem WPre →
            diff.toNat + fe.toNat ≤ maxAllowed.toNat →
            (do let maxOiCur := if sCk.readU64 (mData + MktOff.oiLong) > sCk.readU64 (mData + MktOff.oiShort) then sCk.readU64 (mData + MktOff.oiLong) else sCk.readU64 (mData + MktOff.oiShort)
                if maxOiCur > 0 then let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE; SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
                oracleAfterNotDo mData curSlot newPrice oldPrice (sCk.readU64 (mData + MktOff.oiLong)) (sCk.readU64 (mData + MktOff.oiShort))
                  (sCk.readU64 (mData + MktOff.rawBasisLong)) (sCk.readU64 (mData + MktOff.rawBasisShort)) fe fs) s3 = .ok () sPost →
            memEqOutside sPost.mem s1.mem W ∧
            ((sCk.readU64 (mData + MktOff.oiLong)).toNat ≤ (sCk.readU64 (mData + MktOff.rawBasisLong)).toNat →
             (sCk.readU64 (mData + MktOff.oiShort)).toNat ≤ (sCk.readU64 (mData + MktOff.rawBasisShort)).toNat →
             (sCk.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat → (sCk.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat →
             sPost.readU64 (mData + MktOff.markPrice) = newPrice ∧ sPost.readU64 (mData + MktOff.lastOracleSlot) = curSlot ∧
             natAbsDiff (sPost.readU64 (mData + MktOff.markPrice)).toNat oldPrice.toNat ≤ maxAllowed.toNat ∧
             natAbsDiff (sPost.readU64 (mData + MktOff.kLong)).toNat (sCk.readU64 (mData + MktOff.kLong)).toNat ≤ maxAllowed.toNat ∧
             natAbsDiff (sPost.readU64 (mData + MktOff.kShort)).toNat (sCk.readU64 (mData + MktOff.kShort)).toNat ≤ maxAllowed.toNat) := fun s3 fe fs hRoom3 hW3 hPre3 hTotLe hTail =>
          ⟨memEqOutside_trans (updateOracle_tail_spec mData isEmpty _ _ _ _ _ _ _ _ _ s3 sPost hm hRoom3 hTail) hW3, fun hOiL hOiS hAL hAS => by
            have ⟨hP', hS', hKL', hKS'⟩ := KernelSpecs.kernel_updateOracle_tail_clamp_spec mData oldPrice newPrice diff _ _ _ _ curSlot fe fs s3 sPost hm (hRoom3.mono (by omega))
              hOiL hOiS (by rw [hFieldPres s3 hPre3 MktOff.adlLong (Or.inl rfl)]; exact hAL) (by rw [hFieldPres s3 hPre3 MktOff.adlShort (Or.inr (Or.inl rfl))]; exact hAS) hTail
            rw [hFieldPres s3 hPre3 MktOff.kLong (Or.inr (Or.inr (Or.inl rfl)))] at hKL'
            rw [hFieldPres s3 hPre3 MktOff.kShort (Or.inr (Or.inr (Or.inr rfl)))] at hKS'
            exact ⟨hP', hS', by rw [hP', hDiffNat]; omega, Nat.le_trans hKL' hTotLe, Nat.le_trans hKS' hTotLe⟩⟩
        have hRamp : ∀ {st s3 : SvmState} {cond : Prop} [Decidable cond], (if cond then storeU64 mData MktOff.lastRampSlot curSlot else pure ()) st = .ok () s3 →
            memEqOutside s3.mem st.mem W ∧ memEqOutside s3.mem st.mem WPre ∧ s3.stackSp = st.stackSp := fun h => by
          rcases (do_when_ok_iff ..).mp h with ⟨_, hW⟩ | ⟨_, rfl⟩
          · rw [storeU64_ok_iff] at hW
            exact ⟨fun x hx => by rw [hW]; exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                   fun x hx => by rw [hW]; exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr h))), by rw [hW]; rfl⟩
          · exact ⟨memEqOutside_refl _ _, memEqOutside_refl _ _, rfl⟩
        by_cases hCfg : (s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.fundingCfg) != 0) = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd hCfg h)] at hCall
          have ⟨_, hCall⟩ := bind_require_ok hCall; have ⟨hDiffLeB, hCall⟩ := bind_require_ok hCall
          have hDiffLe : diff.toNat ≤ maxAllowed.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hDiffLeB)
          have hCall := bind_loadU64_ok hCall
          rcases (bind_ok_iff ..).mp hCall with ⟨_, s1c, hChkF, hCall⟩; have ⟨hs1c, _⟩ := kernel_checkFundingCfg_spec _ _ _ s1 s1c hChkF; subst s1c
          have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
          rcases (bind_ok_iff ..).mp hCall with ⟨⟨fs, fe, nextPrem⟩, s1f, hComp, hCall⟩
          have ⟨hAccF, hStF, hFeLeRem, _⟩ := kernel_computeBuiltInFunding_spec _ _ _ _ _ fs fe nextPrem s1 s1f (hRoom1.mono (by omega)) hComp
          rcases (bind_ok_iff ..).mp hCall with ⟨_, s2, hs2, hCall⟩; rw [storeU64_ok_iff] at hs2
          have hRoom2 : StackRoom s2 168 := by have := hStF.room_after (need := 168) (hRoom1.mono (by omega)); unfold StackRoom at this ⊢; rw [hs2]; exact this
          have hW2 : memEqOutside s2.mem s1.mem W := fun x hx => by
            rw [hs2, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))), hAccF x (fun h => hx (Or.inl h))]
          have hW2Pre : memEqOutside s2.mem sCk.mem WPre := fun x hx => by
            rw [hs2, mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).2.1 (fun h => hx (Or.inr (Or.inl h))), hAccF x (fun h => hx (Or.inl h)), hFr1 x (fun h => hx (Or.inl h))]
          rcases do_if_jp_ok hCall with ⟨s3, hs3, hTail⟩; have hS3 := hRamp hs3
          exact hTailClamp s3 fe fs (by unfold StackRoom; rw [hS3.2.2]; exact hRoom2.mono (by omega)) (memEqOutside_trans hS3.1 hW2) (memEqOutside_trans hS3.2.1 hW2Pre)
            (by have hFeLe : fe.toNat ≤ (maxAllowed - diff).toNat := hFeLeRem; rw [u64_sub_toNat_noWrap hDiffLe] at hFeLe; omega) hTail
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hCfg)] at hCall
          have ⟨_, hCall⟩ := bind_require_ok hCall
          have ⟨hDiffLeB, hCall⟩ := bind_require_ok hCall
          rcases do_if_jp_ok hCall with ⟨s3, hs3, hTail⟩; have hS3 := hRamp hs3
          exact hTailClamp s3 0 0 (by unfold StackRoom; rw [hS3.2.2]; exact hRoom1.mono (by omega)) hS3.1
            (memEqOutside_trans hS3.2.1 (memEqOutside_weaken hFr1 (fun _ h => Or.inl h)))
            (by have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hDiffLeB); change diff.toNat + 0 ≤ maxAllowed.toNat; omega) hTail
      exact ⟨memEqOutside_trans hRest.1 (memEqOutside_weaken hFr1 (fun _ h => Or.inl h)), fun h => absurd h hE,
        fun _ hOiL hOiS hAL hAS => by dsimp only; rw [← hMaxAllowedEq]; exact hRest.2 hOiL hOiS hAL hAS⟩
  rcases hBranch with ⟨hPostMem, hDefEmpty, hClampNonEmpty⟩
  have hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ UpdateOracleWriteSet mData isEmpty x → sPost.mem x = sPre.mem x := fun x hx hNW => by
    have hNotSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); omega
    rw [hPostMem x (fun h => h.elim hNotSt hNW), hAccCk x hNotSt]
  have hMD : mData.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hHdr0 := slot_hdr_agree_of_memOut hB h0 hnd0 fun x hx =>
    hMemOut x (by unfold inSpanNat at hx; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; have := hI0.1; omega)
      (fun h => by have hs := updateOracleWriteSet_sub_mkt hm h; unfold inSpanNat at hx hs; rw [hMD] at hs; rw [ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)] at hx; omega)
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 mPre hB hmPre 0 h0 rfl hnd0 hWrt0 hHdr0.1 hHdr0.2
  have hmByteEq : ∀ i : Nat, i < 400 →
      (¬ (80 ≤ i ∧ i < 96) ∧ ¬ (120 ≤ i ∧ i < 128) ∧ ¬ (256 ≤ i ∧ i < 272) ∧ ¬ (352 ≤ i ∧ i < 360)) →
      (isEmpty = true → i ≠ 5) → byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hout hdef => by
    apply slot_byte_eq_of_mem_agree hB h0 rfl hnd0 hmPre hmPByte (by rw [hmSz]; exact hi)
    have hAi := u64_add_ofNat_toNat_noWrap (a := mData) (k := i) (by have : MktOff.size.toNat = 400 := rfl; have h2 := hm.2; change mData.toNat + MktOff.size.toNat < 2 ^ 64 at h2; omega)
    exact hMemOut _ (by change ACC_MEM_LO.toNat ≤ (mData + UInt64.ofNat i).toNat; rw [hAi, hMD]; have := hI0.1; omega)
      (updateOracleWriteSet_not_at hm i hi hout hdef)
  have hmPostU64 : ∀ off : Nat, off + 8 ≤ 400 →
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
        rw [hOr0, show UInt64.ofNat MktOff.deficitMode.toNat = MktOff.deficitMode from rfl] at hPre; exact hEq.trans (hPre.trans hD0)
    · exact (hmByteEq MktOff.deficitMode.toNat (by decide) (by have : MktOff.deficitMode.toNat = 5 := rfl; omega) (fun h => absurd h hE)).trans hD0
  have hPostIns : acctMktInsurance mPost = acctMktInsurance mPre := hmPostU64 184 (by decide) (fun j hj => by omega)
  have hPostFront : acctMktInsFronted mPost = acctMktInsFronted mPre := hmPostU64 360 (by decide) (fun j hj => by omega)
  have hPostMaxFront : acctMktMaxFrontBps mPost = acctMktMaxFrontBps mPre := Spec.byteArrayReadU16_eq_of_bytes fun j hj => hmByteEq (6 + j) (by omega) (by omega) (fun _ => by omega)
  have hPostOiL : acctMktOiLong mPost = acctMktOiLong mPre := hmPostU64 208 (by decide) (fun j hj => by omega); have hPostOiS : acctMktOiShort mPost = acctMktOiShort mPre := hmPostU64 216 (by decide) (fun j hj => by omega)
  have hPostRL : acctMktRawBasisLong mPost = acctMktRawBasisLong mPre := hmPostU64 224 (by decide) (fun j hj => by omega); have hPostRS : acctMktRawBasisShort mPost = acctMktRawBasisShort mPre := hmPostU64 232 (by decide) (fun j hj => by omega)
  have hPostAL : acctMktAdlLong mPost = acctMktAdlLong mPre := hmPostU64 240 (by decide) (fun j hj => by omega); have hPostAS : acctMktAdlShort mPost = acctMktAdlShort mPre := hmPostU64 248 (by decide) (fun j hj => by omega)
  have hPostRP : acctMktRealizedPool mPost = acctMktRealizedPool mPre := hmPostU64 176 (by decide) (fun j hj => by omega); have hPostPP : acctMktTotalPosPnl mPost = acctMktTotalPosPnl mPre := hmPostU64 192 (by decide) (fun j hj => by omega)
  let DirtyKeys : Pubkey → Prop := fun k => k = k0
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    hMemOut x hx fun hin => hNo 0 h0 hnd0 rfl (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hmSz]; exact Nat.le_refl _) x (updateOracleWriteSet_sub_mkt hm hin))
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (fun hCons => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdL, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      have hdNotD : ¬ DirtyKeys df.dexKey := fun h => by rw [h, hmPre] at hdA; cases hdA; exact isLiveMktAcct_not_dex hmLive hdL
      have hvNotD : ¬ DirtyKeys df.vaultTokKey := fun h => by rw [h, hmPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hmSz] at this; exact absurd this (by decide)
      exact ⟨hVT, dA, vA, commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotD hdA,
        hdL, hQM, hVP, h4B, commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotD hvA,
        hvSpl, hvM, hvO, hvD, hLe⟩)
    (fun hd _ _ h1 _ hL => by rw [hd, hmPre] at h1; cases h1; exact absurd hL (isLiveMktAcct_not_dex hmLive))
    (fun _ _ _ hd h1 h2 _ _ i hi => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      unfold MktBirthFrozenOff at hi; exact hmByteEq i (by omega) (by omega) (fun _ => by omega))
    (fun _ _ hd h1 hC => by subst hd; rw [hmPre] at h1; cases h1; exact absurd hC (isLiveMktAcct_not_closed hmLive))
    (fun _ _ hd h1 hL _ => by subst hd; rw [hmPre] at h1; cases h1; exact absurd hL (isLiveMktAcct_not_pfl hmLive))
    (fun _ _ _ hd h1 h2 hMF1 _ => by subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; rw [hPostMaxFront, hPostFront]; exact hMF1 hmLive)
    (fun _ _ _ hd h1 h2 _ => by subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact mktInsStepLaw_of_unchanged hPostIns hPostFront)
    (fun _ _ _ hd h1 h2 hL1 _ hAdl1 hNonEmpty => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      have hNotEmpty : isEmpty = false := by
        cases hb : isEmpty
        · rfl
        · exfalso; simp only [isEmpty, Bool.and_eq_true, beq_iff_eq] at hb
          rcases hNonEmpty with h | h | h | h
          · exact h ((hMPre MktOff.oiLong (by decide)).symm.trans hb.1.1.1)
          · exact h ((hMPre MktOff.oiShort (by decide)).symm.trans hb.1.1.2)
          · exact h ((hMPre MktOff.rawBasisLong (by decide)).symm.trans hb.1.2)
          · exact h ((hMPre MktOff.rawBasisShort (by decide)).symm.trans hb.2)
      have ⟨hLeL, hLeS, hAL, hAS, _, _, _, _⟩ := hAdl1 hL1
      have hCl := hClampNonEmpty hNotEmpty
        (by rw [hMPre MktOff.oiLong (by decide), hMPre MktOff.rawBasisLong (by decide)]; exact hLeL)
        (by rw [hMPre MktOff.oiShort (by decide), hMPre MktOff.rawBasisShort (by decide)]; exact hLeS)
        (by rw [hMPre MktOff.adlLong (by decide)]; exact hAL) (by rw [hMPre MktOff.adlShort (by decide)]; exact hAS)
      have hReadPost : ∀ off : UInt64, off.toNat + 8 ≤ 400 → byteArrayReadU64 mPost.data off.toNat = sPost.readU64 (mData + off) := fun off ho => by
        have hS : MktOff.size.toNat = 400 := rfl; have h2 := hm.2
        have hR := commitTx_slot_readU64 c metas signers sPost h0 rfl hnd0 hWrt0 hmPost off.toNat (by rw [hmPSz, hmSz]; exact ho) (by omega)
        rwa [UInt64.ofNat_toNat] at hR
      have hCurSlot : curSlot = c.slot := hCurEq.trans (serializeTx_resets_runtime c metas signers ix df.percProgId).2.2.2.1
      unfold acctMktMarkPrice acctMktLastOracleSlot acctMktMaxMoveBps acctMktKLong acctMktKShort
      rw [hReadPost MktOff.markPrice (by decide), hReadPost MktOff.lastOracleSlot (by decide),
          hReadPost MktOff.kLong (by decide), hReadPost MktOff.kShort (by decide),
          ← hMPre MktOff.markPrice (by decide), ← hMPre MktOff.lastOracleSlot (by decide),
          ← hMPre MktOff.maxMoveBps (by decide), ← hMPre MktOff.kLong (by decide), ← hMPre MktOff.kShort (by decide), ← hCurSlot]
      exact ⟨hCl.2.2.1, hCl.2.2.2.1, hCl.2.2.2.2, fun _ => ⟨by rw [hCl.2.1]; exact hCurGtLast, hCl.2.1⟩⟩)
    (fun _ _ _ hd h1 h2 hNoBk1 _ _ => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      have h1' := hNoBk1 hmLive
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
    (fun _ _ _ hd h1 h2 _ hAdl1 _ => by subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; rw [hPostOiL, hPostOiS, hPostRL, hPostRS, hPostAL, hPostAS]; exact hAdl1 hmLive)
    (fun _ _ _ hd h1 h2 _ _ _ _ _ _ => by subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact mktValueEvent_zero_of_unchanged hPostPP hPostRP hPostFront hPostOiL hPostOiS hPostRL hPostRS hPostAL hPostAS)
    (fun _ _ hd ⟨_, h1, hL1, _, _⟩ => by subst hd; rw [hmPre] at h1; cases h1; exact absurd hL1 (isLiveMktAcct_not_pfl hmLive))
    (fun _ _ hd h1 _ => by subst hd; rw [hmPre] at h1; cases h1; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ => hmPostDef0⟩)
    (fun _ _ hd hNone _ => by subst hd; rw [hmPre] at hNone; cases hNone)

/-! #### 3.3 Op 2 (`CreateMarket`) — Compiled `ChainStepSummary` (400 B `Market`, `insuranceAuth@368`) -/

private theorem createMarket_writeMkt_spec
    (dex oracleAuth : AccountView) (mData ixPtr : Ptr) (ixLen : UInt64) (maxFrontBps : UInt16)
    (mid initPrice exitWindow maxStaleness imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi minMm fundingCfg : UInt64)
    (s1 sPost : SvmState) (hm : MktPtrValid mData) (hSp : StackRoom s1 48)
    (hK0NW : (AccountView.keyPtr dex).toNat + 32 ≤ 2 ^ 64)
    (hK3NW : (AccountView.keyPtr oracleAuth).toNat + 32 ≤ 2 ^ 64)
    (hIxNW : ixLen ≥ 113 → (ixPtr + 81).toNat + 32 ≤ 2 ^ 64)
    (hIxNW2 : ixLen ≥ 155 → (ixPtr + 123).toNat + 32 ≤ 2 ^ 64)
    (hOk : (do
      Program.zeroWordsLoop mData 0 (MktOff.size >>> 3)
      storeU32 mData MktOff.magic MAGIC_MARKET; storeU8 mData MktOff.status STATUS_ACTIVE
      storeU16 mData MktOff.maxFrontBps maxFrontBps; storeU64 mData MktOff.marketId mid
      pubkeyCopy (mData + MktOff.dex) (AccountView.keyPtr dex)
      pubkeyCopy (mData + MktOff.oracleAuth) (AccountView.keyPtr oracleAuth)
      storeU64 mData MktOff.markPrice initPrice; storeU64 mData MktOff.lastOracleSlot (← Program.getClockSlot)
      storeU64 mData MktOff.exitWindow exitWindow; storeU64 mData MktOff.maxStaleness maxStaleness
      storeU64 mData MktOff.imBps imBps; storeU64 mData MktOff.mmBps mmBps
      storeU64 mData MktOff.liqFeeBps liqFeeBps; storeU64 mData MktOff.tradeFeeBps tradeFeeBps
      storeU64 mData MktOff.maxMoveBps maxMoveBps; storeU64 mData MktOff.maxOi maxOi
      storeU64 mData MktOff.adlLong ADL_ONE; storeU64 mData MktOff.adlShort ADL_ONE
      storeU64 mData MktOff.kLong K_ZERO; storeU64 mData MktOff.kShort K_ZERO
      storeU64 mData MktOff.minMm minMm
      if ixLen ≥ 113 then pubkeyCopy (mData + MktOff.rewardRecipient) (ixPtr + 81)
      storeU64 mData MktOff.fundingCfg fundingCfg; storeU64 mData MktOff.premiumEwma PREM_ZERO
      if ixLen ≥ 155 then pubkeyCopy (mData + MktOff.insuranceAuth) (ixPtr + 123)) s1 = .ok () sPost) :
    memEqOutside sPost.mem s1.mem (MemStackOr (inSpanNat mData MktOff.size.toNat)) ∧
    sPost.readU32 (mData + 0) = MAGIC_MARKET ∧ sPost.readU16 (mData + MktOff.maxFrontBps) = maxFrontBps ∧
    sPost.readU64 (mData + MktOff.oiLong) = 0 ∧ sPost.readU64 (mData + MktOff.oiShort) = 0 ∧
    sPost.readU64 (mData + MktOff.rawBasisLong) = 0 ∧ sPost.readU64 (mData + MktOff.rawBasisShort) = 0 ∧
    sPost.readU64 (mData + MktOff.adlLong) = ADL_ONE ∧ sPost.readU64 (mData + MktOff.adlShort) = ADL_ONE ∧
    sPost.readU64 (mData + MktOff.insFronted) = 0 := by
  have hS : MktOff.size.toNat = 400 := rfl
  have hNW : mData.toNat + 400 ≤ 2 ^ 64 := by have := hm.2; omega
  have hOff : ∀ c : UInt64, c.toNat < 400 → (mData + c).toNat = mData.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff ..).mp hOk with ⟨_, z0, hz0, k⟩
  have hZW := zeroWordsLoop_writesWithin mData 0 (MktOff.size >>> 3) (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 400 := (by decide); omega) (by decide) s1 () z0 hz0
  have hZBytes := zeroWordsLoop_zero_bytes mData 0 (MktOff.size >>> 3) (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 400 := (by decide); omega) (by decide) s1 z0 hz0
  have hZSp := zeroWordsLoop_stackSp mData 0 (MktOff.size >>> 3) s1 z0 hz0
  rcases (bind_ok_iff ..).mp k with ⟨_, t1, ht1, k⟩; rw [storeU32_ok_iff] at ht1; rcases (bind_ok_iff ..).mp k with ⟨_, t2, ht2, k⟩; rw [storeU8_ok_iff] at ht2
  rcases (bind_ok_iff ..).mp k with ⟨_, t2b, ht2b, k⟩; rw [storeU16_ok_iff] at ht2b; rcases (bind_ok_iff ..).mp k with ⟨_, t3, ht3, k⟩; rw [storeU64_ok_iff] at ht3
  rcases (bind_ok_iff ..).mp k with ⟨_, t4, ht4, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, t5, ht5, k⟩
  rcases (bind_ok_iff ..).mp k with ⟨_, t6, ht6, k⟩; rw [storeU64_ok_iff] at ht6; rcases (bind_ok_iff ..).mp k with ⟨clk, t6c, hClk, k⟩
  rcases (bind_ok_iff ..).mp k with ⟨_, t7, ht7, k⟩; rw [storeU64_ok_iff] at ht7; rcases (bind_ok_iff ..).mp k with ⟨_, t8, ht8, k⟩; rw [storeU64_ok_iff] at ht8
  rcases (bind_ok_iff ..).mp k with ⟨_, t9, ht9, k⟩; rw [storeU64_ok_iff] at ht9; rcases (bind_ok_iff ..).mp k with ⟨_, t10, ht10, k⟩; rw [storeU64_ok_iff] at ht10
  rcases (bind_ok_iff ..).mp k with ⟨_, t11, ht11, k⟩; rw [storeU64_ok_iff] at ht11; rcases (bind_ok_iff ..).mp k with ⟨_, t12, ht12, k⟩; rw [storeU64_ok_iff] at ht12
  rcases (bind_ok_iff ..).mp k with ⟨_, t13, ht13, k⟩; rw [storeU64_ok_iff] at ht13; rcases (bind_ok_iff ..).mp k with ⟨_, t14, ht14, k⟩; rw [storeU64_ok_iff] at ht14
  rcases (bind_ok_iff ..).mp k with ⟨_, t15, ht15, k⟩; rw [storeU64_ok_iff] at ht15; rcases (bind_ok_iff ..).mp k with ⟨_, t16, ht16, k⟩; rw [storeU64_ok_iff] at ht16
  rcases (bind_ok_iff ..).mp k with ⟨_, t17, ht17, k⟩; rw [storeU64_ok_iff] at ht17; rcases (bind_ok_iff ..).mp k with ⟨_, t18, ht18, k⟩; rw [storeU64_ok_iff] at ht18
  rcases (bind_ok_iff ..).mp k with ⟨_, t19, ht19, k⟩; rw [storeU64_ok_iff] at ht19; rcases (bind_ok_iff ..).mp k with ⟨_, t20, ht20, k⟩; rw [storeU64_ok_iff] at ht20
  rcases do_if_jp_ok k with ⟨t21, ht21, k⟩
  rcases (bind_ok_iff ..).mp k with ⟨_, t22, ht22, k⟩; rw [storeU64_ok_iff] at ht22; rcases (bind_ok_iff ..).mp k with ⟨_, t23, ht23, ht24⟩; rw [storeU64_ok_iff] at ht23
  have hPC4 := pubkeyCopy_ok_spec _ _ t3 t4 (by rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega) hK0NW ht4
  have hPC5 := pubkeyCopy_ok_spec _ _ t4 t5 (by rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega) hK3NW ht5
  have hSp6 : StackRoom t6 41 := by
    have hE : t6.stackSp = s1.stackSp := by rw [ht6]; change t5.stackSp = _; rw [hPC5.1, hPC4.1, ht3, ht2b, ht2, ht1]; exact hZSp
    unfold StackRoom; rw [hE]; exact ⟨by have := hSp.1; omega, hSp.2⟩
  have ⟨_, hAccClk, _⟩ := getClockSlot_step clk t6 t6c hSp6 hClk
  have hT21 : ∀ x : UInt64, ¬ inSpanNat (mData + MktOff.rewardRecipient) 32 x → t21.mem x = t20.mem x := fun x hx => by
    rcases (do_when_ok_iff ..).mp ht21 with ⟨hGe, hC⟩ | ⟨_, hC⟩
    · exact (pubkeyCopy_ok_spec _ _ t20 t21 (by rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 312 := rfl; omega) (hIxNW hGe) hC).2.2.2.2 x hx
    · subst t21; rfl
  have hT24 : ∀ x : UInt64, ¬ inSpanNat (mData + MktOff.insuranceAuth) 32 x → sPost.mem x = t23.mem x := fun x hx => by
    rcases (do_when_ok_iff ..).mp ht24 with ⟨hGe, hC⟩ | ⟨_, hC⟩
    · exact (pubkeyCopy_ok_spec _ _ t23 sPost (by rw [hOff MktOff.insuranceAuth (by decide)]; have : MktOff.insuranceAuth.toNat = 368 := rfl; omega) (hIxNW2 hGe) hC).2.2.2.2 x hx
    · subst sPost; rfl
  have hW64O : ∀ {a b : SvmState} {c v x : UInt64} (cn : Nat), b = a.writeU64 (mData + c) v → c.toNat = cn → cn + 8 ≤ 400 →
      (x.toNat < mData.toNat + cn ∨ mData.toNat + cn + 8 ≤ x.toNat) → b.mem x = a.mem x :=
    fun cn h hcn hc hd => w64_mem_out _ h (by rw [hOff _ (by omega), hcn]; omega) (by rw [hOff _ (by omega), hcn]; exact hd)
  have hAfter_t17 : ∀ x : UInt64, mData.toNat ≤ x.toNat → (x.toNat < mData.toNat + 256 ∨ (mData.toNat + 360 ≤ x.toNat ∧ x.toNat < mData.toNat + 368)) → sPost.mem x = t17.mem x := fun x hx1 hx2 => by
    rw [hT24 x (by unfold inSpanNat; rw [hOff MktOff.insuranceAuth (by decide)]; have : MktOff.insuranceAuth.toNat = 368 := rfl; omega),
        hW64O 352 ht23 rfl (by omega) (by omega), hW64O 344 ht22 rfl (by omega) (by omega),
        hT21 x (by unfold inSpanNat; rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 312 := rfl; omega),
        hW64O 296 ht20 rfl (by omega) (by omega), hW64O 264 ht19 rfl (by omega) (by omega), hW64O 256 ht18 rfl (by omega) (by omega)]
  have hAfter_t2b : ∀ x : UInt64, mData.toNat ≤ x.toNat →
      (x.toNat < mData.toNat + 8 ∨ (mData.toNat + 208 ≤ x.toNat ∧ x.toNat < mData.toNat + 240) ∨ (mData.toNat + 360 ≤ x.toNat ∧ x.toNat < mData.toNat + 368)) →
      sPost.mem x = t2b.mem x := fun x hx1 hx2 => by
    rw [hAfter_t17 x hx1 (by omega),
        hW64O 248 ht17 rfl (by omega) (by omega), hW64O 240 ht16 rfl (by omega) (by omega), hW64O 168 ht15 rfl (by omega) (by omega),
        hW64O 160 ht14 rfl (by omega) (by omega), hW64O 152 ht13 rfl (by omega) (by omega), hW64O 144 ht12 rfl (by omega) (by omega),
        hW64O 136 ht11 rfl (by omega) (by omega), hW64O 128 ht10 rfl (by omega) (by omega), hW64O 112 ht9 rfl (by omega) (by omega),
        hW64O 104 ht8 rfl (by omega) (by omega), hW64O 88 ht7 rfl (by omega) (by omega),
        hAccClk x (by have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); have := hm.1; omega),
        hW64O 80 ht6 rfl (by omega) (by omega),
        hPC5.2.2.2.2 x (by unfold inSpanNat; rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega),
        hPC4.2.2.2.2 x (by unfold inSpanNat; rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega),
        hW64O 8 ht3 rfl (by omega) (by omega)]
  have hZeroF : ∀ c : UInt64, ((208 ≤ c.toNat ∧ c.toNat + 8 ≤ 240) ∨ (360 ≤ c.toNat ∧ c.toNat + 8 ≤ 368)) → sPost.readU64 (mData + c) = 0 := fun c hc =>
    readU64_zero_of_zero_bytes (by rw [hOff c (by omega)]; omega) fun x hx => by
      unfold inSpanNat at hx; rw [hOff c (by omega)] at hx
      rw [hAfter_t2b x (by omega) (by omega),
          w16_mem_out x ht2b (by rw [hOff MktOff.maxFrontBps (by decide)]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega) (Or.inr (by rw [hOff MktOff.maxFrontBps (by decide)]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega)),
          w8_mem_out x ht2 (by rw [hOff MktOff.status (by decide)]; have : MktOff.status.toNat = 4 := rfl; omega),
          w32_mem_out x ht1 (by rw [hOff MktOff.magic (by decide)]; have : MktOff.magic.toNat = 0 := rfl; omega) (Or.inr (by rw [hOff MktOff.magic (by decide)]; have : MktOff.magic.toNat = 0 := rfl; omega))]
      exact hZBytes x (by unfold inSpanNat; rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 400 := (by decide); omega)
  refine ⟨fun x hx => ?_, ?_, ?_, hZeroF MktOff.oiLong (Or.inl (by decide)), hZeroF MktOff.oiShort (Or.inl (by decide)),
    hZeroF MktOff.rawBasisLong (Or.inl (by decide)), hZeroF MktOff.rawBasisShort (Or.inl (by decide)), ?_, ?_, hZeroF MktOff.insFronted (Or.inr (by decide))⟩
  · have hNotSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
    have hNotIn : ¬ inSpanNat mData 400 x := fun h => hx (Or.inr h)
    have hxO : x.toNat < mData.toNat ∨ mData.toNat + 400 ≤ x.toNat := by unfold inSpanNat at hNotIn; omega
    rw [hT24 x (not_inSpanNat_of_bounds (by rw [hOff MktOff.insuranceAuth (by decide)]; omega) (by rw [hOff MktOff.insuranceAuth (by decide)]; have : MktOff.insuranceAuth.toNat = 368 := rfl; omega) hxO),
        w64_mem_out_off x ht23 hNW (by decide) hxO, w64_mem_out_off x ht22 hNW (by decide) hxO,
        hT21 x (not_inSpanNat_of_bounds (by rw [hOff MktOff.rewardRecipient (by decide)]; omega) (by rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 312 := rfl; omega) hxO),
        w64_mem_out_off x ht20 hNW (by decide) hxO, w64_mem_out_off x ht19 hNW (by decide) hxO, w64_mem_out_off x ht18 hNW (by decide) hxO,
        w64_mem_out_off x ht17 hNW (by decide) hxO, w64_mem_out_off x ht16 hNW (by decide) hxO, w64_mem_out_off x ht15 hNW (by decide) hxO,
        w64_mem_out_off x ht14 hNW (by decide) hxO, w64_mem_out_off x ht13 hNW (by decide) hxO, w64_mem_out_off x ht12 hNW (by decide) hxO,
        w64_mem_out_off x ht11 hNW (by decide) hxO, w64_mem_out_off x ht10 hNW (by decide) hxO, w64_mem_out_off x ht9 hNW (by decide) hxO,
        w64_mem_out_off x ht8 hNW (by decide) hxO, w64_mem_out_off x ht7 hNW (by decide) hxO, hAccClk x hNotSt,
        w64_mem_out_off x ht6 hNW (by decide) hxO,
        hPC5.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [hOff MktOff.oracleAuth (by decide)]; omega) (by rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega) hxO),
        hPC4.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [hOff MktOff.dex (by decide)]; omega) (by rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega) hxO),
        w64_mem_out_off x ht3 hNW (by decide) hxO, w16_mem_out_off x ht2b hNW (by decide) hxO,
        w8_mem_out_off x ht2 hNW (by decide) hxO, w32_mem_out_off x ht1 hNW (by decide) hxO,
        hZW x (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 400 := (by decide); rw [this]; exact hNotIn)]
  · rw [readU32_eq_of_mem_agree (s2 := t1) (by rw [u64_add_0]; omega) (fun x hx => by
      unfold inSpanNat at hx; rw [u64_add_0] at hx
      rw [hAfter_t2b x hx.1 (Or.inl (by omega)),
          w16_mem_out x ht2b (by rw [hOff MktOff.maxFrontBps (by decide)]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega) (Or.inl (by rw [hOff MktOff.maxFrontBps (by decide)]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega)),
          w8_mem_out x ht2 (by rw [hOff MktOff.status (by decide)]; have : MktOff.status.toNat = 4 := rfl; omega)]),
      ht1, show MktOff.magic = 0 from rfl, readU32_writeU32_same]
  · rw [readU16_eq_of_mem_agree (s2 := t2b) (by rw [hOff MktOff.maxFrontBps (by decide)]; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega)
      (fun x hx => hAfter_t2b x (by unfold inSpanNat at hx; rw [hOff MktOff.maxFrontBps (by decide)] at hx; omega) (Or.inl (by unfold inSpanNat at hx; rw [hOff MktOff.maxFrontBps (by decide)] at hx; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega))),
      ht2b, readU16_writeU16_same]
  · rw [readU64_eq_of_mem_agree (s2 := t17) (by rw [hOff MktOff.adlLong (by decide)]; have : MktOff.adlLong.toNat = 240 := rfl; omega)
      (fun x hx => hAfter_t17 x (by unfold inSpanNat at hx; rw [hOff MktOff.adlLong (by decide)] at hx; omega) (Or.inl (by unfold inSpanNat at hx; rw [hOff MktOff.adlLong (by decide)] at hx; have : MktOff.adlLong.toNat = 240 := rfl; omega))),
      ht17, readU64_writeU64_disjoint_span _ _ _ _ (by rw [hOff MktOff.adlShort (by decide)]; have : MktOff.adlShort.toNat = 248 := rfl; omega)
        (by rw [hOff MktOff.adlLong (by decide)]; have : MktOff.adlLong.toNat = 240 := rfl; omega)
        (by unfold spansDisjoint; rw [hOff MktOff.adlLong (by decide), hOff MktOff.adlShort (by decide)]; have : MktOff.adlLong.toNat = 240 := rfl; have : MktOff.adlShort.toNat = 248 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega),
      ht16, SvmState.readU64_writeU64_same]
  · rw [readU64_eq_of_mem_agree (s2 := t17) (by rw [hOff MktOff.adlShort (by decide)]; have : MktOff.adlShort.toNat = 248 := rfl; omega)
      (fun x hx => hAfter_t17 x (by unfold inSpanNat at hx; rw [hOff MktOff.adlShort (by decide)] at hx; omega) (Or.inl (by unfold inSpanNat at hx; rw [hOff MktOff.adlShort (by decide)] at hx; have : MktOff.adlShort.toNat = 248 := rfl; omega))),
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
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨_, _, _, _, _, _, _⟩, _, hP, hCall⟩
  rcases hv.parse5_ok hP with ⟨rfl, hLen5, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hMLen : 5 ≤ metas.length := by rw [txAccSpecs_length] at hLen5; exact hLen5
  obtain ⟨h0, h1, h3⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 3 < metas.length := ⟨by omega, by omega, by omega⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hm0, hCall⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hm1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, _, hCall⟩; rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hm3, hCall⟩
  have hnd0 : (specs[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hm0).1
  have hnd1 : (specs[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hm1).1
  have hnd3 : (specs[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff ..).mp hm3).1
  rcases (bind_ok_iff ..).mp hCall with ⟨_, s0', hRes, hCall⟩; have hs0' : s0' = sPre := ((AccountView.resolveDup_ok_iff ..).mp hRes).1; subst s0'
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChkD, hCall⟩; rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hCall with ⟨_, hChkM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key
  have hWrt0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWrtD).1
  obtain ⟨dPre, hdPre, hdLive, hdV, _, _, _⟩ := Spec.requireDexAcct_ok rfl hB h0 hnd0 hChkD
  obtain ⟨hWrt1, mPre, hmPre, hmOwn, hmSz, hmMag⟩ := slot_checked_fresh4 hB h1 hnd1 (by decide) hChkM
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0; have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1; have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) := slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz])
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  rcases do_if_val_jp_ok hCall with ⟨fundingCfg, sF, hFndL, hCall⟩
  have hsF : sF = sPre := by by_cases h : UInt64.ofNat ix.size ≥ 121 <;> simp only [h, ↓reduceIte, loadU64_ok_iff, pure_ok_iff] at hFndL <;> exact hFndL.2
  subst sF; dsimp only at hCall
  rcases do_if_val_jp_ok hCall with ⟨maxFrontBps, sMF, hMFL, hCall⟩
  have hsMF : sMF = sPre := by by_cases h : UInt64.ofNat ix.size ≥ 123 <;> simp only [h, ↓reduceIte, loadU16_ok_iff, pure_ok_iff] at hMFL <;> exact hMFL.2
  subst sMF
  have ⟨_, hCall⟩ := bind_require_ok hCall; have ⟨hMaxFrontLeB, hCall⟩ := bind_require_ok hCall
  have hMaxFrontLe : maxFrontBps.toNat ≤ BPS_DEN.toNat := by
    have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMaxFrontLeB); rwa [UInt16.toNat_toUInt64] at h1
  rcases do_if_then2_jp_ok hCall with ⟨sZ, hZ, hCall⟩
  have hsZ : sZ = sPre := by
    rcases (do_when_ok_iff ..).mp hZ with ⟨_, hZ⟩ | ⟨_, hZ⟩
    · exact ((require_ok_iff ..).mp (bind_require_ok hZ).2).2
    · exact hZ
  subst sZ
  have ⟨_, hCall⟩ := bind_require_ok (bind_require_ok (bind_require_ok (bind_require_ok hCall).2).2).2
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := bind_require_ok (bind_require_ok hCall).2
  rcases (bind_ok_iff ..).mp hCall with ⟨_, sC, hChkF, hCall⟩
  have ⟨hsC, _⟩ := kernel_checkFundingCfg_spec _ _ _ sPre sC hChkF; subst sC
  rcases (bind_ok_iff ..).mp hCall with ⟨initNot, sN, hMulN, hCall⟩
  have ⟨_, _, _, _, _, hStN, hAccN, _, _⟩ := mulDiv64Ceil_full_spec _ _ POS_SCALE initNot sPre sN (hSp0.mono (by omega)) hMulN
  have hCall := bind_loadU64_ok (bind_require_ok hCall).2
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, s1, hs1, hWriteM⟩; rw [storeU64_ok_iff] at hs1
  have hSp1 : StackRoom s1 48 := by have := hStN.room_after (need := 48) (hSp0.mono (by omega)); unfold StackRoom at this ⊢; rw [hs1]; exact this
  have hIxOffNW : ∀ (off : UInt64), UInt64.ofNat ix.size ≥ off + 32 → off.toNat + 32 < 2 ^ 64 →
      (afterAccsPtr ACC_MEM_LO specs + 8 + off).toNat + 32 ≤ 2 ^ 64 := fun off hGe hOffNW => by
    have hA : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) (txAccSpecs c metas signers).length :=
      hv.accPtr_toNat (Nat.le_refl (txAccSpecs c metas signers).length)
    have hOffLe := accOffsetNat_le_total (accs := txAccSpecs c metas signers) (Nat.le_refl (txAccSpecs c metas signers).length)
    have hNWv := hv.noWrap
    have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.2.2; omega)]
    have hGeN : off.toNat + 32 ≤ ix.size := by
      have h1 := UInt64.le_iff_toNat_le.mp hGe; rw [hIxSz, ptr_add 32 32 (by omega)] at h1; exact h1
    have hAdd1 := ptr_add (b := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)) 8 8 (by omega)
    have hAdd2 := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) (b := off) (by omega)
    change (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + off).toNat + 32 ≤ 2 ^ 64; omega
  rcases createMarket_writeMkt_spec (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 3)
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (afterAccsPtr ACC_MEM_LO specs + 8) (UInt64.ofNat ix.size)
      maxFrontBps _ _ _ _ _ _ _ _ _ _ _ fundingCfg s1 sPost hmV hSp1
      (by rw [keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)]; have := hI0.2.1; omega)
      (by rw [keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (by have := hI3.2.1; omega)]; have := hI3.2.1; omega)
      (fun hGe => hIxOffNW 81 hGe (by decide)) (fun hGe => hIxOffNW 123 hGe (by decide)) hWriteM with
    ⟨hWMOut, hMagM, hMaxFM, hOiL0, hOiS0, hRL0, hRS0, hAL1, hAS1, hFr0⟩
  have hdV2 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + DexOff.size.toNat < 2 ^ 64 := hdV.2
  have hD72 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.nextMarketId 72 (by have : DexOff.size.toNat = 128 := rfl; omega)
  have hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId) 8 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size.toNat x → sPost.mem x = sPre.mem x := fun x hx hND hNM => by
    have hNotSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); omega
    rw [hWMOut x (fun h => h.elim hNotSt hNM), hs1, mem_writeU64_outside_span _ _ x _ (by rw [hD72]; have : DexOff.size.toNat = 128 := rfl; omega) hND, hAccN x hNotSt]
  have hP0D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat + 88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hP1D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hOut1_of_0 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty k0).data.size x → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size.toNat x := fun x hx hin =>
    inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1 (slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; exact Nat.le_refl _) x hin) hx
  have hOut0_of_1 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty k1).data.size x → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId) 8 x := fun x hx hin =>
    inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin) hx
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
    have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) (k := i) (by rw [hdLive.2.1] at hi; have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega)
    exact hMemOut _ (by rw [hAi, hP0D]; have := hI0.1; omega) (by unfold inSpan; rw [hD72, hAi]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (hOut1_of_0 _ (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (Nat.le_refl _) _ ⟨by change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat ≤ _; rw [hAi]; omega, by change _ < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + _; rw [hAi, hOr0]; omega⟩))
  have hdPostLive : isLiveDexAcct df.percProgId dPost :=
    ⟨hdPOwn.trans hdLive.1, hdPSz.trans hdLive.2.1, by
      unfold acctMagic; rw [Spec.byteArrayReadU32_eq_of_bytes fun j hj => hdByteEq (0 + j) (by rw [hdLive.2.1]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by omega))]; exact hdLive.2.2⟩
  have hNotLiveM := not_live_of_magic0 df.percProgId hmMag
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    hMemOut x hx (fun hin => hNo 0 h0 hnd0 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin))
      (fun hin => hNo 1 h1 hnd1 (Or.inr rfl) (slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; exact Nat.le_refl _) x hin))
  have hMPostZero : acctMktOiLong mPost = 0 ∧ acctMktOiShort mPost = 0 ∧
      acctMktRawBasisLong mPost = 0 ∧ acctMktRawBasisShort mPost = 0 ∧
      acctMktAdlLong mPost = ADL_ONE ∧ acctMktAdlShort mPost = ADL_ONE ∧
      acctMktInsFronted mPost = 0 ∧ acctMktMaxFrontBps mPost = maxFrontBps :=
    ⟨by unfold acctMktOiLong; rw [hmPU64 MktOff.oiLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.oiLong.toNat = MktOff.oiLong from rfl, hOiL0],
     by unfold acctMktOiShort; rw [hmPU64 MktOff.oiShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.oiShort.toNat = MktOff.oiShort from rfl, hOiS0],
     by unfold acctMktRawBasisLong; rw [hmPU64 MktOff.rawBasisLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.rawBasisLong.toNat = MktOff.rawBasisLong from rfl, hRL0],
     by unfold acctMktRawBasisShort; rw [hmPU64 MktOff.rawBasisShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.rawBasisShort.toNat = MktOff.rawBasisShort from rfl, hRS0],
     by unfold acctMktAdlLong; rw [hmPU64 MktOff.adlLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.adlLong.toNat = MktOff.adlLong from rfl, hAL1],
     by unfold acctMktAdlShort; rw [hmPU64 MktOff.adlShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.adlShort.toNat = MktOff.adlShort from rfl, hAS1],
     by unfold acctMktInsFronted; rw [hmPU64 MktOff.insFronted.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.insFronted.toNat = MktOff.insFronted from rfl, hFr0],
     by unfold acctMktMaxFrontBps; rw [commitTx_slot_readU16 c metas signers sPost h1 rfl hnd1 hWrt1 hmPost MktOff.maxFrontBps.toNat (by rw [hmPSz, hmSz]; decide) (by rw [hmPSz, hmSz]; exact hmV.2)]; exact hMaxFM⟩
  have hNoMkt1 : ∀ k a1, DirtyKeys k → c.accts k = some a1 → ¬ isLiveMktAcct df.percProgId a1 := fun _ _ hd h1 => hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; exact isLiveDexAcct_not_mkt hdLive) (fun h => by rw [h, hmPre] at h1; cases h1; exact hNotLiveM.2.1)
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (dexConserved_of_dexCounter_and_fresh df c metas signers ix sPost hB hMem hdPre hdLive hdPost hdPostLive hmPre (by rw [hmSz]; decide) hNotLiveM.1 (fun i hi ho => hdByteEq i (by rw [hdLive.2.1]; exact hi) (ho.imp id (by omega))))
    (fun hd _ _ h1 h2 hL1 => hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2; exact ⟨hdPostLive, fun i hi => hdByteEq i (by unfold DexBirthFrozenOff at hi; rw [hdLive.2.1]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by unfold DexBirthFrozenOff at hi; omega))⟩) (fun h => by rw [h, hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.1))
    (fun _ _ _ hd h1 _ hL1 _ => absurd hL1 (hNoMkt1 _ _ hd h1))
    (fun _ _ hd h1 hC => hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; exact absurd hC (isLiveDexAcct_not_closed hdLive)) (fun h => by rw [h, hmPre] at h1; cases h1; exact absurd hC hNotLiveM.2.2.2))
    (fun _ _ hd h1 hL _ => hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; exact absurd hL (isLiveDexAcct_not_pfl hdLive)) (fun h => by rw [h, hmPre] at h1; cases h1; exact absurd hL hNotLiveM.2.2.1))
    (fun _ _ _ hd _ h2 _ hL2 => hd.elim (fun h => by rw [h, hdPost] at h2; cases h2; exact absurd hL2 (isLiveDexAcct_not_mkt hdPostLive)) (fun h => by rw [h, hmPost] at h2; cases h2; rw [hMPostZero.2.2.2.2.2.2.2, hMPostZero.2.2.2.2.2.2.1]; exact ⟨hMaxFrontLe, fun _ => rfl⟩))
    (fun _ _ _ hd h1 _ _ hL1 _ => absurd hL1 (hNoMkt1 _ _ hd h1)) (fun _ _ _ hd h1 _ hL1 _ _ _ => absurd hL1 (hNoMkt1 _ _ hd h1))
    (fun _ _ _ hd _ h2 _ _ hL2 => hd.elim (fun h => by rw [h, hdPost] at h2; cases h2; exact absurd hL2 (isLiveDexAcct_not_mkt hdPostLive)) (fun h => by rw [h, hmPost] at h2; cases h2; rw [hMPostZero.1, hMPostZero.2.1, hMPostZero.2.2.1, hMPostZero.2.2.2.1, hMPostZero.2.2.2.2.1, hMPostZero.2.2.2.2.2.1]; exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩))
    (fun _ _ _ hd _ h2 _ _ hL2 => hd.elim (fun h => by rw [h, hdPost] at h2; cases h2; exact absurd hL2 (isLiveDexAcct_not_mkt hdPostLive)) (fun h => by rw [h, hmPost] at h2; cases h2; rw [hMPostZero.1, hMPostZero.2.1, hMPostZero.2.2.1, hMPostZero.2.2.2.1, hMPostZero.2.2.2.2.1, hMPostZero.2.2.2.2.2.1]; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp, by simp, ⟨fun h0 => absurd h0 (by decide), fun h0 => absurd h0 (by decide)⟩⟩))
    (fun _ _ _ hd h1 _ hL1 _ _ _ _ _ => absurd hL1 (hNoMkt1 _ _ hd h1))
    (fun _ _ hd ⟨_, h1, hL1, _, _⟩ => hd.elim (fun h => by rw [h, hdPre] at h1; cases h1; exact absurd hL1 (isLiveDexAcct_not_pfl hdLive)) (fun h => by rw [h, hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.2.1))
    (fun _ _ hd h1 hL1 => absurd hL1 (hNoMkt1 _ _ hd h1)) (fun _ _ hd hNone _ => hd.elim (fun h => by rw [h, hdPre] at hNone; cases hNone) (fun h => by rw [h, hmPre] at hNone; cases hNone))

/-! #### 3.4 Op 0 (`InitDex`) — PDD Genesis & Compiled `ChainStepSummary` (via `SplTokenSpecs`) -/

/-- **PDD Genesis Theorem (`op0_initDex_vaultPda_derived_and_offCurve`)**:
    Any succeeding `Program.handleInitDex` under `AgaveTxBounds` and `defaultCpiHandler`
    (which satisfies `CpiPolicyAgave progId defaultCpiHandler`) provably enforces S4
    (`!(isSigner vaultPda)` ⇒ `vaultPdaKey ∉ signers`) AND certifies via `CPI.systemAllocateSigned`
    that `vaultPdaKey` is derived from `(TAG_DEX_VAULT, dexKey, vaultBump)` under `progId`,
    lies strictly OFF the Ed25519 curve (`ConcreteIsOffCurvePda vaultPdaKey`), and is recorded
    in the freshly initialized live `Dex` account at `dexKey`. -/
theorem op0_initDex_vaultPda_derived_and_offCurve
    (progId : Pubkey)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ (h0 : 0 < metas.length) (h3 : 3 < metas.length),
      let dexKey := (metas[0]'h0).key
      let vaultPdaKey := (metas[3]'h3).key
      let vaultBump := byteArrayRead ix 1
      vaultPdaKey ∉ signers ∧
      (serializeTx c metas signers ix progId).mem
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 + ABI.accIsSignerOffset) = 0 ∧
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey vaultBump) (pubkeyToBytes progId) =
        pubkeyToBytes vaultPdaKey ∧
      ConcreteIsOffCurvePda vaultPdaKey ∧
      (∃ dPost, (commitTx c metas signers sPost).accts dexKey = some dPost ∧
        isLiveDexAcct progId dPost ∧
        acctDexVaultPda dPost = vaultPdaKey ∧
        acctDexVaultBump dPost = vaultBump) := by
  let sPre := serializeTx c metas signers ix progId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId hB
  unfold Program.handleInitDex at hCall
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨_, _, _, _, _, _, _, _⟩, _, hP, hCall⟩
  rcases hv.parseStrict6_ok hP with ⟨rfl, hLen6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5⟩
  have hMLen : 6 ≤ metas.length := by rw [txAccSpecs_length] at hLen6; exact hLen6
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  let k0 := (metas[0]'h0).key; let k3 := (metas[3]'h3).key
  have ⟨hIxLenB, hCall⟩ := bind_require_ok hCall
  have hIx1 : 1 < ix.size := by
    have hGe : (12 : UInt64).toNat ≤ (UInt64.ofNat ix.size).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIxLenB)
    have hLt : ix.size < 2 ^ 64 := by have := hB.2.2; omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hGe; change 12 ≤ ix.size at hGe; omega
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (PureM.isSigner _) hCall with ⟨vSig, hvSig, hCall⟩
  have ⟨hvNotSigB, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hCall with ⟨_, hChkD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkTokenProg _) hCall with ⟨_, hChkTok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkSysProg _) hCall with ⟨_, hChkSys, hCall⟩
  have hTokKey : accKey sPre (accPtr ACC_MEM_LO specs 4) = splTokenProgId := ((prog_checkTokenProg_ok_iff ..).mp hChkTok).1
  have hSysKey : accKey sPre (accPtr ACC_MEM_LO specs 5) = systemProgId := ((prog_checkSysProg_ok_iff ..).mp hChkSys).1
  obtain ⟨hWrt0, dPre, hdPre, hdOwn, hdSz, _⟩ := slot_checked_fresh4 hB h0 hnd0 (by decide) hChkD
  have hCall := bind_loadU8_ok hCall; have hCall := bind_loadU8_ok hCall; have hCall := bind_loadU8_ok hCall; have hCall := bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (PureM.dataLen _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := bind_require_ok hCall; have hCall := bind_loadU8_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall; have hCall := bind_loadU8_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases do_if_jp_ok hCall with ⟨sFrz, hFrz, hCall⟩
  have hsFrz : sFrz = sPre := by rcases (do_when_ok_iff ..).mp hFrz with ⟨_, hF⟩ | ⟨_, hF⟩; exact ((require_ok_iff ..).mp hF).2; exact hF
  subst sFrz
  rcases bind_pureM_ok (PureM.lamports _) hCall with ⟨curLam, _, hCall⟩
  let p0 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0; let p1 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1
  let p2 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2; let p3 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3
  let p4 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4; let p5 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5
  have hI0 := serializeTx_slot_info c metas signers ix progId hB h0 hnd0; have hI1 := serializeTx_slot_info c metas signers ix progId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix progId hB h2 hnd2; have hI3 := serializeTx_slot_info c metas signers ix progId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix progId hB h4 hnd4; have hI5 := serializeTx_slot_info c metas signers ix progId hB h5 hnd5
  have hp0 : p0.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat := rfl; have hp1 : p1.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat := rfl
  have hp2 : p2.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat := rfl; have hp3 : p3.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat := rfl
  have hp4 : p4.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4).toNat := rfl; have hp5 : p5.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat := rfl
  have hvSig0 : sPre.mem (p3 + ABI.accIsSignerOffset) = 0 := by
    unfold AccountView.isSigner at hvSig
    simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff] at hvSig
    rcases hvSig with ⟨_, _, ⟨rfl, rfl⟩, rfl, _⟩
    simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at hvNotSigB; exact hvNotSigB
  have hVaultNotSig : k3 ∉ signers := fun hMem => (hI3.2.2.2.2.2.2.2.1.mpr hMem) hvSig0
  have hBumpEq : sPre.readU8 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = byteArrayRead ix 1 :=
    serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := 1) hIx1
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hdV : SpanValid (AccountView.dataPtr p0) DexOff.size := slot_nonDup_data_spanValid (progId := progId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hDisj13 := serializeTx_nonDup_disj_slots c metas signers ix progId hB h1 h3 (by omega) hnd1 hnd3
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave progId
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hCallerPre : sPre.callerProgramId = pubkeyToBytes progId := (serializeTx_resets_runtime c metas signers ix progId).2.2.2.2
  rcases do_if_jp_ok hCall with ⟨sT, hTr, hCall⟩
  have hStep1 : sT.cpiHandler = defaultCpiHandler ∧ sT.callerProgramId = pubkeyToBytes progId ∧
      (STACK_MEM_HI.toNat - 200 ≤ sT.stackSp.toNat ∧ sT.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (p1 + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (p3 + ABI.accLamportsOffset) 8 x → sT.mem x = sPre.mem x) := by
    rcases (do_when_ok_iff ..).mp hTr with ⟨_, hTr⟩ | ⟨_, rfl⟩
    · rcases cpi_systemTransfer_ok p5 p1 p3 _ sPre sT (by rw [hSpPre]; decide) (by rw [hSpPre]; exact Nat.le_refl _) rfl hSysKey
          ⟨hI5.1, by have := hI5.2.1; omega⟩ ⟨hI1.1, by have := hI1.2.1; omega⟩ ⟨hI3.1, by have := hI3.2.1; omega⟩
          (hDisj13.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hTr with ⟨hc1, hCal1, hSt, _, _, hFr1⟩
      exact ⟨hc1, hCal1.trans hCallerPre, ⟨by have := hSt.1; omega, by have := hSt.2; omega⟩, hFr1⟩
    · exact ⟨rfl, hCallerPre, ⟨by rw [hSpPre]; exact Nat.sub_le _ _, Nat.le_of_eq hSpPre⟩, fun _ _ _ _ => rfl⟩
  rcases hStep1 with ⟨hCpi1, hCaller1, ⟨hSt1Lo, hSt1Hi⟩, hFr1⟩
  have hNotLamOfNe : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 1 → j ≠ 3 → ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sT.mem x = sPre.mem x := fun {j} hj hnd hne1 hne3 x hx =>
    hFr1 x (by unfold inSlotFull inSpanNat at hx; have := (serializeTx_slot_info c metas signers ix progId hB hj hnd).1; omega)
      (fun h1l => inSlotFull_disjoint_of_ne c metas signers ix progId hB hj h1 hne1 hnd hnd1 (slot_lamports_in_full (progId := progId) hB h1 hnd1 x h1l) hx)
      (fun h3l => inSlotFull_disjoint_of_ne c metas signers ix progId hB hj h3 hne3 hnd hnd3 (slot_lamports_in_full (progId := progId) hB h3 hnd3 x h3l) hx)
  have hNot3OfNe : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 3 → ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      ¬ inSpan (p3 + ABI.accDataLenOffset) 8 x ∧ ¬ inSpanNat (AccountView.dataPtr p3) 165 x ∧ ¬ inSpanNat (AccountView.ownerPtr p3) 32 x := fun {j} hj hnd hne3 x hx =>
    ⟨fun h => inSlotFull_disjoint_of_ne c metas signers ix progId hB hj h3 hne3 hnd hnd3 (slot_dataLen_in_full (progId := progId) hB h3 hnd3 x (by unfold inSpan at h; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact h)) hx,
     fun h => inSlotFull_disjoint_of_ne c metas signers ix progId hB hj h3 hne3 hnd hnd3 (slot_realloc_data_in_full (progId := progId) hB h3 hnd3 165 (by decide) x h) hx,
     fun h => inSlotFull_disjoint_of_ne c metas signers ix progId hB hj h3 hne3 hnd hnd3 (slot_owner_in_full (progId := progId) hB h3 hnd3 x h) hx⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, sA, hAl, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, sAs, hAs, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, sTok, hInitTok, hCall⟩
  have hSys1 : accKey sT p5 = systemProgId := by
    unfold accKey; rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)]; have := hI5.2.1; omega)
      (fun x hx => hNotLamOfNe h5 hnd5 (by omega) (by omega) x (by change inSlotFull p5 _ x; unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega))]; exact hSysKey
  have hK0Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p0).toNat ∧ (AccountView.keyPtr p0).toNat + 32 < 2 ^ 64 := by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.1; have := hI0.2.1; omega
  have hK3Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p3).toNat ∧ (AccountView.keyPtr p3).toNat + 32 < 2 ^ 64 := by rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)]; have := hI3.1; have := hI3.2.1; omega
  have hK4Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p4).toNat ∧ (AccountView.keyPtr p4).toNat + 32 < 2 ^ 64 := by rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)]; have := hI4.1; have := hI4.2.1; omega
  have hSig0T : sT.mem (p3 + ABI.accIsSignerOffset) = 0 := by
    have h1P := ptr_add (b := p3) ABI.accIsSignerOffset 1 (by have := hI3.2.1; omega)
    rw [hFr1 (p3 + ABI.accIsSignerOffset) (by have := hI3.1; omega)
      (fun h1l => inSlotFull_disjoint_of_ne c metas signers ix progId hB h3 h1 (by omega) hnd3 hnd1
        (slot_lamports_in_full (progId := progId) hB h1 hnd1 _ h1l)
        (slot_hdr_in_full (progId := progId) hB h3 hnd3 (off := ABI.accIsSignerOffset) (n := 1) (by decide) (p3 + ABI.accIsSignerOffset) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩))
      (fun h3l => by unfold inSpan at h3l; rw [ptr_add (b := p3) ABI.accLamportsOffset 72 (by have := hI3.2.1; omega)] at h3l; have : (8 : UInt64).toNat = 8 := rfl; omega)]
    exact hvSig0
  have hPdaRaw := cpi_systemAllocateSigned_implies_pda_and_offCurve hPol hCpi1
    (by have : 401 ≤ STACK_MEM_HI.toNat := (by decide); omega) hSt1Hi
    hI5.1 (by have := hI5.2.1; omega) hSys1
    hI3.1 (by have := hI3.2.1; have : (165 : UInt64).toNat = 165 := rfl; omega)
    hK0Ok.1 hK0Ok.2 hSig0T hAl
  have hDexKeyT : readPubkey sT (AccountView.keyPtr p0) = k0 := by
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by omega)
      (fun x hx => hNotLamOfNe h0 hnd0 (by omega) (by omega) x (by change inSlotFull p0 _ x; unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega))]
    exact hI0.2.2.2.1
  have hVaultKeyMemT : ∀ x, inSpanNat (AccountView.keyPtr p3) 32 x → sT.mem x = sPre.mem x := fun x hx => by
    have hK3 := keyPtr_toNat_of_lt (a := p3) (by have := hI3.2.1; omega)
    exact hFr1 x (by unfold inSpanNat at hx; have := hI3.1; omega)
      (fun h1l => inSlotFull_disjoint_of_ne c metas signers ix progId hB h3 h1 (by omega) hnd3 hnd1
        (slot_lamports_in_full (progId := progId) hB h1 hnd1 x h1l)
        (by change inSlotFull p3 _ x; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega))
      (fun h3l => by unfold inSpanNat at hx; unfold inSpan at h3l; rw [ptr_add (b := p3) ABI.accLamportsOffset 72 (by have := hI3.2.1; omega)] at h3l; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hVaultKeyT : accKey sT p3 = k3 := by
    unfold accKey; rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by omega) hVaultKeyMemT]; exact hI3.2.2.2.1
  rw [hDexKeyT, hCaller1, hVaultKeyT, hBumpEq] at hPdaRaw
  rcases systemAllocateSigned_ok hPol hCpi1 (by have : 401 ≤ STACK_MEM_HI.toNat := (by decide); omega) hSt1Hi
      hI5.1 (by have := hI5.2.1; omega) hSys1 hI3.1 (by have := hI3.2.1; have : (165 : UInt64).toNat = 165 := rfl; omega) hK0Ok.1 hK0Ok.2 hAl with ⟨hSpA, hCpiA, _, _, _, _, _, _, _, hFr2⟩
  have hSpANat : sA.stackSp.toNat = sT.stackSp.toNat - 200 := by rw [hSpA, u64_sub_toNat_noWrap (by change 200 ≤ sT.stackSp.toNat; have : 400 ≤ STACK_MEM_HI.toNat := (by decide); omega)]; rfl
  have hSys2 : accKey sA p5 = systemProgId := by
    unfold accKey; rw [readPubkey_eq_of_mem_agree (s2 := sT) (by rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)]; have := hI5.2.1; omega) fun x hx => by
      have hIn5 : inSlotFull p5 (c.acctOrEmpty (metas[5]'h5).key).data.size x := by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, _⟩ := hNot3OfNe h5 hnd5 (by omega) x hIn5; exact hFr2 x (by unfold inSlotFull inSpanNat at hIn5; have := hI5.1; omega) hN1 hN2]; exact hSys1
  rcases systemAssignSigned_ok hPol (hCpiA.trans hCpi1) (by have : 625 ≤ STACK_MEM_HI.toNat := (by decide); omega) (by omega)
      hI5.1 (by have := hI5.2.1; omega) hSys2 hI3.1 (by have := hI3.2.1; omega) hK4Ok.1 hK4Ok.2 hK0Ok.1 hK0Ok.2 hAs with ⟨hSpAs, hCpiAs, _, _, _, hFr3⟩
  have hSpAsNat : sAs.stackSp.toNat = sA.stackSp.toNat - 224 := by rw [hSpAs, u64_sub_toNat_noWrap (by change 224 ≤ sA.stackSp.toNat; have : 624 ≤ STACK_MEM_HI.toNat := (by decide); omega)]; rfl
  have hTok3 : accKey sAs p4 = splTokenProgId := by
    unfold accKey; rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)]; have := hI4.2.1; omega) fun x hx => by
      have hIn4 : inSlotFull p4 (c.acctOrEmpty (metas[4]'h4).key).data.size x := by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, hN3⟩ := hNot3OfNe h4 hnd4 (by omega) x hIn4
      exact (hFr3 x (by unfold inSlotFull inSpanNat at hIn4; have := hI4.1; omega) hN3).trans ((hFr2 x (by unfold inSlotFull inSpanNat at hIn4; have := hI4.1; omega) hN1 hN2).trans (hNotLamOfNe h4 hnd4 (by omega) (by omega) x hIn4))]; exact hTokKey
  rcases tokenInitializeAccount3_ok hPol (hCpiAs.trans (hCpiA.trans hCpi1)) (by have : 848 ≤ STACK_MEM_HI.toNat := (by decide); omega) (by omega)
      hI4.1 (by have := hI4.2.1; omega) hTok3 hI3.1 (by have := hI3.2.1; omega) hI2.1 (by have := hI2.2.1; omega) hK3Ok.1 hK3Ok.2 hInitTok with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFr4⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, z0, hz0, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u1, hu1, hCall⟩; rw [storeU32_ok_iff] at hu1
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u2, hu2, hCall⟩; rw [storeU8_ok_iff] at hu2
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u3, hu3, hCall⟩; rw [storeU8_ok_iff] at hu3
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u4, hu4, hCall⟩; rw [storeU8_ok_iff] at hu4
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u5, hu5, hCall⟩; rw [storeU8_ok_iff] at hu5
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u6, hu6, hCall⟩; rcases (bind_ok_iff ..).mp hCall with ⟨_, u7, hu7, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u8, hu8, hu9⟩; rw [storeU64_ok_iff] at hu8 hu9
  let dData := AccountView.dataPtr p0
  have hDD : dData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by have := hI0.2.1; omega)
  have hDNW : dData.toNat + 128 ≤ 2 ^ 64 := by have : DexOff.size.toNat = 128 := rfl; have h2 := hdV.2; change dData.toNat + DexOff.size.toNat < 2 ^ 64 at h2; omega
  have hZW := zeroWordsLoop_writesWithin dData 0 (DexOff.size >>> 3) (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 128 := (by decide); omega) (by decide) sTok () z0 hz0
  have hPC6 := pubkeyCopy_ok_spec _ _ u5 u6 (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (a := p2) (by have := hI2.2.1; omega)]; have := hI2.2.1; omega) hu6
  have hPC7 := pubkeyCopy_ok_spec _ _ u6 u7 (by rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)]; omega) (by change (AccountView.keyPtr p3).toNat + 32 ≤ 2 ^ 64; omega) hu7
  have hDexWriteOut : ∀ x : UInt64, ¬ inSpanNat dData 128 x → sPost.mem x = sTok.mem x := fun x hx => by
    have hxO : x.toNat < dData.toNat ∨ dData.toNat + 128 ≤ x.toNat := by unfold inSpanNat at hx; omega
    rw [w64_mem_out_off x hu9 hDNW (by decide) hxO, w64_mem_out_off x hu8 hDNW (by decide) hxO,
        hPC7.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)]; omega) (by rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)]; omega) hxO),
        hPC6.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) hxO),
        w8_mem_out_off x hu5 hDNW (by decide) hxO, w8_mem_out_off x hu4 hDNW (by decide) hxO,
        w8_mem_out_off x hu3 hDNW (by decide) hxO, w8_mem_out_off x hu2 hDNW (by decide) hxO,
        w32_mem_out_off x hu1 hDNW (by decide) hxO, hZW x (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 128 := (by decide); rw [this]; exact hx)]
  have hHdr0 : ∀ x, inSpanNat (p0 + 40) 48 x → sPost.mem x = sPre.mem x := fun x hx => by
    have h40 := ptr_add (b := p0) 40 40 (by have := hI0.2.1; omega)
    have hIn0 : inSlotFull p0 (c.acctOrEmpty (metas[0]'h0).key).data.size x :=
      slot_hdr_in_full (progId := progId) hB h0 hnd0 (off := 40) (n := 48) (by decide) x hx
    have ⟨hN3L, hN3D, hN3O⟩ := hNot3OfNe h0 hnd0 (by omega) x hIn0
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; have := hI0.1; omega
    rw [hDexWriteOut x (by unfold inSpanNat at hx ⊢; omega), hFr4 x hLo hN3D, hFr3 x hLo hN3O, hFr2 x hLo hN3L hN3D, hNotLamOfNe h0 hnd0 (by omega) (by omega) x hIn0]
  have hHdr0' := slot_hdr_agree_of_memOut hB h0 hnd0 hHdr0
  obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, hdPByte, _, hdPU32, _, hdPPub⟩ :=
    commitTx_writable_slot_read c metas signers ix progId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hWrt0 hHdr0'.1 hHdr0'.2
  have hMagicPost : acctMagic dPost = MAGIC_DEX := by
    unfold acctMagic; rw [hdPU32 0 (by rw [hdSz]; decide), show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
    change sPost.readU32 dData = MAGIC_DEX
    have h40 := ptr_add (b := dData) DexOff.vaultPda 40 (by omega)
    have h8 := ptr_add (b := dData) DexOff.quoteMint 8 (by omega)
    have h72 := ptr_add (b := dData) DexOff.nextMarketId 72 (by omega)
    have h80 := ptr_add (b := dData) DexOff.nextPortfolioId 80 (by omega)
    have h4 := ptr_add (b := dData) DexOff.version 4 (by omega)
    have h5 := ptr_add (b := dData) DexOff.vaultBump 5 (by omega)
    have h6 := ptr_add (b := dData) DexOff.decimals 6 (by omega)
    have h7 := ptr_add (b := dData) DexOff.allowFreeze 7 (by omega)
    change u1 = z0.writeU32 (dData + 0) MAGIC_DEX at hu1
    change u2 = u1.writeU8 (dData + DexOff.version) 2 at hu2
    change u3 = u2.writeU8 (dData + DexOff.vaultBump) _ at hu3
    change u4 = u3.writeU8 (dData + DexOff.decimals) _ at hu4
    change u5 = u4.writeU8 (dData + DexOff.allowFreeze) _ at hu5
    change u8 = u7.writeU64 (dData + DexOff.nextMarketId) 1 at hu8
    change sPost = u8.writeU64 (dData + DexOff.nextPortfolioId) 1 at hu9
    rw [readU32_eq_of_mem_agree (s2 := u1) (by omega) fun x hx => by
      unfold inSpanNat at hx
      rw [w64_mem_out x hu9 (by omega) (Or.inl (by omega)), w64_mem_out x hu8 (by omega) (Or.inl (by omega)),
          hPC7.2.2.2.2 x (by change ¬ inSpanNat (dData + DexOff.vaultPda) 32 x; unfold inSpanNat; omega),
          hPC6.2.2.2.2 x (by change ¬ inSpanNat (dData + DexOff.quoteMint) 32 x; unfold inSpanNat; omega),
          w8_mem_out x hu5 (by omega), w8_mem_out x hu4 (by omega), w8_mem_out x hu3 (by omega), w8_mem_out x hu2 (by omega)],
      hu1, u64_add_0, readU32_writeU32_same]
  have hBumpPost : acctDexVaultBump dPost = byteArrayRead ix 1 := by
    unfold acctDexVaultBump; rw [hdPByte DexOff.vaultBump.toNat (by rw [hdSz]; decide), UInt64.ofNat_toNat]
    change sPost.mem (dData + DexOff.vaultBump) = byteArrayRead ix 1
    have h40 := ptr_add (b := dData) DexOff.vaultPda 40 (by omega)
    have h8 := ptr_add (b := dData) DexOff.quoteMint 8 (by omega)
    have h72 := ptr_add (b := dData) DexOff.nextMarketId 72 (by omega)
    have h80 := ptr_add (b := dData) DexOff.nextPortfolioId 80 (by omega)
    have h5 := ptr_add (b := dData) DexOff.vaultBump 5 (by omega)
    have h6 := ptr_add (b := dData) DexOff.decimals 6 (by omega)
    have h7 := ptr_add (b := dData) DexOff.allowFreeze 7 (by omega)
    change u3 = u2.writeU8 (dData + DexOff.vaultBump) _ at hu3
    change u4 = u3.writeU8 (dData + DexOff.decimals) _ at hu4
    change u5 = u4.writeU8 (dData + DexOff.allowFreeze) _ at hu5
    change u8 = u7.writeU64 (dData + DexOff.nextMarketId) 1 at hu8
    change sPost = u8.writeU64 (dData + DexOff.nextPortfolioId) 1 at hu9
    rw [w64_mem_out _ hu9 (by omega) (Or.inl (by omega)), w64_mem_out _ hu8 (by omega) (Or.inl (by omega)),
        hPC7.2.2.2.2 _ (by change ¬ inSpanNat (dData + DexOff.vaultPda) 32 _; unfold inSpanNat; omega),
        hPC6.2.2.2.2 _ (by change ¬ inSpanNat (dData + DexOff.quoteMint) 32 _; unfold inSpanNat; omega),
        w8_mem_out _ hu5 (by omega), w8_mem_out _ hu4 (by omega), hu3, mem_writeU8_same, hBumpEq]
  have hVaultPost : acctDexVaultPda dPost = k3 := by
    unfold acctDexVaultPda; rw [hdPPub DexOff.vaultPda.toNat (by rw [hdSz]; decide), UInt64.ofNat_toNat]
    change readPubkey sPost (dData + DexOff.vaultPda) = k3
    have h40 := ptr_add (b := dData) DexOff.vaultPda 40 (by omega)
    have h72 := ptr_add (b := dData) DexOff.nextMarketId 72 (by omega)
    have h80 := ptr_add (b := dData) DexOff.nextPortfolioId 80 (by omega)
    change u8 = u7.writeU64 (dData + DexOff.nextMarketId) 1 at hu8
    change sPost = u8.writeU64 (dData + DexOff.nextPortfolioId) 1 at hu9
    rw [readPubkey_eq_of_mem_agree (s2 := u7) (by omega) fun x hx => by
      unfold inSpanNat at hx
      rw [w64_mem_out x hu9 (by omega) (Or.inl (by omega)), w64_mem_out x hu8 (by omega) (Or.inl (by omega))]]
    have hDisj40K3 : spansDisjoint (dData + DexOff.vaultPda) 32 (AccountView.keyPtr p3) 32 := by
      have hDisj03 := serializeTx_nonDup_disj_slots c metas signers ix progId hB h0 h3 (by omega) hnd0 hnd3
      have hK3 := keyPtr_toNat_of_lt (a := p3) (by have := hI3.2.1; omega)
      unfold spansDisjoint; have : (32 : UInt64).toNat = 32 := rfl
      rcases hDisj03 with hLt | hGt
      · left; have : (c.acctOrEmpty k0).data.size = 128 := by rw [hOr0, hdSz]; rfl
        have : p0.toNat + 88 + (c.acctOrEmpty (metas[0]'h0).key).data.size ≤ p3.toNat := by omega
        omega
      · right; omega
    have hu7Eq := (pubkeyCopy_ok_iff (dData + DexOff.vaultPda) (AccountView.keyPtr p3) u6 u7 hDisj40K3 (by omega) (by omega)).mp hu7
    rw [hu7Eq, readPubkey_writePubkey_same u6 (dData + DexOff.vaultPda) _ (by omega)]
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by omega) fun x hx => by
      have hK3 := keyPtr_toNat_of_lt (a := p3) (by have := hI3.2.1; omega)
      have hIn3 : inSlotFull p3 (c.acctOrEmpty (metas[3]'h3).key).data.size x :=
        slot_hdr_in_full (progId := progId) hB h3 hnd3 (off := 8) (n := 32) (by decide) x (by unfold inSpanNat at hx ⊢; rw [ptr_add (b := p3) 8 8 (by have := hI3.2.1; omega)]; omega)
      have hNotIn0 : ¬ inSpanNat dData 128 x := fun h =>
        inSlotFull_disjoint_of_ne c metas signers ix progId hB h0 h3 (by omega) hnd0 hnd3 hIn3
          (slot_data_in_full (progId := progId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x h)
      have hxO : x.toNat < dData.toNat ∨ dData.toNat + 128 ≤ x.toNat := by unfold inSpanNat at hNotIn0; omega
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; have := hI3.1; omega
      have hD3 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)).toNat = p3.toNat + 88 :=
        dataPtr_toNat_of_lt (a := p3) (by have := hI3.2.1; omega)
      rw [hPC6.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) hxO),
          w8_mem_out_off x hu5 hDNW (by decide) hxO, w8_mem_out_off x hu4 hDNW (by decide) hxO,
          w8_mem_out_off x hu3 hDNW (by decide) hxO, w8_mem_out_off x hu2 hDNW (by decide) hxO,
          w32_mem_out_off x hu1 hDNW (by decide) hxO, hZW x (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 128 := (by decide); rw [this]; exact hNotIn0),
          hFr4 x hLo (by unfold inSpanNat at hx ⊢; omega),
          hFr3 x hLo (by unfold inSpanNat at hx ⊢; rw [show (AccountView.ownerPtr p3).toNat = p3.toNat + 40 from ptr_add 40 40 (by have := hI3.2.1; omega)]; omega),
          hFr2 x hLo (by unfold inSpanNat at hx; unfold inSpan; rw [ptr_add (b := p3) ABI.accDataLenOffset 80 (by have := hI3.2.1; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega)
                     (by unfold inSpanNat at hx ⊢; have : (165 : UInt64).toNat = 165 := rfl; omega),
          hVaultKeyMemT x hx]]
    exact hI3.2.2.2.1
  exact ⟨h0, h3, hVaultNotSig, hvSig0, hPdaRaw.1, hPdaRaw.2,
    ⟨dPost, hdPost, ⟨hdPOwn.trans hdOwn, hdPSz.trans hdSz, hMagicPost⟩, hVaultPost, hBumpPost⟩⟩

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
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨_, _, _, _, _, _, _, _⟩, _, hP, hCall⟩
  rcases hv.parseStrict6_ok hP with ⟨rfl, hLen6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5⟩
  have hMLen : 6 ≤ metas.length := by rw [txAccSpecs_length] at hLen6; exact hLen6
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 4 < metas.length ∧ 5 < metas.length := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k3 := (metas[3]'h3).key
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtV, hCall⟩
  rcases bind_pureM_ok (PureM.isSigner _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hCall with ⟨_, hChkD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkTokenProg _) hCall with ⟨_, hChkTok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkSysProg _) hCall with ⟨_, hChkSys, hCall⟩
  have hTokKey : accKey sPre (accPtr ACC_MEM_LO specs 4) = splTokenProgId := ((prog_checkTokenProg_ok_iff ..).mp hChkTok).1
  have hSysKey : accKey sPre (accPtr ACC_MEM_LO specs 5) = systemProgId := ((prog_checkSysProg_ok_iff ..).mp hChkSys).1
  obtain ⟨hWrt0, dPre, hdPre, _, hdSz, hdMag⟩ := slot_checked_fresh4 hB h0 hnd0 (by decide) hChkD
  have hWrt3 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h3 hnd3 ((prog_requireWritable_ok_iff ..).mp hWrtV).1
  have hCall := bind_loadU8_ok hCall; have hCall := bind_loadU8_ok hCall; have hCall := bind_loadU8_ok hCall; have hCall := bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (PureM.dataLen _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := bind_require_ok hCall; have hCall := bind_loadU8_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall; have hCall := bind_loadU8_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases do_if_jp_ok hCall with ⟨sFrz, hFrz, hCall⟩
  have hsFrz : sFrz = sPre := by rcases (do_when_ok_iff ..).mp hFrz with ⟨_, hF⟩ | ⟨_, hF⟩; exact ((require_ok_iff ..).mp hF).2; exact hF
  subst sFrz
  rcases bind_pureM_ok (PureM.lamports _) hCall with ⟨curLam, _, hCall⟩
  let rentLamports := sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 4)
  let p0 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0; let p1 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1
  let p2 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2; let p3 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3
  let p4 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4; let p5 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0; have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2; have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4; have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hp0 : p0.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0).toNat := rfl; have hp1 : p1.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat := rfl
  have hp2 : p2.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2).toNat := rfl; have hp3 : p3.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3).toNat := rfl
  have hp4 : p4.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4).toNat := rfl; have hp5 : p5.toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat := rfl
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hdV : SpanValid (AccountView.dataPtr p0) DexOff.size := slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hDisj13 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave df.percProgId
  have hMaxP : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases do_if_jp_ok hCall with ⟨sT, hTr, hCall⟩
  have hStep1 : sT.cpiHandler = defaultCpiHandler ∧ (STACK_MEM_HI.toNat - 200 ≤ sT.stackSp.toNat ∧ sT.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
      (curLam < rentLamports → (c.acctOrEmpty k1).data.size = 0) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (curLam < rentLamports ∧ inSpan (p1 + ABI.accLamportsOffset) 8 x) →
        ¬ inSpan (p3 + ABI.accLamportsOffset) 8 x → sT.mem x = sPre.mem x) := by
    rcases (do_when_ok_iff ..).mp hTr with ⟨hLt, hTr⟩ | ⟨hGe, rfl⟩
    · rcases cpi_systemTransfer_ok p5 p1 p3 _ sPre sT (by rw [hSpPre]; decide) (by rw [hSpPre]; exact Nat.le_refl _) rfl hSysKey
          ⟨hI5.1, by have := hI5.2.1; omega⟩ ⟨hI1.1, by have := hI1.2.1; omega⟩ ⟨hI3.1, by have := hI3.2.1; omega⟩
          (hDisj13.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hTr with ⟨hc1, _, hSt, hDL1, _, hFr1⟩
      have hSz1 : (c.acctOrEmpty k1).data.size = 0 := by
        have h1' := congrArg UInt64.toNat (hI1.2.2.2.2.2.2.1.symm.trans hDL1)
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
      ¬ inSpan (p3 + ABI.accDataLenOffset) 8 x ∧ ¬ inSpanNat (AccountView.dataPtr p3) 165 x ∧ ¬ inSpanNat (AccountView.ownerPtr p3) 32 x := fun {j} hj hnd hne3 x hx =>
    ⟨fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x (by unfold inSpan at h; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact h)) hx,
     fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_realloc_data_in_full (progId := df.percProgId) hB h3 hnd3 165 (by decide) x h) hx,
     fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_owner_in_full (progId := df.percProgId) hB h3 hnd3 x h) hx⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, sA, hAl, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, sAs, hAs, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, sTok, hInitTok, hCall⟩
  have hSys1 : accKey sT p5 = systemProgId := by
    unfold accKey; rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)]; have := hI5.2.1; omega)
      (fun x hx => hNotLamOfNe h5 hnd5 (by omega) (by omega) x (by change inSlotFull p5 _ x; unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega))]; exact hSysKey
  have hK0Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p0).toNat ∧ (AccountView.keyPtr p0).toNat + 32 < 2 ^ 64 := by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.1; have := hI0.2.1; omega
  have hK3Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p3).toNat ∧ (AccountView.keyPtr p3).toNat + 32 < 2 ^ 64 := by rw [keyPtr_toNat_of_lt (by have := hI3.2.1; omega)]; have := hI3.1; have := hI3.2.1; omega
  have hK4Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr p4).toNat ∧ (AccountView.keyPtr p4).toNat + 32 < 2 ^ 64 := by rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)]; have := hI4.1; have := hI4.2.1; omega
  rcases systemAllocateSigned_ok hPol hCpi1 (by have : 401 ≤ STACK_MEM_HI.toNat := (by decide); omega) hSt1Hi
      hI5.1 (by have := hI5.2.1; omega) hSys1 hI3.1 (by have := hI3.2.1; have : (165 : UInt64).toNat = 165 := rfl; omega) hK0Ok.1 hK0Ok.2 hAl with ⟨hSpA, hCpiA, _, hVaultDL0, _, _, _, _, _, hFr2⟩
  have hSpANat : sA.stackSp.toNat = sT.stackSp.toNat - 200 := by rw [hSpA, u64_sub_toNat_noWrap (by change 200 ≤ sT.stackSp.toNat; have : 400 ≤ STACK_MEM_HI.toNat := (by decide); omega)]; rfl
  have hSys2 : accKey sA p5 = systemProgId := by
    unfold accKey; rw [readPubkey_eq_of_mem_agree (s2 := sT) (by rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)]; have := hI5.2.1; omega) fun x hx => by
      have hIn5 : inSlotFull p5 (c.acctOrEmpty (metas[5]'h5).key).data.size x := by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI5.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, _⟩ := hNot3OfNe h5 hnd5 (by omega) x hIn5; exact hFr2 x (by unfold inSlotFull inSpanNat at hIn5; have := hI5.1; omega) hN1 hN2]; exact hSys1
  rcases systemAssignSigned_ok hPol (hCpiA.trans hCpi1) (by have : 625 ≤ STACK_MEM_HI.toNat := (by decide); omega) (by omega)
      hI5.1 (by have := hI5.2.1; omega) hSys2 hI3.1 (by have := hI3.2.1; omega) hK4Ok.1 hK4Ok.2 hK0Ok.1 hK0Ok.2 hAs with ⟨hSpAs, hCpiAs, _, _, _, hFr3⟩
  have hSpAsNat : sAs.stackSp.toNat = sA.stackSp.toNat - 224 := by rw [hSpAs, u64_sub_toNat_noWrap (by change 224 ≤ sA.stackSp.toNat; have : 624 ≤ STACK_MEM_HI.toNat := (by decide); omega)]; rfl
  have hTok3 : accKey sAs p4 = splTokenProgId := by
    unfold accKey; rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)]; have := hI4.2.1; omega) fun x hx => by
      have hIn4 : inSlotFull p4 (c.acctOrEmpty (metas[4]'h4).key).data.size x := by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI4.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, hN3⟩ := hNot3OfNe h4 hnd4 (by omega) x hIn4
      exact (hFr3 x (by unfold inSlotFull inSpanNat at hIn4; have := hI4.1; omega) hN3).trans ((hFr2 x (by unfold inSlotFull inSpanNat at hIn4; have := hI4.1; omega) hN1 hN2).trans (hNotLamOfNe h4 hnd4 (by omega) (by omega) x hIn4))]; exact hTokKey
  rcases tokenInitializeAccount3_ok hPol (hCpiAs.trans (hCpiA.trans hCpi1)) (by have : 848 ≤ STACK_MEM_HI.toNat := (by decide); omega) (by omega)
      hI4.1 (by have := hI4.2.1; omega) hTok3 hI3.1 (by have := hI3.2.1; omega) hI2.1 (by have := hI2.2.1; omega) hK3Ok.1 hK3Ok.2 hInitTok with ⟨_, _, _, _, hVPostDL, _, _, _, _, _, _, _, hFr4⟩
  have hVaultSz0 : (c.acctOrEmpty k3).data.size = 0 := by
    have h80 := ptr_add (b := p3) ABI.accDataLenOffset 80 (by have := hI3.2.1; omega)
    have hDL3Eq : sT.readU64 (p3 + ABI.accDataLenOffset) = sPre.readU64 (p3 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by have := hI3.2.1; omega) fun x hx =>
        hFr1 x (by unfold inSpanNat at hx; have := hI3.1; omega)
          (fun ⟨_, h1l⟩ => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 h1 (by omega) hnd3 hnd1 (slot_lamports_in_full (progId := df.percProgId) hB h1 hnd1 x h1l) (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x hx))
          (fun h3l => by unfold inSpanNat at hx; unfold inSpan at h3l; rw [ptr_add (b := p3) ABI.accLamportsOffset 72 (by have := hI3.2.1; omega)] at h3l; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have h1' := congrArg UInt64.toNat (hI3.2.2.2.2.2.2.1.symm.trans (hDL3Eq.symm.trans hVaultDL0))
    have hLt3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3); have : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1'; exact h1'
  rcases (bind_ok_iff ..).mp hCall with ⟨_, z0, hz0, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u1, hu1, hCall⟩; rw [storeU32_ok_iff] at hu1
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u2, hu2, hCall⟩; rw [storeU8_ok_iff] at hu2
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u3, hu3, hCall⟩; rw [storeU8_ok_iff] at hu3
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u4, hu4, hCall⟩; rw [storeU8_ok_iff] at hu4
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u5, hu5, hCall⟩; rw [storeU8_ok_iff] at hu5
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u6, hu6, hCall⟩; rcases (bind_ok_iff ..).mp hCall with ⟨_, u7, hu7, hCall⟩
  rcases (bind_ok_iff ..).mp hCall with ⟨_, u8, hu8, hu9⟩; rw [storeU64_ok_iff] at hu8 hu9
  let dData := AccountView.dataPtr p0
  have hDD : dData.toNat = p0.toNat + 88 := dataPtr_toNat_of_lt (a := p0) (by have := hI0.2.1; omega)
  have hDNW : dData.toNat + 128 ≤ 2 ^ 64 := by have : DexOff.size.toNat = 128 := rfl; have h2 := hdV.2; change dData.toNat + DexOff.size.toNat < 2 ^ 64 at h2; omega
  have hZW := zeroWordsLoop_writesWithin dData 0 (DexOff.size >>> 3) (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 128 := (by decide); omega) (by decide) sTok () z0 hz0
  have hPC6 := pubkeyCopy_ok_spec _ _ u5 u6 (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (a := p2) (by have := hI2.2.1; omega)]; have := hI2.2.1; omega) hu6
  have hPC7 := pubkeyCopy_ok_spec _ _ u6 u7 (by rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)]; omega) (by change (AccountView.keyPtr p3).toNat + 32 ≤ 2 ^ 64; omega) hu7
  have hDexWriteOut : ∀ x : UInt64, ¬ inSpanNat dData 128 x → sPost.mem x = sTok.mem x := fun x hx => by
    have hxO : x.toNat < dData.toNat ∨ dData.toNat + 128 ≤ x.toNat := by unfold inSpanNat at hx; omega
    rw [w64_mem_out_off x hu9 hDNW (by decide) hxO, w64_mem_out_off x hu8 hDNW (by decide) hxO,
        hPC7.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)]; omega) (by rw [ptr_add (b := dData) DexOff.vaultPda 40 (by omega)]; omega) hxO),
        hPC6.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) (by rw [ptr_add (b := dData) DexOff.quoteMint 8 (by omega)]; omega) hxO),
        w8_mem_out_off x hu5 hDNW (by decide) hxO, w8_mem_out_off x hu4 hDNW (by decide) hxO,
        w8_mem_out_off x hu3 hDNW (by decide) hxO, w8_mem_out_off x hu2 hDNW (by decide) hxO,
        w32_mem_out_off x hu1 hDNW (by decide) hxO, hZW x (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 128 := (by decide); rw [this]; exact hx)]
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
            rw [hDexWriteOut x (by unfold inSpanNat at hx ⊢; omega), hFr4 x hLo hN3D, hFr3 x hLo hN3O, hFr2 x hLo hN3L hN3D, hNotLamOfNe h0 hnd0 (by omega) (by omega) x hIn0],
          hI0.2.2.2.2.2.2.1, hOr0, hdSz]; rfl
    rw [readChainAcctFromSlot_size, hLen0]; rfl
  have hPostSz3 : ∀ a2, (commitTx c metas signers sPost).accts k3 = some a2 → a2.data.size = 165 := fun a2 ha2 => by
    rw [commitTx_writable_at_slot c metas signers sPost hWrt3 h3 rfl hnd3] at ha2; cases ha2
    have h80 := ptr_add (b := p3) ABI.accDataLenOffset 80 (by have := hI3.2.1; omega)
    have hLen3 : sPost.readU64 (p3 + ABI.accDataLenOffset) = 165 := by
      rw [readU64_eq_of_mem_agree (p := p3 + ABI.accDataLenOffset) (s2 := sTok) (by have := hI3.2.1; omega) fun x hx =>
            hDexWriteOut x (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3 (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x hx) (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)), hVPostDL]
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
            hI1.2.2.2.2.2.2.1, hAdminSz0 hLt]; rfl
      rw [readChainAcctFromSlot_size, hLen1]; rfl
    · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hW1)] at ha2
      have hOr1 : c.acctOrEmpty k1 = a2 := by unfold Chain.acctOrEmpty; rw [ha2]
      rw [← hOr1]; exact hAdminSz0 hLt
  have hDirtyPreNone : ∀ k a1, DirtyKeys k → c.accts k = some a1 →
      ¬ isLiveDexAcct df.percProgId a1 ∧ ¬ isLiveMktAcct df.percProgId a1 ∧
      ¬ isLivePflAcct df.percProgId a1 ∧ ¬ isClosedAcct df.percProgId a1 ∧ ¬ a1.isInitSplTokenV1 := fun k a1 hd h1' => by
    rcases hd with h | h | ⟨hLt, h⟩
    · rw [h, hdPre] at h1'; cases h1'; have hNL := not_live_of_magic0 df.percProgId hdMag
      exact ⟨hNL.1, hNL.2.1, hNL.2.2.1, hNL.2.2.2, fun hS => by have := hS.2.1; rw [hdSz] at this; exact absurd this (by decide)⟩
    · exact not_live_of_size0 df.percProgId (by have : c.acctOrEmpty k3 = a1 := by unfold Chain.acctOrEmpty; rw [← h, h1']
                                                rw [← this]; exact hVaultSz0)
    · exact not_live_of_size0 df.percProgId (by have : c.acctOrEmpty k1 = a1 := by unfold Chain.acctOrEmpty; rw [← h, h1']
                                                rw [← this]; exact hAdminSz0 hLt)
  have hDirtyPostNoMkt : ∀ k a2, DirtyKeys k → (commitTx c metas signers sPost).accts k = some a2 → ¬ isLiveMktAcct df.percProgId a2 := fun k a2 hd h2' hL => by
    rcases hd with h | h | ⟨hLt, h⟩
    · have := hL.2.1; rw [hPostSz0 a2 (h ▸ h2')] at this; exact absurd this (by decide)
    · have := hL.2.1; rw [hPostSz3 a2 (h ▸ h2')] at this; exact absurd this (by decide)
    · have := hL.2.1; rw [hPostSz1 hLt a2 (h ▸ h2')] at this; exact absurd this (by decide)
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    (fun hCons => by rcases hCons with ⟨hVT, dA, vA, hdA, hdL, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩; exact ⟨hVT, dA, vA,
      commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem (fun hd => (hDirtyPreNone _ _ hd hdA).1 hdL) hdA, hdL, hQM, hVP, h4B,
      commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem (fun hd => (hDirtyPreNone _ _ hd hvA).2.2.2.2 hvSpl) hvA, hvSpl, hvM, hvO, hvD, hLe⟩)
    (fun hd _ _ h1 _ hL => absurd hL (hDirtyPreNone _ _ hd h1).1) (fun _ _ _ hd h1 _ hL _ => absurd hL (hDirtyPreNone _ _ hd h1).2.1)
    (fun _ _ hd h1 hC => absurd hC (hDirtyPreNone _ _ hd h1).2.2.2.1) (fun _ _ hd h1 hL _ => absurd hL (hDirtyPreNone _ _ hd h1).2.2.1)
    (fun _ _ _ hd _ h2 _ hL2 => absurd hL2 (hDirtyPostNoMkt _ _ hd h2)) (fun _ _ _ hd h1 _ _ hL1 _ => absurd hL1 (hDirtyPreNone _ _ hd h1).2.1)
    (fun _ _ _ hd h1 _ hL _ _ _ => absurd hL (hDirtyPreNone _ _ hd h1).2.1) (fun _ _ _ hd _ h2 _ _ hL2 => absurd hL2 (hDirtyPostNoMkt _ _ hd h2))
    (fun _ _ _ hd _ h2 _ _ hL2 => absurd hL2 (hDirtyPostNoMkt _ _ hd h2)) (fun _ _ _ hd h1 _ hL _ _ _ _ _ => absurd hL (hDirtyPreNone _ _ hd h1).2.1)
    (fun _ _ hd ⟨_, h1, hL1, _, _⟩ => absurd hL1 (hDirtyPreNone _ _ hd h1).2.2.1) (fun _ _ hd h1 hL1 => absurd hL1 (hDirtyPreNone _ _ hd h1).2.1)
    (fun _ _ hd _ h2 => hDirtyPostNoMkt _ _ hd h2)

/-! ===========================================================================
    SECTION 4: SPL-TRANSFER HANDLERS (Ops `6, 7, 8, 9`)
    =========================================================================== -/

/-! #### 4.0 Shared SPL-Op Post-State, Conservation & Freshness Helpers -/

private theorem not_perc_of_splOwner (df : DeploymentFacts) {a : ChainAcct} (hOwn : a.owner = splTokenProgId) :
    ¬ isLiveDexAcct df.percProgId a ∧ ¬ isLiveMktAcct df.percProgId a ∧
    ¬ isLivePflAcct df.percProgId a ∧ ¬ isClosedAcct df.percProgId a :=
  ⟨not_pred_of_splOwner df.percProgNeSpl hOwn (fun _ h => h.1),
   not_pred_of_splOwner df.percProgNeSpl hOwn (fun _ h => h.1),
   not_pred_of_splOwner df.percProgNeSpl hOwn (fun _ h => h.1),
   not_pred_of_splOwner df.percProgNeSpl hOwn (fun _ h => h.1)⟩

private theorem getClockSlot_meta {v : UInt64} {s s' : SvmState} (h : Program.getClockSlot s = .ok v s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  unfold Program.getClockSlot at h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩; rw [stackAlloc_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h2, h⟩; unfold sysGetClock at h2
  split at h2
  · cases h2; exact absurd (bind_require_ok h).1 (by decide)
  · cases h2; rcases (bind_ok_iff ..).mp h with ⟨_, _, h3, h⟩; rw [require_ok_iff] at h3; rcases h3 with ⟨_, rfl⟩
    rw [loadU64_ok_iff] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩

private theorem computeMarginWithFloor_meta {effQty markP bps fl r : UInt64} {s s' : SvmState}
    (h : Program.computeMarginWithFloor effQty markP bps fl s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  unfold Program.computeMarginWithFloor at h
  by_cases h0 : (effQty == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h2⟩; rw [pure_ok_iff] at h2; rcases h2 with ⟨_, rfl⟩
    unfold Program.computeMarginReq at h1; simp only [h0, Bool.false_eq_true, ↓reduceIte] at h1
    rcases (bind_ok_iff ..).mp h1 with ⟨_, s2, h2', h3'⟩
    have hm1 := MathSpecs.mulDiv64Ceil_preservesMeta effQty markP POS_SCALE s _ s2 h2'
    have hm2 := MathSpecs.mulDiv64Ceil_preservesMeta _ bps BPS_DEN s2 _ s' h3'
    exact ⟨hm2.2.2.2.2.2.2.2.trans hm1.2.2.2.2.2.2.2, hm2.2.2.2.2.2.2.1.trans hm1.2.2.2.2.2.2.1⟩

private abbrev DirtyKeys4Mem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k0 k1 kA kB : Pubkey) : Prop :=
  ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
    (∀ (i : Nat) (hi : i < metas.length), ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
      ((metas[i]'hi).key = k0 ∨ (metas[i]'hi).key = k1 ∨ (metas[i]'hi).key = kA ∨ (metas[i]'hi).key = kB) →
      ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
    sPost.mem x = (serializeTx c metas signers ix progId).mem x

private abbrev SplSlot165 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState) (k : Pubkey) : Prop :=
  (∀ a1, c.accts k = some a1 → a1.owner = splTokenProgId ∧ a1.data.size = 165) ∧
  (∀ a2, (commitTx c metas signers sPost).accts k = some a2 → a2.owner = splTokenProgId ∧ a2.data.size = 165)

private abbrev SplPostAdd (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState) (k : Pubkey) (amt : UInt64) : Prop :=
  ∀ vA, c.accts k = some vA → vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
    ∃ vPost, (commitTx c metas signers sPost).accts k = some vPost ∧ vPost.isInitSplTokenV1 ∧
      vPost.splMint = vA.splMint ∧ vPost.splOwner = vA.splOwner ∧ vPost.splDelegateOpt = 0 ∧ vPost.splAmount.toNat = vA.splAmount.toNat + amt.toNat

private abbrev SplPostSub (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState) (k : Pubkey) (amt : UInt64) : Prop :=
  ∀ vA, c.accts k = some vA → vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
    ∃ vPost, (commitTx c metas signers sPost).accts k = some vPost ∧ vPost.isInitSplTokenV1 ∧
      vPost.splMint = vA.splMint ∧ vPost.splOwner = vA.splOwner ∧ vPost.splDelegateOpt = 0 ∧ vPost.splAmount.toNat + amt.toNat = vA.splAmount.toNat

private theorem checkAllLegsFreshLoop_true_meta (pflData freshCtx curSlot idx : UInt64) (s s' : SvmState)
    (h : Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx true s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId := by
  suffices ∀ (k : Nat) (i : UInt64), MAX_LEGS.toNat - i.toNat = k →
      ∀ st st', Program.checkAllLegsFreshLoop pflData freshCtx curSlot i true st = .ok () st' →
      st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId from this (MAX_LEGS.toNat - idx.toNat) idx rfl s s' h
  intro k; induction k with
  | zero =>
    intro i hi st st' hst; unfold Program.checkAllLegsFreshLoop at hst
    have hge : i ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega)
    simp only [hge, ↓reduceDIte, pure_ok_iff] at hst; rcases hst with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  | succ k' ih =>
    intro i hi st st' hst; unfold Program.checkAllLegsFreshLoop at hst
    have hnot : ¬ (i ≥ MAX_LEGS) := fun hge => by have := UInt64.le_iff_toNat_le.mp hge; omega
    simp only [hnot, ↓reduceDIte] at hst; have hst := bind_loadU8_ok hst
    have hOne : ∃ s1, s1.cpiHandler = st.cpiHandler ∧ s1.callerProgramId = st.callerProgramId ∧
        Program.checkAllLegsFreshLoop pflData freshCtx curSlot (i + 1) true s1 = .ok () st' := by
      by_cases hAct : (st.readU8 (Program.legPtrAt pflData i + LegOff.active) != 0) = true
      · simp only [hAct, ↓reduceIte] at hst; have hst := bind_loadU8_ok hst
        by_cases hSide : (st.readU8 (Program.legPtrAt pflData i + LegOff.side) != SIDE_FLAT) = true
        · simp only [hSide, ↓reduceIte] at hst
          have hst := bind_loadU64_ok hst; have ⟨_, hst⟩ := bind_require_ok hst; have hst := bind_loadU8_ok hst
          have hst := bind_loadU64_ok hst; have hst := bind_loadU64_ok hst; have ⟨_, hst⟩ := bind_require_ok hst
          by_cases hFC : (freshCtx != 0) = true
          · simp only [hFC, ↓reduceIte] at hst
            rcases (bind_ok_iff ..).mp hst with ⟨_, s1, hVer, hRec⟩; unfold Program.verifyLegMktFresh at hVer
            have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
            rcases do_if_val_jp_ok hVer with ⟨m1, sA, hA, hVer⟩
            have hsA : sA = st := by by_cases hc : st.readU64 (freshCtx + 16) > 0 <;> simp only [hc, ↓reduceIte] at hA; exact findMktInArrLoop_pure _ _ _ _ _ _ _ hA; exact ((pure_ok_iff ..).mp hA).2
            subst sA; dsimp only at hVer
            have hFound : ∃ mFound, (SolanaM.require (mFound != 0) PErr.stalePortfolioLeg >>= fun _ =>
                Program.verifyLegFreshAgainstMkt pflData (Program.legPtrAt pflData i) mFound (st.readU64 (freshCtx + 0)) curSlot true) st = .ok () s1 := by
              by_cases hc1 : (m1 != 0) = true
              · simp only [hc1, ↓reduceIte] at hVer; rcases (bind_ok_iff ..).mp hVer with ⟨mF, _, hB, hTail⟩; rw [pure_ok_iff] at hB; rcases hB with ⟨_, rfl⟩; exact ⟨mF, hTail⟩
              · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hVer
                by_cases hc2 : st.readU64 (freshCtx + 32) > 0
                · simp only [hc2, ↓reduceIte] at hVer; rcases (bind_ok_iff ..).mp hVer with ⟨mF, sB, hB, hTail⟩; have hsB := findMktInTrailLoop_pure _ _ _ _ _ _ hB; subst sB; exact ⟨mF, hTail⟩
                · simp only [hc2, ↓reduceIte] at hVer; rcases (bind_ok_iff ..).mp hVer with ⟨mF, _, hB, hTail⟩; rw [pure_ok_iff] at hB; rcases hB with ⟨_, rfl⟩; exact ⟨mF, hTail⟩
            rcases hFound with ⟨_, hVer⟩; have ⟨_, hVer⟩ := bind_require_ok hVer; unfold Program.verifyLegFreshAgainstMkt at hVer
            rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hVer with ⟨_, _, hVer⟩
            rcases bind_pureM_ok (PureM.dataLen _) hVer with ⟨_, _, hVer⟩
            have ⟨_, hVer⟩ := bind_require_ok hVer; have hVer := bind_loadU32_ok hVer; have ⟨_, hVer⟩ := bind_require_ok hVer
            have hVer := bind_loadU8_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU8_ok hVer
            simp only [Bool.or_true, ↓reduceIte] at hVer
            have ⟨_, hVer⟩ := bind_require_ok hVer; have ⟨_, hVer⟩ := bind_require_ok hVer; have hVer := bind_loadU64_ok hVer; have ⟨_, hVer⟩ := bind_require_ok hVer
            have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer; have hVer := bind_loadU64_ok hVer
            rcases (bind_ok_iff ..).mp hVer with ⟨_, sM1, hM1, hVer⟩; rcases (bind_ok_iff ..).mp hVer with ⟨_, sM2, hM2, hVer⟩
            have hVer := bind_loadU64_ok hVer; rw [require_ok_iff] at hVer; rcases hVer with ⟨_, hsM2⟩; subst hsM2
            have hm1 := MathSpecs.mulDiv64_preservesMeta _ _ _ st _ sM1 hM1; have hm2 := computeMarginWithFloor_meta hM2
            exact ⟨s1, hm2.1.trans hm1.2.2.2.2.2.2.2, hm2.2.trans hm1.2.2.2.2.2.2.1, hRec⟩
          · simp only [hFC, Bool.false_eq_true, ↓reduceIte] at hst; exact ⟨st, rfl, rfl, hst⟩
        · simp only [hSide, Bool.false_eq_true, ↓reduceIte] at hst; exact ⟨st, rfl, rfl, hst⟩
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hst; exact ⟨st, rfl, rfl, hst⟩
    rcases hOne with ⟨s1, hc1, hp1, hRec⟩
    have hi1 : (i + 1).toNat = i.toNat + 1 := ptr_add 1 1 (by have : MAX_LEGS.toNat = 8 := rfl; omega)
    have hIH := ih (i + 1) (by omega) s1 st' hRec; exact ⟨hIH.1.trans hc1, hIH.2.trans hp1⟩

private theorem disj_data_span {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j1 j2 : Nat} (hj1 : j1 < metas.length) (hj2 : j2 < metas.length) (hne : j1 ≠ j2)
    (hnd1 : ((txAccSpecs c metas signers)[j1]'(by rw [txAccSpecs_length]; exact hj1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[j2]'(by rw [txAccSpecs_length]; exact hj2)).isDup = false)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ (c.acctOrEmpty (metas[j2]'hj2).key).data.size) {x : UInt64}
    (hIn1 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1) (c.acctOrEmpty (metas[j1]'hj1).key).data.size x) :
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2) + off) w x :=
  fun hin => inSlotFull_disjoint_of_ne c metas signers ix progId hB hj1 hj2 hne hnd1 hnd2 (slot_data_span_in_full (progId := progId) hB hj2 hnd2 hFit x hin) hIn1

private theorem cpi_slot_agree {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPre sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) {j iSrc iDst : Nat} (hj : j < metas.length) (hSrc : iSrc < metas.length) (hDst : iDst < metas.length) (hneSrc : j ≠ iSrc) (hneDst : j ≠ iDst)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hndSrc : ((txAccSpecs c metas signers)[iSrc]'(by rw [txAccSpecs_length]; exact hSrc)).isDup = false)
    (hndDst : ((txAccSpecs c metas signers)[iDst]'(by rw [txAccSpecs_length]; exact hDst)).isDup = false)
    (hSzSrc : (c.acctOrEmpty (metas[iSrc]'hSrc).key).data.size = 165) (hSzDst : (c.acctOrEmpty (metas[iDst]'hDst).key).data.size = 165)
    (hFrCpi : SplCpiFrame sPre sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst))
    {x : UInt64} (hx : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) : sPost.mem x = sPre.mem x :=
  hFrCpi x (by unfold inSlotFull inSpanNat at hx; have := (serializeTx_slot_info c metas signers ix progId hB hj hndj).1; omega)
    (disj_data_span (progId := progId) hB hj hSrc hneSrc hndj hndSrc (by rw [hSzSrc]; decide) hx)
    (disj_data_span (progId := progId) hB hj hDst hneDst hndj hndDst (by rw [hSzDst]; decide) hx)
    (fun hin => inSlotFull_disjoint_of_ne c metas signers ix progId hB hj hSrc hneSrc hndj hndSrc (slot_lamports_in_full (progId := progId) hB hSrc hndSrc x hin) hx)
    (fun hin => inSlotFull_disjoint_of_ne c metas signers ix progId hB hj hDst hneDst hndj hndDst (slot_lamports_in_full (progId := progId) hB hDst hndDst x hin) hx)

private theorem same_slot_disj {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {o1 o2 w2 : UInt64} {w1 : Nat} (h1 : o1.toNat + w1 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) (h2 : o2.toNat + w2.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (hDisj : o1.toNat + w1 ≤ o2.toNat ∨ o2.toNat + w2.toNat ≤ o1.toNat) {x : UInt64}
    (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + o1) w1 x) :
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + o2) w2 x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have ho1 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := o1) (by have := hI.2.1; omega)
  have ho2 := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := o2) (by have := hI.2.1; omega)
  intro hin; unfold inSpanNat at hx; unfold inSpan at hin; omega

private theorem slot_readU64_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s1 s2 : SvmState} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) {off : UInt64}
    (hFit : off.toNat + 8 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (hAg : ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) 8 x →
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → s1.mem x = s2.mem x) :
    s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) = s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have hNW := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := off) (by have := hI.2.1; omega)
  exact readU64_eq_of_mem_agree (by have := hI.2.1; omega) fun x hx => hAg x hx (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega)

private theorem slot_readU64_eq_pre {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s1 : SvmState} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {aPre : ChainAcct} (haPre : c.accts (metas[j]'hj).key = some aPre) {off : UInt64} (hFit : off.toNat + 8 ≤ aPre.data.size)
    (hAg : ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) 8 x →
      inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → s1.mem x = (serializeTx c metas signers ix progId).mem x) :
    s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) = byteArrayReadU64 aPre.data off.toNat := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = aPre := by unfold Chain.acctOrEmpty; rw [haPre]
  rw [slot_readU64_eq (progId := progId) hB hj hnd (by rw [hOr]; exact hFit) hAg]
  have hR := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd off.toNat (by rw [hOr]; exact hFit); rw [hOr, UInt64.ofNat_toNat] at hR; exact hR

private theorem slot_key_eq_of_agree {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {s1 s2 : SvmState} (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hAg : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → s1.mem x = s2.mem x) :
    accKey s1 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = accKey s2 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  exact readPubkey_eq_of_mem_agree (by have := hI.2.1; omega) fun x hx => hAg x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega)

private theorem spl_slot_nonperc (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hOwn : accOwner (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = splTokenProgId)
    (hDL : (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165)
    (hOwnAgree : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDLAgree : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) :
    SplSlot165 c metas signers sPost (metas[j]'hj).key := by
  have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd; have hSz := spl_slot_size_eq hB hj hnd hDL
  have hPre : ∀ a1, c.accts (metas[j]'hj).key = some a1 → a1.owner = splTokenProgId ∧ a1.data.size = 165 := fun a1 h1 => by
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a1 := by unfold Chain.acctOrEmpty; rw [h1]
    exact ⟨by rw [← hOr, ← hI.2.2.2.2.1]; exact hOwn, hOr ▸ hSz⟩
  refine ⟨hPre, fun a2 h2 => ?_⟩
  by_cases hW : metaIsWritable metas (metas[j]'hj).key = true
  · cases ha1 : c.accts (metas[j]'hj).key with
    | none => unfold Chain.acctOrEmpty at hSz; rw [ha1] at hSz; cases hSz
    | some a1 =>
      obtain ⟨a2', hC, hOwn', hSz', _, _, _, _, _, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost _ a1 hB ha1 j hj rfl hnd hW hOwnAgree hDLAgree
      rw [hC] at h2; cases h2; exact ⟨hOwn'.trans (hPre a1 ha1).1, hSz'.trans (hPre a1 ha1).2⟩
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hW)] at h2; exact hPre a2 h2

private theorem spl_slot_post_v1 (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : (serializeTx c metas signers ix df.percProgId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) ≠ 0)
    {vPre : ChainAcct} (hvPre : c.accts (metas[j]'hj).key = some vPre) (hvSpl : vPre.isInitSplTokenV1) (hvDel : vPre.splDelegateOpt = 0)
    (hOwnAgree : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDLAgree : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDataAgree : ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 165 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {newAmt : UInt64} (hAmt : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) = newAmt) :
    ∃ vPost : ChainAcct, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some vPost ∧ vPost.isInitSplTokenV1 ∧
      vPost.splMint = vPre.splMint ∧ vPost.splOwner = vPre.splOwner ∧ vPost.splDelegateOpt = 0 ∧ vPost.splAmount = newAmt := by
  have hI := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
  have hW := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hj hnd hWrt
  obtain ⟨vPost, hCommit, hOwn', hSz', _, hPB, _, _, hU64', _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost _ vPre hB hvPre j hj rfl hnd hW hOwnAgree hDLAgree
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have h64 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 64 64 (by have := hI.2.1; omega)
  have hByte : ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) → byteArrayRead vPost.data i = byteArrayRead vPre.data i := fun i hi hout => by
    refine slot_byte_eq_of_mem_agree (progId := df.percProgId) hB hj rfl hnd hvPre hPB (by rw [hvSpl.2.1]; exact hi) ?_
    have hiNW := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by have := hI.2.1; omega)
    exact hDataAgree _ ⟨by omega, by omega⟩ (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  exact ⟨vPost, hCommit, ⟨hOwn'.trans hvSpl.1, hSz'.trans hvSpl.2.1, by unfold ChainAcct.splState; rw [hByte 108 (by decide) (Or.inr (by decide))]; exact hvSpl.2.2⟩,
    Spec.byteArrayReadPubkey_eq_of_bytes (fun m hm => hByte (0 + m) (by omega) (Or.inl (by omega))),
    Spec.byteArrayReadPubkey_eq_of_bytes (fun m hm => hByte (32 + m) (by omega) (Or.inl (by omega))),
    (Spec.byteArrayReadU32_eq_of_bytes (fun m hm => hByte (72 + m) (by omega) (Or.inr (by omega)))).trans hvDel,
    by unfold ChainAcct.splAmount; rw [hU64' 64 (by rw [hvSpl.2.1]; decide)]; exact hAmt⟩

private theorem dex_mut_4b_post (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) (h0 : 0 < metas.length) (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'h0).key = true) {dPre : ChainAcct} (hdPre : c.accts (metas[0]'h0).key = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre)
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) dPre.data.size x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 88) 24 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {newV newC newI : UInt64} (hV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = newV)
    (hC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = newC)
    (hI_ : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = newI) :
    ∃ dPost : ChainAcct, (commitTx c metas signers sPost).accts (metas[0]'h0).key = some dPost ∧ isLiveDexAcct df.percProgId dPost ∧
      (∀ i, DexBirthFrozenOff i → byteArrayRead dPost.data i = byteArrayRead dPre.data i) ∧ acctDexQuoteMint dPost = acctDexQuoteMint dPre ∧
      acctDexVaultPda dPost = acctDexVaultPda dPre ∧ acctDexVaultBalance dPost = newV ∧ acctDexTotalCapital dPost = newC ∧
      acctDexTotalInsurance dPost = newI ∧ acctDexTotalResidual dPost = acctDexTotalResidual dPre ∧ acctDexTotalRewards dPost = acctDexTotalRewards dPre := by
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hdSz : dPre.data.size = 128 := hdLive.2.1; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) 40 40 (by have := hI0.2.1; omega)
  have h88 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 88 88 (by have := hI0.2.1; omega)
  have hHdr := slot_hdr_agree_of_memOut hB h0 hnd0 fun x hx =>
    hOut x (by unfold inSpanNat at hx; have := hI0.1; omega) (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega) (fun hin => by unfold inSpanNat at hx hin; rw [h88] at hin; omega)
  obtain ⟨dPost, hCommit, hOwn', hSz', _, hPB, _, _, hU64', _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost _ dPre hB hdPre 0 h0 rfl hnd0 hW0 hHdr.1 hHdr.2
  have hByte : ∀ i : Nat, i < 128 → (i < 88 ∨ 112 ≤ i) → byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    refine slot_byte_eq_of_mem_agree (progId := df.percProgId) hB h0 rfl hnd0 hdPre hPB (by rw [hdSz]; exact hi) ?_
    have hiNW := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (k := i) (by have := hI0.2.1; omega)
    exact hOut _ (by have := hI0.1; omega) (by unfold inSlotFull inSpanNat; omega) (fun hin => by unfold inSpanNat at hin; omega)
  have hBF : ∀ i, DexBirthFrozenOff i → byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi => hByte i (by unfold DexBirthFrozenOff at hi; omega) (Or.inl (by unfold DexBirthFrozenOff at hi; omega))
  have hBFf := dexBirthFrozen_preserves_fields hBF
  exact ⟨dPost, hCommit, ⟨hOwn'.trans hdLive.1, hSz'.trans hdSz, hBFf.1.trans hdLive.2.2⟩, hBF, hBFf.2.2.2.2.2.1, hBFf.2.2.2.2.2.2,
    (hU64' 88 (by rw [hdSz]; decide)).trans hV, (hU64' 96 (by rw [hdSz]; decide)).trans hC, (hU64' 104 (by rw [hdSz]; decide)).trans hI_,
    Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (112 + m) (by omega) (Or.inr (by omega))),
    Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (120 + m) (by omega) (Or.inr (by omega)))⟩

private theorem pfl_cap_mut_post (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) (h1 : 1 < metas.length) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hW1 : metaIsWritable metas (metas[1]'h1).key = true) {fPre : ChainAcct} (hfPre : c.accts (metas[1]'h1).key = some fPre) (hfLive : isLivePflAcct df.percProgId fPre)
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) fPre.data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {newCap : UInt64} (hCap : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) = newCap) :
    ∃ fPost : ChainAcct, (commitTx c metas signers sPost).accts (metas[1]'h1).key = some fPost ∧ isLivePflAcct df.percProgId fPost ∧
      acctPflDex fPost = acctPflDex fPre ∧ acctPflOwner fPost = acctPflOwner fPre ∧ acctPflMatcherCtx fPost = acctPflMatcherCtx fPre ∧
      acctPflTotalLockedMm fPost = acctPflTotalLockedMm fPre ∧ allLegsBytesEq fPre fPost ∧ acctPflCapital fPost = newCap := by
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hfSz : fPre.data.size = 976 := hfLive.2.1; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)
  have h88 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.capital 88 (by have := hI1.2.1; omega)
  have hHdr := slot_hdr_agree_of_memOut hB h1 hnd1 fun x hx =>
    hOut x (by unfold inSpanNat at hx; have := hI1.1; omega) (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega) (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [h88] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  obtain ⟨fPost, hCommit, hOwn', hSz', _, hPB, _, _, hU64', _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost _ fPre hB hfPre 1 h1 rfl hnd1 hW1 hHdr.1 hHdr.2
  have hByte : ∀ i : Nat, i < 976 → (i < 88 ∨ 96 ≤ i) → byteArrayRead fPost.data i = byteArrayRead fPre.data i := fun i hi hout => by
    refine slot_byte_eq_of_mem_agree (progId := df.percProgId) hB h1 rfl hnd1 hfPre hPB (by rw [hfSz]; exact hi) ?_
    have hiNW := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (k := i) (by have := hI1.2.1; omega)
    exact hOut _ (by have := hI1.1; omega) (by unfold inSlotFull inSpanNat; omega) (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  exact ⟨fPost, hCommit, ⟨hOwn'.trans hfLive.1, hSz'.trans hfSz, (Spec.byteArrayReadU32_eq_of_bytes (fun m hm => hByte (0 + m) (by omega) (Or.inl (by omega)))).trans hfLive.2.2⟩,
    Spec.byteArrayReadPubkey_eq_of_bytes (fun m hm => hByte (24 + m) (by omega) (Or.inl (by omega))),
    Spec.byteArrayReadPubkey_eq_of_bytes (fun m hm => hByte (56 + m) (by omega) (Or.inl (by omega))),
    Spec.byteArrayReadPubkey_eq_of_bytes (fun m hm => hByte (112 + m) (by omega) (Or.inr (by omega))),
    Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (16 + m) (by omega) (Or.inl (by omega))),
    fun sIdx hsIdx m hm => (hByte (legOffNat sIdx + m)
      (by unfold legOffNat; have h144 : PflOff.headerSize.toNat = 144 := rfl; have h104 : PflOff.legStride.toNat = 104 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl; rw [h104] at hm; rw [h144, h104]; have := Nat.mul_le_mul_right 104 (show sIdx ≤ 7 by omega); omega)
      (Or.inr (by unfold legOffNat; have : PflOff.headerSize.toNat = 144 := rfl; omega))).symm, (hU64' 88 (by rw [hfSz]; decide)).trans hCap⟩

private theorem mkt_ins_mut_post (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) (h1 : 1 < metas.length) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hW1 : metaIsWritable metas (metas[1]'h1).key = true) {mPre : ChainAcct} (hmPre : c.accts (metas[1]'h1).key = some mPre) (hmLive : isLiveMktAcct df.percProgId mPre)
    (hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) mPre.data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {newIns : UInt64} (hIns : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = newIns) :
    ∃ mPost : ChainAcct, (commitTx c metas signers sPost).accts (metas[1]'h1).key = some mPost ∧ isLiveMktAcct df.percProgId mPost ∧
      (∀ i, MktBirthFrozenOff i → byteArrayRead mPost.data i = byteArrayRead mPre.data i) ∧ acctMktInsurance mPost = newIns ∧
      acctMktInsFronted mPost = acctMktInsFronted mPre ∧ acctMktMaxFrontBps mPost = acctMktMaxFrontBps mPre ∧ acctMktDeficitMode mPost = acctMktDeficitMode mPre ∧
      (acctMktMarkPrice mPost = acctMktMarkPrice mPre ∧ acctMktKLong mPost = acctMktKLong mPre ∧ acctMktKShort mPost = acctMktKShort mPre) ∧
      (ChainMktNoBankruptcyNoAdl df.percProgId mPre → ChainMktNoBankruptcyNoAdl df.percProgId mPost) ∧
      (ChainMktAdlProRataInv df.percProgId mPre → ChainMktAdlProRataInv df.percProgId mPost) ∧ (MktValueEvent.zero (metas[1]'h1).key).valid mPre mPost := by
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hmSz : mPre.data.size = 400 := hmLive.2.1; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have h40 := ptr_add (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) 40 40 (by have := hI1.2.1; omega)
  have h184 := ptr_add (b := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.insurance 184 (by have := hI1.2.1; omega)
  have hHdr := slot_hdr_agree_of_memOut hB h1 hnd1 fun x hx =>
    hOut x (by unfold inSpanNat at hx; have := hI1.1; omega) (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; omega) (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [h184] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  obtain ⟨mPost, hCommit, hOwn', hSz', _, hPB, _, _, hU64', _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost _ mPre hB hmPre 1 h1 rfl hnd1 hW1 hHdr.1 hHdr.2
  have hByte : ∀ i : Nat, i < 400 → ¬ (184 ≤ i ∧ i < 192) → byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hn1 => by
    refine slot_byte_eq_of_mem_agree (progId := df.percProgId) hB h1 rfl hnd1 hmPre hPB (by rw [hmSz]; exact hi) ?_
    have hiNW := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (k := i) (by have := hI1.2.1; omega)
    exact hOut _ (by have := hI1.1; omega) (by unfold inSlotFull inSpanNat; omega) (fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hBF : ∀ i, MktBirthFrozenOff i → byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi => hByte i (by unfold MktBirthFrozenOff at hi; omega) (by unfold MktBirthFrozenOff at hi; omega)
  have hBFf := mktBirthFrozen_preserves_fields hBF
  have hU64Eq : ∀ off : Nat, off + 8 ≤ 400 → (off + 8 ≤ 184 ∨ 192 ≤ off) → byteArrayReadU64 mPost.data off = byteArrayReadU64 mPre.data off :=
    fun off _ _ => Spec.byteArrayReadU64_eq_of_bytes (fun m hm => hByte (off + m) (by omega) (by omega))
  have hDef : acctMktDeficitMode mPost = acctMktDeficitMode mPre := hByte 5 (by decide) (by omega)
  have hFront : acctMktInsFronted mPost = acctMktInsFronted mPre := hU64Eq 360 (by decide) (by decide)
  have hOiL : acctMktOiLong mPost = acctMktOiLong mPre := hU64Eq 208 (by decide) (by decide); have hOiS : acctMktOiShort mPost = acctMktOiShort mPre := hU64Eq 216 (by decide) (by decide)
  have hRL : acctMktRawBasisLong mPost = acctMktRawBasisLong mPre := hU64Eq 224 (by decide) (by decide); have hRS : acctMktRawBasisShort mPost = acctMktRawBasisShort mPre := hU64Eq 232 (by decide) (by decide)
  have hAL : acctMktAdlLong mPost = acctMktAdlLong mPre := hU64Eq 240 (by decide) (by decide); have hAS : acctMktAdlShort mPost = acctMktAdlShort mPre := hU64Eq 248 (by decide) (by decide)
  exact ⟨mPost, hCommit, ⟨hOwn'.trans hmLive.1, hSz'.trans hmSz, hBFf.1.trans hmLive.2.2⟩, hBF, (hU64' 184 (by rw [hmSz]; decide)).trans hIns, hFront,
    hBFf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hDef, ⟨hU64Eq 80 (by decide) (by decide), hU64Eq 256 (by decide) (by decide), hU64Eq 264 (by decide) (by decide)⟩,
    fun hNB _ => by rw [hDef, hOiL, hOiS, hRL, hRS, hAL, hAS]; exact hNB hmLive, fun hAdl _ => by rw [hOiL, hOiS, hRL, hRS, hAL, hAS]; exact hAdl hmLive,
    mktValueEvent_zero_of_unchanged (hU64Eq 192 (by decide) (by decide)) (hU64Eq 176 (by decide) (by decide)) hFront hOiL hOiS hRL hRS hAL hAS⟩

private theorem dex_span_in_4b {p : AccountView} {off : UInt64}
    (hNW : (AccountView.dataPtr p).toNat + DexOff.size.toNat < 2 ^ 64) (hLo : 88 ≤ off.toNat) (hHi : off.toNat + 8 ≤ 112)
    {x : UInt64} (hin : inSpan (AccountView.dataPtr p + off) 8 x) :
    inSpanNat (AccountView.dataPtr p + 88) 24 x := by
  have : DexOff.size.toNat = 128 := rfl
  unfold inSpan at hin; unfold inSpanNat
  rw [u64_add_toNat_noWrap (by omega)] at hin; rw [ptr_add 88 88 (by omega)]
  have : (8 : UInt64).toNat = 8 := rfl; omega

private theorem dirtyKeys4_mem_of_01_cpi {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sMid sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h3 : 3 < metas.length) (h5 : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false) (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hSz3 : (c.acctOrEmpty (metas[3]'h3).key).data.size = 165) (hSz5 : (c.acctOrEmpty (metas[5]'h5).key).data.size = 165)
    (h01 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty (metas[0]'h0).key).data.size x →
      ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty (metas[1]'h1).key).data.size x → sPost.mem x = sMid.mem x)
    (hCpi : SplCpiFrame (serializeTx c metas signers ix progId) sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) :
    DirtyKeys4Mem c metas signers ix progId sPost (metas[0]'h0).key (metas[1]'h1).key (metas[3]'h3).key (metas[5]'h5).key := fun x hx hNotD => by
  rw [h01 x hx (hNotD 0 h0 hnd0 (Or.inl rfl)) (hNotD 1 h1 hnd1 (Or.inr (Or.inl rfl)))]
  exact hCpi x hx (fun hin => hNotD 3 h3 hnd3 (Or.inr (Or.inr (Or.inl rfl))) (slot_data_span_in_full (progId := progId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
    (fun hin => hNotD 5 h5 hnd5 (Or.inr (Or.inr (Or.inr rfl))) (slot_data_span_in_full (progId := progId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
    (fun hin => hNotD 3 h3 hnd3 (Or.inr (Or.inr (Or.inl rfl))) (slot_lamports_in_full (progId := progId) hB h3 hnd3 x hin))
    (fun hin => hNotD 5 h5 hnd5 (Or.inr (Or.inr (Or.inr rfl))) (slot_lamports_in_full (progId := progId) hB h5 hnd5 x hin))

private theorem dirtyKeys4_mem_of_cpi_01 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sMid sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h3 : 3 < metas.length) (h5 : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false) (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hSz3 : (c.acctOrEmpty (metas[3]'h3).key).data.size = 165) (hSz5 : (c.acctOrEmpty (metas[5]'h5).key).data.size = 165)
    (hCpi : SplCpiFrame sMid sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
    (h01 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty (metas[0]'h0).key).data.size x →
      ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty (metas[1]'h1).key).data.size x → sMid.mem x = (serializeTx c metas signers ix progId).mem x) :
    DirtyKeys4Mem c metas signers ix progId sPost (metas[0]'h0).key (metas[1]'h1).key (metas[3]'h3).key (metas[5]'h5).key := fun x hx hNotD => by
  rw [hCpi x hx (fun hin => hNotD 5 h5 hnd5 (Or.inr (Or.inr (Or.inr rfl))) (slot_data_span_in_full (progId := progId) hB h5 hnd5 (by rw [hSz5]; decide) x hin))
    (fun hin => hNotD 3 h3 hnd3 (Or.inr (Or.inr (Or.inl rfl))) (slot_data_span_in_full (progId := progId) hB h3 hnd3 (by rw [hSz3]; decide) x hin))
    (fun hin => hNotD 5 h5 hnd5 (Or.inr (Or.inr (Or.inr rfl))) (slot_lamports_in_full (progId := progId) hB h5 hnd5 x hin))
    (fun hin => hNotD 3 h3 hnd3 (Or.inr (Or.inr (Or.inl rfl))) (slot_lamports_in_full (progId := progId) hB h3 hnd3 x hin))]
  exact h01 x hx (hNotD 0 h0 hnd0 (Or.inl rfl)) (hNotD 1 h1 hnd1 (Or.inr (Or.inl rfl)))

private theorem dex_slot_vaultPda_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) (h0 : 0 < metas.length) (h5 : 5 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    {dPre : ChainAcct} (hdPre : c.accts (metas[0]'h0).key = some dPre) (hdSz : dPre.data.size = 128)
    (hEq : readPubkey (serializeTx c metas signers ix progId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultPda) =
           accKey (serializeTx c metas signers ix progId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) :
    acctDexVaultPda dPre = (metas[5]'h5).key := by
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hR := serializeTx_slot_readPubkey c metas signers ix progId hB h0 hnd0 40 (by rw [hOr0, hdSz]; decide)
  rw [hOr0] at hR; exact hR.symm.trans (hEq.trans (serializeTx_slot_info c metas signers ix progId hB h5 hnd5).2.2.2.1)

private theorem dexConserved_of_inflow4 (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) {k0 k1 kSrc kVlt : Pubkey} {dPre dPost a1Pre : ChainAcct} {amt : UInt64}
    (hMem : DirtyKeys4Mem c metas signers ix df.percProgId sPost k0 k1 kSrc kVlt)
    (hdPre : c.accts k0 = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre)
    (hdPost : (commitTx c metas signers sPost).accts k0 = some dPost) (hdPostLive : isLiveDexAcct df.percProgId dPost)
    (hQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre) (hVP : acctDexVaultPda dPost = acctDexVaultPda dPre) (hVltKey : acctDexVaultPda dPre = kVlt)
    (hVPost : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat + amt.toNat) (h4BPost : acctDexFourBuckets dPost = acctDexFourBuckets dPre + amt.toNat)
    (ha1Pre : c.accts k1 = some a1Pre) (ha1NotDex : ¬ isLiveDexAcct df.percProgId a1Pre) (ha1Own : a1Pre.owner = df.percProgId)
    (hSPLSrc : ∀ a1, c.accts kSrc = some a1 → a1.owner = splTokenProgId ∧ a1.data.size = 165)
    (hSPLVlt : ∀ a1, c.accts kVlt = some a1 → a1.owner = splTokenProgId ∧ a1.data.size = 165)
    (hSrcNotVault : ∀ vA, c.accts kSrc = some vA → vA.isInitSplTokenV1 → vA.splOwner = df.vaultPdaKey → vA.splDelegateOpt = 0 → False)
    (hVltPost : SplPostAdd c metas signers sPost kVlt amt) :
    ChainDexConserved df c → ChainDexConserved df (commitTx c metas signers sPost) := fun hCons => by
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1 ∨ k = kSrc ∨ k = kVlt
  rcases hCons with ⟨hVT, dA, vA, hdA, hdL, hA_qm, hA_vp, hA_4b, hvA, hvSpl, hvM, hvO, hvD, hvLe⟩
  have hNeSrc : df.vaultTokKey ≠ kSrc := fun hEq => hSrcNotVault vA (hEq ▸ hvA) hvSpl hvO hvD
  by_cases hDexEq : df.dexKey = k0
  · subst hDexEq; rw [hdPre] at hdA; cases hdA
    have hVltEq : df.vaultTokKey = kVlt := hVT.trans (hA_vp.symm.trans hVltKey)
    obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ := hVltPost vA (hVltEq ▸ hvA) hvSpl hvD
    exact ⟨hVT, dPost, vPost, hdPost, hdPostLive, hQM.trans hA_qm, hVP.trans hA_vp, by omega, hVltEq ▸ hvPost, hvSpl2, hvM2.trans hvM, hvO2.trans hvO, hvD2, by omega⟩
  · have hdSame := commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
      (fun hd => hd.elim hDexEq fun hd => hd.elim (fun h => by rw [h, ha1Pre] at hdA; cases hdA; exact ha1NotDex hdL) fun hd =>
        hd.elim (fun h => (not_perc_of_splOwner df (hSPLSrc dA (h ▸ hdA)).1).1 hdL) (fun h => (not_perc_of_splOwner df (hSPLVlt dA (h ▸ hdA)).1).1 hdL)) hdA
    by_cases hVltEq : df.vaultTokKey = kVlt
    · obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ := hVltPost vA (hVltEq ▸ hvA) hvSpl hvD
      exact ⟨hVT, dA, vPost, hdSame, hdL, hA_qm, hA_vp, hA_4b, hVltEq ▸ hvPost, hvSpl2, hvM2.trans hvM, hvO2.trans hvO, hvD2, by omega⟩
    · exact ⟨hVT, dA, vA, hdSame, hdL, hA_qm, hA_vp, hA_4b,
        commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
          (fun hd => hd.elim (fun h => by rw [h, hdPre] at hvA; cases hvA; exact df.percProgNeSpl (hdLive.1.symm.trans hvSpl.1)) fun hd =>
            hd.elim (fun h => by rw [h, ha1Pre] at hvA; cases hvA; exact df.percProgNeSpl (ha1Own.symm.trans hvSpl.1)) fun hd => hd.elim hNeSrc hVltEq) hvA,
        hvSpl, hvM, hvO, hvD, hvLe⟩

private theorem dexConserved_of_outflow4 (df : DeploymentFacts) {vaultBump : UInt8} (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState) (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix) {k0 k1 kDst kVlt : Pubkey} {dPre dPost a1Pre : ChainAcct} {amt : UInt64} {bump : UInt8}
    (hMem : DirtyKeys4Mem c metas signers ix df.percProgId sPost k0 k1 kDst kVlt)
    (hdPre : c.accts k0 = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre)
    (hdPost : (commitTx c metas signers sPost).accts k0 = some dPost) (hdPostLive : isLiveDexAcct df.percProgId dPost)
    (hQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre) (hVP : acctDexVaultPda dPost = acctDexVaultPda dPre) (hVltKey : acctDexVaultPda dPre = kVlt)
    (hVPost : (acctDexVaultBalance dPost).toNat + amt.toNat = (acctDexVaultBalance dPre).toNat) (h4BPost : acctDexFourBuckets dPost + amt.toNat = acctDexFourBuckets dPre)
    (hPdaAuth : kVlt ∈ signers ∨ pdaDerive (pda3SeedsBytes TAG_DEX_VAULT k0 bump) (pubkeyToBytes df.percProgId) = pubkeyToBytes kVlt)
    (ha1Pre : c.accts k1 = some a1Pre) (ha1NotDex : ¬ isLiveDexAcct df.percProgId a1Pre) (ha1Own : a1Pre.owner = df.percProgId)
    (hSPLDst : ∀ a1, c.accts kDst = some a1 → a1.owner = splTokenProgId ∧ a1.data.size = 165)
    (hSPLVlt : ∀ a1, c.accts kVlt = some a1 → a1.owner = splTokenProgId ∧ a1.data.size = 165)
    (hVltPost : SplPostSub c metas signers sPost kVlt amt) (hDstPost : SplPostAdd c metas signers sPost kDst amt) :
    ChainDexConserved df c → ChainDexConserved df (commitTx c metas signers sPost) := fun hCons => by
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1 ∨ k = kDst ∨ k = kVlt
  rcases hCons with ⟨hVT, dA, vA, hdA, hdL, hA_qm, hA_vp, hA_4b, hvA, hvSpl, hvM, hvO, hvD, hvLe⟩
  by_cases hDexEq : df.dexKey = k0
  · subst hDexEq; rw [hdPre] at hdA; cases hdA
    have hVltEq : df.vaultTokKey = kVlt := hVT.trans (hA_vp.symm.trans hVltKey)
    obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ := hVltPost vA (hVltEq ▸ hvA) hvSpl hvD
    exact ⟨hVT, dPost, vPost, hdPost, hdPostLive, hQM.trans hA_qm, hVP.trans hA_vp, by omega, hVltEq ▸ hvPost, hvSpl2, hvM2.trans hvM, hvO2.trans hvO, hvD2, by omega⟩
  · have hNeVlt : df.vaultTokKey ≠ kVlt := fun hEq => by
      have hPdaEq : kVlt = df.vaultPdaKey := hEq.symm.trans hVT
      rcases hPdaAuth with hSig | hPda
      · exact hVaultNotSig (hPdaEq ▸ hSig)
      · rw [hPdaEq, ← tcb.vaultPdaDerived] at hPda; exact hDexEq (tcb.vaultPdaTargetSeedUnique k0 bump hPda).1.symm
    have hdSame := commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
      (fun hd => hd.elim hDexEq fun hd => hd.elim (fun h => by rw [h, ha1Pre] at hdA; cases hdA; exact ha1NotDex hdL) fun hd =>
        hd.elim (fun h => (not_perc_of_splOwner df (hSPLDst dA (h ▸ hdA)).1).1 hdL) (fun h => (not_perc_of_splOwner df (hSPLVlt dA (h ▸ hdA)).1).1 hdL)) hdA
    by_cases hDstEq : df.vaultTokKey = kDst
    · obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ := hDstPost vA (hDstEq ▸ hvA) hvSpl hvD
      exact ⟨hVT, dA, vPost, hdSame, hdL, hA_qm, hA_vp, hA_4b, hDstEq ▸ hvPost, hvSpl2, hvM2.trans hvM, hvO2.trans hvO, hvD2, by omega⟩
    · exact ⟨hVT, dA, vA, hdSame, hdL, hA_qm, hA_vp, hA_4b,
        commitTx_unchanged_of_not_dirtyKey_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem
          (fun hd => hd.elim (fun h => by rw [h, hdPre] at hvA; cases hvA; exact df.percProgNeSpl (hdLive.1.symm.trans hvSpl.1)) fun hd =>
            hd.elim (fun h => by rw [h, ha1Pre] at hvA; cases hvA; exact df.percProgNeSpl (ha1Own.symm.trans hvSpl.1)) fun hd => hd.elim hDstEq hNeVlt) hvA,
        hvSpl, hvM, hvO, hvD, hvLe⟩

private theorem spl_xfer_common_bundle (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sMid sCpi sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) {iSrc iDst : Nat} (hSrc : iSrc < metas.length) (hDst : iDst < metas.length) (hNeSD : iSrc ≠ iDst)
    (hndSrc : ((txAccSpecs c metas signers)[iSrc]'(by rw [txAccSpecs_length]; exact hSrc)).isDup = false)
    (hndDst : ((txAccSpecs c metas signers)[iDst]'(by rw [txAccSpecs_length]; exact hDst)).isDup = false) {amt : UInt64}
    (hMidSrc : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (c.acctOrEmpty (metas[iSrc]'hSrc).key).data.size x → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMidDst : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) (c.acctOrEmpty (metas[iDst]'hDst).key).data.size x → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hOwnSrcM : accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) = splTokenProgId)
    (hOwnDstM : accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) = splTokenProgId)
    (hDLSrcM : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc + ABI.accDataLenOffset) = 165)
    (hDLDstM : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst + ABI.accDataLenOffset) = 165)
    (hWrtDstM : sMid.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst + ABI.accIsWritableOffset) ≠ 0)
    (hDstNWM : (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64)).toNat + amt.toNat < 2 ^ 64)
    (hDstAmtC : sCpi.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64) = sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64) + amt)
    (hFrCpi : SplCpiFrame sMid sCpi (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst))
    (hPostSrc : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (c.acctOrEmpty (metas[iSrc]'hSrc).key).data.size x → sPost.mem x = sCpi.mem x)
    (hPostDst : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) (c.acctOrEmpty (metas[iDst]'hDst).key).data.size x → sPost.mem x = sCpi.mem x) :
    (c.acctOrEmpty (metas[iSrc]'hSrc).key).data.size = 165 ∧ (c.acctOrEmpty (metas[iDst]'hDst).key).data.size = 165 ∧
    (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
    (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
    SplSlot165 c metas signers sPost (metas[iSrc]'hSrc).key ∧ SplSlot165 c metas signers sPost (metas[iDst]'hDst).key ∧
    SplPostAdd c metas signers sPost (metas[iDst]'hDst).key amt := by
  let s0 := serializeTx c metas signers ix df.percProgId
  have hIS := serializeTx_slot_info c metas signers ix df.percProgId hB hSrc hndSrc
  have hID := serializeTx_slot_info c metas signers ix df.percProgId hB hDst hndDst
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPDS := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (by have := hIS.2.1; omega)
  have hPDD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) (by have := hID.2.1; omega)
  have hOwnSrc : accOwner s0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) = splTokenProgId := by
    rw [← hOwnSrcM]; unfold accOwner; exact readPubkey_eq_of_mem_agree (by rw [ownerPtr_toNat_of_lt (by have := hIS.2.1; omega)]; have := hIS.2.1; omega) (fun x hx => (hMidSrc x (slot_owner_in_full (progId := df.percProgId) hB hSrc hndSrc x hx)).symm)
  have hOwnDst : accOwner s0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) = splTokenProgId := by
    rw [← hOwnDstM]; unfold accOwner; exact readPubkey_eq_of_mem_agree (by rw [ownerPtr_toNat_of_lt (by have := hID.2.1; omega)]; have := hID.2.1; omega) (fun x hx => (hMidDst x (slot_owner_in_full (progId := df.percProgId) hB hDst hndDst x hx)).symm)
  have hDLSrc : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc + ABI.accDataLenOffset) = 165 := by
    rw [← hDLSrcM]; exact readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by have := hIS.2.1; omega)]; have := hIS.2.1; omega) (fun x hx => (hMidSrc x (slot_dataLen_in_full (progId := df.percProgId) hB hSrc hndSrc x hx)).symm)
  have hDLDst : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst + ABI.accDataLenOffset) = 165 := by
    rw [← hDLDstM]; exact readU64_eq_of_mem_agree (by rw [ptr_add ABI.accDataLenOffset 80 (by have := hID.2.1; omega)]; have := hID.2.1; omega) (fun x hx => (hMidDst x (slot_dataLen_in_full (progId := df.percProgId) hB hDst hndDst x hx)).symm)
  have hWrtDst : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hMidDst _ (by unfold inSlotFull inSpanNat; rw [ptr_add ABI.accIsWritableOffset 2 (by have := hID.2.1; omega)]; omega)]; exact hWrtDstM
  have hSzSrc := spl_slot_size_eq hB hSrc hndSrc hDLSrc; have hSzDst := spl_slot_size_eq hB hDst hndDst hDLDst
  have hHdrAg : ∀ {iA iB : Nat} (hA : iA < metas.length) (hB' : iB < metas.length) (hndA : ((txAccSpecs c metas signers)[iA]'(by rw [txAccSpecs_length]; exact hA)).isDup = false)
      (hndB : ((txAccSpecs c metas signers)[iB]'(by rw [txAccSpecs_length]; exact hB')).isDup = false) (hNe : iA ≠ iB)
      (hSzB' : (c.acctOrEmpty (metas[iB]'hB').key).data.size = 165)
      (hMidA : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iA) (c.acctOrEmpty (metas[iA]'hA).key).data.size x → sMid.mem x = s0.mem x)
      (hPostA : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iA) (c.acctOrEmpty (metas[iA]'hA).key).data.size x → sPost.mem x = sCpi.mem x)
      (hCpiA : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iA) + 64) 65 x →
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iB) + 64) 65 x →
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iA + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iB + ABI.accLamportsOffset) 8 x → sCpi.mem x = sMid.mem x)
      {off : UInt64} {len : Nat} (hO1 : off.toNat + len ≤ 72 ∨ (80 ≤ off.toNat ∧ off.toNat + len ≤ 88)),
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iA + off) len x → sPost.mem x = s0.mem x := by
    intro iA iB hA hB' hndA hndB hNe hSzB' hMidA hPostA hCpiA off len hO1 x hx
    have hIA := serializeTx_slot_info c metas signers ix df.percProgId hB hA hndA
    have hPDA := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iA) (by have := hIA.2.1; omega)
    have hOff := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iA) (b := off) (by have := hIA.2.1; omega)
    have hInA := slot_hdr_in_full (progId := df.percProgId) hB hA hndA (by omega) x hx
    rw [hPostA x hInA, hCpiA x (by unfold inSpanNat at hx; have := hIA.1; omega)
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add 64 64 (by have := hIA.2.1; omega)] at hin; omega)
      (disj_data_span (progId := df.percProgId) hB hA hB' hNe hndA hndB (by rw [hSzB']; decide) hInA)
      (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add ABI.accLamportsOffset 72 (by have := hIA.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hA hB' hNe hndA hndB (slot_lamports_in_full (progId := df.percProgId) hB hB' hndB x hin) hInA), hMidA x hInA]
  have hCpiW : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64) 65 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst + ABI.accLamportsOffset) 8 x → sCpi.mem x = sMid.mem x :=
    fun x hx h1 h2 h3 h4 => hFrCpi x hx h1 (fun hin => h2 ⟨hin.1, by have := hin.2; have : (8 : UInt64).toNat = 8 := rfl; have : (65 : UInt64).toNat = 65 := rfl; omega⟩) h3 h4
  have hSrcOwnAg := hHdrAg hSrc hDst hndSrc hndDst hNeSD hSzDst hMidSrc hPostSrc hCpiW (off := 40) (len := 32) (Or.inl (by decide))
  have hSrcDLAg := hHdrAg hSrc hDst hndSrc hndDst hNeSD hSzDst hMidSrc hPostSrc hCpiW (off := 80) (len := 8) (Or.inr (by decide))
  have hDstOwnAg := hHdrAg hDst hSrc hndDst hndSrc hNeSD.symm hSzSrc hMidDst hPostDst (fun x hx h1 h2 h3 h4 => hCpiW x hx h2 h1 h4 h3) (off := 40) (len := 32) (Or.inl (by decide))
  have hDstDLAg := hHdrAg hDst hSrc hndDst hndSrc hNeSD.symm hSzSrc hMidDst hPostDst (fun x hx h1 h2 h3 h4 => hCpiW x hx h2 h1 h4 h3) (off := 80) (len := 8) (Or.inr (by decide))
  refine ⟨hSzSrc, hSzDst, hSrcOwnAg, hSrcDLAg,
    spl_slot_nonperc df c metas signers ix sPost hB hSrc hndSrc hOwnSrc hDLSrc hSrcOwnAg hSrcDLAg,
    spl_slot_nonperc df c metas signers ix sPost hB hDst hndDst hOwnDst hDLDst hDstOwnAg hDstDLAg,
    fun vA hvD hvSplD hvDelD => by
      have hR64M : sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64) = vA.splAmount :=
        slot_readU64_eq_pre hB hDst hndDst hvD (by rw [hvSplD.2.1]; decide) fun x _ hInD => hMidDst x hInD
      have hAmtD : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64) = vA.splAmount + amt := by
        rw [slot_readU64_eq (progId := df.percProgId) (s2 := sCpi) hB hDst hndDst (by rw [hSzDst]; decide) fun x _ hInD => hPostDst x hInD, hDstAmtC, hR64M]
      obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ :=
        spl_slot_post_v1 df c metas signers ix sPost hB hDst hndDst hWrtDst hvD hvSplD hvDelD hDstOwnAg hDstDLAg
          (fun x hx hNot64 => by
            have hInD := slot_data_in_full (progId := df.percProgId) hB hDst hndDst (by rw [hSzDst]; omega) x hx
            rw [hPostDst x hInD, hFrCpi x (by unfold inSpanNat at hx; have := hID.1; omega)
              (disj_data_span (progId := df.percProgId) hB hDst hSrc hNeSD.symm hndDst hndSrc (by rw [hSzSrc]; decide) hInD) hNot64
              (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hDst hSrc hNeSD.symm hndDst hndSrc (slot_lamports_in_full (progId := df.percProgId) hB hSrc hndSrc x hin) hInD)
              (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add ABI.accLamportsOffset 72 (by have := hID.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
              hMidDst x hInD]) hAmtD
      exact ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, by rw [hvAmt2, u64_add_toNat_noWrap (by rw [← hR64M]; exact hDstNWM)]⟩⟩

private theorem spl_inflow_bundle (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sMid sCpi sPost : SvmState) (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    {iSrc iDst iAuth : Nat} (hSrc : iSrc < metas.length) (hDst : iDst < metas.length) (hAuth : iAuth < metas.length) (hNeSD : iSrc ≠ iDst)
    (hndSrc : ((txAccSpecs c metas signers)[iSrc]'(by rw [txAccSpecs_length]; exact hSrc)).isDup = false)
    (hndDst : ((txAccSpecs c metas signers)[iDst]'(by rw [txAccSpecs_length]; exact hDst)).isDup = false)
    (hndAuth : ((txAccSpecs c metas signers)[iAuth]'(by rw [txAccSpecs_length]; exact hAuth)).isDup = false) (hSigAuth : (metas[iAuth]'hAuth).key ∈ signers) {amt : UInt64}
    (hMidSrc : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (c.acctOrEmpty (metas[iSrc]'hSrc).key).data.size x → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMidDst : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) (c.acctOrEmpty (metas[iDst]'hDst).key).data.size x → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMidAuth : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iAuth) (c.acctOrEmpty (metas[iAuth]'hAuth).key).data.size x → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hOwnSrcM : accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) = splTokenProgId) (hOwnDstM : accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) = splTokenProgId)
    (hDLSrcM : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc + ABI.accDataLenOffset) = 165) (hDLDstM : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst + ABI.accDataLenOffset) = 165)
    (hWrtDstM : sMid.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst + ABI.accIsWritableOffset) ≠ 0)
    (hDstNWM : (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64)).toNat + amt.toNat < 2 ^ 64)
    (hDstAmtC : sCpi.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64) = sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64) + amt)
    (hFrCpi : SplCpiFrame sMid sCpi (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst))
    (hFrCpiDel0 : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 72) = 0 →
      readPubkey sMid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 32) = accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iAuth) ∧
      SplCpiFrame sMid sCpi (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) 8)
    (hPostSrc : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (c.acctOrEmpty (metas[iSrc]'hSrc).key).data.size x → sPost.mem x = sCpi.mem x)
    (hPostDst : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) (c.acctOrEmpty (metas[iDst]'hDst).key).data.size x → sPost.mem x = sCpi.mem x) :
    (c.acctOrEmpty (metas[iSrc]'hSrc).key).data.size = 165 ∧ (c.acctOrEmpty (metas[iDst]'hDst).key).data.size = 165 ∧
    SplSlot165 c metas signers sPost (metas[iSrc]'hSrc).key ∧ SplSlot165 c metas signers sPost (metas[iDst]'hDst).key ∧
    (∀ vA, c.accts (metas[iSrc]'hSrc).key = some vA → vA.isInitSplTokenV1 → vA.splOwner = df.vaultPdaKey → vA.splDelegateOpt = 0 → False) ∧
    SplPostAdd c metas signers sPost (metas[iDst]'hDst).key amt := by
  obtain ⟨hSzSrc, hSzDst, _, _, hSPLS, hSPLD, hDstPost⟩ :=
    spl_xfer_common_bundle df c metas signers ix sMid sCpi sPost hB hSrc hDst hNeSD hndSrc hndDst
      hMidSrc hMidDst hOwnSrcM hOwnDstM hDLSrcM hDLDstM hWrtDstM hDstNWM hDstAmtC hFrCpi hPostSrc hPostDst
  let s0 := serializeTx c metas signers ix df.percProgId
  have hIS := serializeTx_slot_info c metas signers ix df.percProgId hB hSrc hndSrc
  have hIA := serializeTx_slot_info c metas signers ix df.percProgId hB hAuth hndAuth
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPDS := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (by have := hIS.2.1; omega)
  refine ⟨hSzSrc, hSzDst, hSPLS, hSPLD, fun vA hvS hvSplS hvOwnS hvDelS => by
    have hOrS : c.acctOrEmpty (metas[iSrc]'hSrc).key = vA := by unfold Chain.acctOrEmpty; rw [hvS]
    have hDelM : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 72) = 0 := by
      rw [readU32_eq_of_mem_agree (s2 := s0) (by rw [ptr_add 72 72 (by have := hIS.2.1; omega)]; have := hIS.2.1; omega)
        (fun x hx => hMidSrc x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 72 72 (by have := hIS.2.1; omega)] at hx; rw [hOrS, hvSplS.2.1]; omega))]
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hSrc hndSrc 72 (by rw [hOrS, hvSplS.2.1]; decide)
      rw [hOrS] at hR; exact hR.trans hvDelS
    have hOwnS0 : readPubkey s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 32) = (metas[iAuth]'hAuth).key :=
      (readPubkey_eq_of_mem_agree (s2 := sMid) (by rw [ptr_add 32 32 (by have := hIS.2.1; omega)]; have := hIS.2.1; omega)
        (fun x hx => (hMidSrc x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 32 32 (by have := hIS.2.1; omega)] at hx; rw [hOrS, hvSplS.2.1]; omega)).symm)).trans
        ((hFrCpiDel0 hDelM).1.trans ((slot_key_eq_of_agree (progId := df.percProgId) hB hAuth hndAuth hMidAuth).trans hIA.2.2.2.1))
    have hR32 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hSrc hndSrc 32 (by rw [hOrS, hvSplS.2.1]; decide)
    rw [hOrS] at hR32; exact hVaultNotSig ((hvOwnS.symm.trans (hR32.symm.trans hOwnS0)) ▸ hSigAuth), hDstPost⟩

private theorem spl_outflow_bundle (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sMid sCpi sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) (h0 : 0 < metas.length)
    {iSrc iDst : Nat} (hSrc : iSrc < metas.length) (hDst : iDst < metas.length) (hNeSD : iSrc ≠ iDst)
    (hndSrc : ((txAccSpecs c metas signers)[iSrc]'(by rw [txAccSpecs_length]; exact hSrc)).isDup = false)
    (hndDst : ((txAccSpecs c metas signers)[iDst]'(by rw [txAccSpecs_length]; exact hDst)).isDup = false) {amt : UInt64} {bump : UInt8}
    (hMidSrc : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (c.acctOrEmpty (metas[iSrc]'hSrc).key).data.size x → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMidDst : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) (c.acctOrEmpty (metas[iDst]'hDst).key).data.size x → sMid.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMidK0 : readPubkey sMid (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) = (metas[0]'h0).key) (hMidCaller : sMid.callerProgramId = pubkeyToBytes df.percProgId)
    (hOwnSrcM : accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) = splTokenProgId) (hOwnDstM : accOwner sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) = splTokenProgId)
    (hDLSrcM : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc + ABI.accDataLenOffset) = 165) (hDLDstM : sMid.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst + ABI.accDataLenOffset) = 165)
    (hWrtSrcM : sMid.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc + ABI.accIsWritableOffset) ≠ 0) (hWrtDstM : sMid.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst + ABI.accIsWritableOffset) ≠ 0)
    (hAuthM : sMid.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc + ABI.accIsSignerOffset) ≠ 0 ∨
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey sMid (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0))) bump) sMid.callerProgramId = pubkeyToBytes (accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc)))
    (hSrcLeM : amt.toNat ≤ (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 64)).toNat)
    (hDstNWM : (sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64)).toNat + amt.toNat < 2 ^ 64)
    (hSrcAmtC : sCpi.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 64) = sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 64) - amt)
    (hDstAmtC : sCpi.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64) = sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) + 64) + amt)
    (hFrCpi : SplCpiFrame sMid sCpi (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst))
    (hFrCpiDel0 : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 72) = 0 →
      readPubkey sMid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 32) = accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) ∧
      SplCpiFrame sMid sCpi (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) 8)
    (hPostSrc : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (c.acctOrEmpty (metas[iSrc]'hSrc).key).data.size x → sPost.mem x = sCpi.mem x)
    (hPostDst : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iDst) (c.acctOrEmpty (metas[iDst]'hDst).key).data.size x → sPost.mem x = sCpi.mem x) :
    (c.acctOrEmpty (metas[iSrc]'hSrc).key).data.size = 165 ∧ (c.acctOrEmpty (metas[iDst]'hDst).key).data.size = 165 ∧
    SplSlot165 c metas signers sPost (metas[iSrc]'hSrc).key ∧ SplSlot165 c metas signers sPost (metas[iDst]'hDst).key ∧
    ((metas[iSrc]'hSrc).key ∈ signers ∨ pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (metas[0]'h0).key bump) (pubkeyToBytes df.percProgId) = pubkeyToBytes (metas[iSrc]'hSrc).key) ∧
    SplPostSub c metas signers sPost (metas[iSrc]'hSrc).key amt ∧ SplPostAdd c metas signers sPost (metas[iDst]'hDst).key amt := by
  obtain ⟨hSzSrc, hSzDst, hSrcOwnAg, hSrcDLAg, hSPLS, hSPLD, hDstPost⟩ :=
    spl_xfer_common_bundle df c metas signers ix sMid sCpi sPost hB hSrc hDst hNeSD hndSrc hndDst
      hMidSrc hMidDst hOwnSrcM hOwnDstM hDLSrcM hDLDstM hWrtDstM hDstNWM hDstAmtC hFrCpi hPostSrc hPostDst
  let s0 := serializeTx c metas signers ix df.percProgId
  have hIS := serializeTx_slot_info c metas signers ix df.percProgId hB hSrc hndSrc
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPDS := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) (by have := hIS.2.1; omega)
  have hWrtSrc : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hMidSrc _ (by unfold inSlotFull inSpanNat; rw [ptr_add ABI.accIsWritableOffset 2 (by have := hIS.2.1; omega)]; omega)]; exact hWrtSrcM
  have hPdaAuth : (metas[iSrc]'hSrc).key ∈ signers ∨ pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (metas[0]'h0).key bump) (pubkeyToBytes df.percProgId) = pubkeyToBytes (metas[iSrc]'hSrc).key := by
    rcases hAuthM with hSig | hPda
    · left; apply hIS.2.2.2.2.2.2.2.1.mp; rwa [← hMidSrc _ (by unfold inSlotFull inSpanNat; rw [ptr_add ABI.accIsSignerOffset 1 (by have := hIS.2.1; omega)]; omega)]
    · right; have hKSrcM : accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) = (metas[iSrc]'hSrc).key :=
        (slot_key_eq_of_agree (progId := df.percProgId) hB hSrc hndSrc hMidSrc).trans hIS.2.2.2.1
      rw [hMidK0, hKSrcM, hMidCaller] at hPda; exact hPda
  refine ⟨hSzSrc, hSzDst, hSPLS, hSPLD, hPdaAuth, fun vA hvS hvSplS hvDelS => by
    have hOrS : c.acctOrEmpty (metas[iSrc]'hSrc).key = vA := by unfold Chain.acctOrEmpty; rw [hvS]
    have hDelM : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 72) = 0 := by
      rw [readU32_eq_of_mem_agree (s2 := s0) (by rw [ptr_add 72 72 (by have := hIS.2.1; omega)]; have := hIS.2.1; omega)
        (fun x hx => hMidSrc x (by unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [ptr_add 72 72 (by have := hIS.2.1; omega)] at hx; rw [hOrS, hvSplS.2.1]; omega))]
      have hR := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hSrc hndSrc 72 (by rw [hOrS, hvSplS.2.1]; decide)
      rw [hOrS] at hR; exact hR.trans hvDelS
    have hR64M : sMid.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 64) = vA.splAmount :=
      slot_readU64_eq_pre hB hSrc hndSrc hvS (by rw [hvSplS.2.1]; decide) fun x _ hInS => hMidSrc x hInS
    have hAmtS : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) iSrc) + 64) = vA.splAmount - amt := by
      rw [slot_readU64_eq (progId := df.percProgId) (s2 := sCpi) hB hSrc hndSrc (by rw [hSzSrc]; decide) fun x _ hInS => hPostSrc x hInS, hSrcAmtC, hR64M]
    obtain ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, hvAmt2⟩ :=
      spl_slot_post_v1 df c metas signers ix sPost hB hSrc hndSrc hWrtSrc hvS hvSplS hvDelS hSrcOwnAg hSrcDLAg
        (fun x hx hNot64 => by
          have hInS := slot_data_in_full (progId := df.percProgId) hB hSrc hndSrc (by rw [hSzSrc]; omega) x hx
          rw [hPostSrc x hInS, (hFrCpiDel0 hDelM).2 x (by unfold inSpanNat at hx; have := hIS.1; omega) hNot64
            (disj_data_span (progId := df.percProgId) hB hSrc hDst hNeSD hndSrc hndDst (by rw [hSzDst]; decide) hInS)
            (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [ptr_add ABI.accLamportsOffset 72 (by have := hIS.2.1; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
            (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hSrc hDst hNeSD hndSrc hndDst (slot_lamports_in_full (progId := df.percProgId) hB hDst hndDst x hin) hInS),
            hMidSrc x hInS]) hAmtS
    have hLe := hSrcLeM; rw [hR64M] at hLe
    exact ⟨vPost, hvPost, hvSpl2, hvM2, hvO2, hvD2, by rw [hvAmt2, u64_sub_toNat_noWrap hLe]; omega⟩, hDstPost⟩

private theorem spl_inflow7_step (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (s1 sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix) (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length) (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false) (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false) (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hSig2Mem : (metas[2]'h2).key ∈ signers) (hTok : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    (hNe35 : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ≠ accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5))
    {amt : UInt64} {dec : UInt8} (hCpi : CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) amt dec (serializeTx c metas signers ix df.percProgId) = .ok () s1)
    (hPost3 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (c.acctOrEmpty (metas[3]'h3).key).data.size x → sPost.mem x = s1.mem x)
    (hPost5 : ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (c.acctOrEmpty (metas[5]'h5).key).data.size x → sPost.mem x = s1.mem x) :
    (c.acctOrEmpty (metas[3]'h3).key).data.size = 165 ∧ (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 ∧ SplSlot165 c metas signers sPost (metas[3]'h3).key ∧ SplSlot165 c metas signers sPost (metas[5]'h5).key ∧
    (∀ vA, c.accts (metas[3]'h3).key = some vA → vA.isInitSplTokenV1 → vA.splOwner = df.vaultPdaKey → vA.splDelegateOpt = 0 → False) ∧ SplPostAdd c metas signers sPost (metas[5]'h5).key amt ∧
    SplCpiFrame (serializeTx c metas signers ix df.percProgId) s1 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) ∧
    (∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty (metas[0]'h0).key).data.size x → s1.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
    (∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty (metas[1]'h1).key).data.size x → s1.mem x = (serializeTx c metas signers ix df.percProgId).mem x) := by
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2; have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5; have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hD35 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h3 h5 (by omega) hnd3 hnd5
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; have hRst := serializeTx_resets_runtime c metas signers ix df.percProgId
  rcases cpi_tokenTransferChecked_ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
      amt dec _ s1 (by rw [hRst.1]; decide) (by rw [hRst.1]; exact Nat.le_refl _) hRst.2.2.1 hTok hNe35
      ⟨hI3.1, by have := hI3.2.1; omega⟩ ⟨hI5.1, by have := hI5.2.1; omega⟩ ⟨hI6.1, by have := hI6.2.1; omega⟩ ⟨hI2.1, by have := hI2.2.1; omega⟩
      (hD35.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hCpi with
    ⟨_, _, _, hOwn3, hOwn5, hDL3, hDL5, _, hWrt5, _, _, _, hDstNoWrap, _, hDstAmt1, hFrCpi, hFrCpiDel0⟩
  obtain ⟨hSz3, hSz5, hSPL3, hSPL5, hSrcNotVault, hDstPost⟩ :=
    spl_inflow_bundle df c metas signers ix _ s1 sPost hVaultNotSig hB h3 h5 h2 (by omega) hnd3 hnd5 hnd2 hSig2Mem
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hOwn3 hOwn5 hDL3 hDL5 hWrt5 hDstNoWrap hDstAmt1 hFrCpi hFrCpiDel0 hPost3 hPost5
  exact ⟨hSz3, hSz5, hSPL3, hSPL5, hSrcNotVault, hDstPost, hFrCpi,
    fun _ hx => cpi_slot_agree (progId := df.percProgId) hB h0 h3 h5 (by omega) (by omega) hnd0 hnd3 hnd5 hSz3 hSz5 hFrCpi hx,
    fun _ hx => cpi_slot_agree (progId := df.percProgId) hB h1 h3 h5 (by omega) (by omega) hnd1 hnd3 hnd5 hSz3 hSz5 hFrCpi hx⟩

private theorem spl_outflow7_step (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (s3 s4 sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix) (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h3 : 3 < metas.length) (h5 : 5 < metas.length) (h6 : 6 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false) (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false) (hnd5 : ((txAccSpecs c metas signers)[5]'(by rw [txAccSpecs_length]; exact h5)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hSpLo : 449 ≤ s3.stackSp.toNat) (hSpHi : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hCpiH : s3.cpiHandler = defaultCpiHandler) (hCaller : s3.callerProgramId = pubkeyToBytes df.percProgId)
    (hTok : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) = splTokenProgId)
    (hNe35 : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ≠ accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5))
    (hS3K0 : ∀ x, inSpanNat (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 32 x → s3.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hS3Ne01 : ∀ {j : Nat} (hj : j < metas.length), j ≠ 0 → j ≠ 1 → ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → s3.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {amt : UInt64} {dec bump : UInt8} (hCpi : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      amt dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump s3 = .ok () s4) (hPostEq : sPost.mem = s4.mem) :
    (c.acctOrEmpty (metas[5]'h5).key).data.size = 165 ∧ (c.acctOrEmpty (metas[3]'h3).key).data.size = 165 ∧ SplSlot165 c metas signers sPost (metas[5]'h5).key ∧ SplSlot165 c metas signers sPost (metas[3]'h3).key ∧
    ((metas[5]'h5).key ∈ signers ∨ pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (metas[0]'h0).key bump) (pubkeyToBytes df.percProgId) = pubkeyToBytes (metas[5]'h5).key) ∧
    SplPostSub c metas signers sPost (metas[5]'h5).key amt ∧ SplPostAdd c metas signers sPost (metas[3]'h3).key amt ∧
    SplCpiFrame s3 sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) ∧
    (∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty (metas[0]'h0).key).data.size x → sPost.mem x = s3.mem x) ∧
    (∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (c.acctOrEmpty (metas[1]'h1).key).data.size x → sPost.mem x = s3.mem x) := by
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0; have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5; have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hD53 := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h5 h3 (by omega) hnd5 hnd3; have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases cpi_tokenTransferCheckedSigned_ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
      amt dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump s3 s4 hSpLo hSpHi hCpiH
      ((slot_key_eq_of_agree (progId := df.percProgId) hB h6 hnd6 (hS3Ne01 h6 (by omega) (by omega) hnd6)).trans hTok)
      (by rw [slot_key_eq_of_agree (progId := df.percProgId) hB h5 hnd5 (hS3Ne01 h5 (by omega) (by omega) hnd5),
              slot_key_eq_of_agree (progId := df.percProgId) hB h3 hnd3 (hS3Ne01 h3 (by omega) (by omega) hnd3)]; exact Ne.symm hNe35)
      ⟨hI5.1, by have := hI5.2.1; omega⟩ ⟨hI3.1, by have := hI3.2.1; omega⟩ ⟨hI6.1, by have := hI6.2.1; omega⟩ ⟨hI5.1, by have := hI5.2.1; omega⟩
      ⟨by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.1; omega, by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.2.1; omega⟩
      (hD53.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hCpi with
    ⟨_, _, _, hOwn5_3, hOwn3_3, hDL5_3, hDL3_3, hWrt5_3, hWrt3_3, hAuth3, _, hSrcLe3, hDstNW3, hSrcAmt4, hDstAmt4, hFrCpi, hFrCpiDel0⟩
  have hK0Eq : readPubkey s3 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) = (metas[0]'h0).key :=
    (readPubkey_eq_of_mem_agree (s2 := serializeTx c metas signers ix df.percProgId) (by rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)]; have := hI0.2.1; omega) hS3K0).trans hI0.2.2.2.1
  obtain ⟨hSz5, hSz3, hSPL5, hSPL3, hPdaAuth, hSrcPost, hDstPost⟩ :=
    spl_outflow_bundle df c metas signers ix s3 s4 sPost hB h0 h5 h3 (by omega) hnd5 hnd3 (hS3Ne01 h5 (by omega) (by omega) hnd5) (hS3Ne01 h3 (by omega) (by omega) hnd3) hK0Eq hCaller
      hOwn5_3 hOwn3_3 hDL5_3 hDL3_3 hWrt5_3 hWrt3_3 hAuth3 hSrcLe3 hDstNW3 hSrcAmt4 hDstAmt4 hFrCpi hFrCpiDel0 (fun _ _ => by rw [hPostEq]) (fun _ _ => by rw [hPostEq])
  exact ⟨hSz5, hSz3, hSPL5, hSPL3, hPdaAuth, hSrcPost, hDstPost, fun x hx h1' h2' h3' h4' => by rw [hPostEq]; exact hFrCpi x hx h1' h2' h3' h4',
    fun _ hx => by rw [hPostEq]; exact cpi_slot_agree (progId := df.percProgId) hB h0 h5 h3 (by omega) (by omega) hnd0 hnd5 hnd3 hSz5 hSz3 hFrCpi hx,
    fun _ hx => by rw [hPostEq]; exact cpi_slot_agree (progId := df.percProgId) hB h1 h5 h3 (by omega) (by omega) hnd1 hnd5 hnd3 hSz5 hSz3 hFrCpi hx⟩

private theorem mkEmptyEventsSummary_splPfl (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    {k0 k1 kA kB : Pubkey} {dPre dPost fPre fPost : ChainAcct} (hB : AgaveTxBounds c metas signers ix) (hMem : DirtyKeys4Mem c metas signers ix df.percProgId sPost k0 k1 kA kB)
    (hdPre : c.accts k0 = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre) (hdPost : (commitTx c metas signers sPost).accts k0 = some dPost) (hdPostLive : isLiveDexAcct df.percProgId dPost)
    (hdBF : ∀ i, DexBirthFrozenOff i → byteArrayRead dPost.data i = byteArrayRead dPre.data i)
    (hfPre : c.accts k1 = some fPre) (hfLive : isLivePflAcct df.percProgId fPre) (hfPost : (commitTx c metas signers sPost).accts k1 = some fPost) (hfPostLive : isLivePflAcct df.percProgId fPost)
    (hfDex : acctPflDex fPost = acctPflDex fPre) (hfOwn : acctPflOwner fPost = acctPflOwner fPre) (hfMC : acctPflMatcherCtx fPost = acctPflMatcherCtx fPre)
    (hSPLA : SplSlot165 c metas signers sPost kA) (hSPLB : SplSlot165 c metas signers sPost kB)
    (hDexCons : ChainDexConserved df c → ChainDexConserved df (commitTx c metas signers sPost))
    (hPflEv : ∀ u, isLivePflAcct df.percProgId fPre → acctPflDex fPre = df.dexKey → acctPflOwner fPre = u →
      ∃ ev : BoundedStepEvent, BoundedEventValid df u k1 c (commitTx c metas signers sPost) signers ev) :
    EmptyEventsGoal df c metas signers sPost := by
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1 ∨ k = kA ∨ k = kB
  have hNoMkt1 : ∀ k a1, DirtyKeys k → c.accts k = some a1 → ¬ isLiveMktAcct df.percProgId a1 := fun _ a1 hd h1 => by
    rcases hd with rfl | rfl | rfl | rfl
    · rw [hdPre] at h1; cases h1; exact isLiveDexAcct_not_mkt hdLive
    · rw [hfPre] at h1; cases h1; exact isLivePflAcct_not_mkt hfLive
    · exact (not_perc_of_splOwner df (hSPLA.1 a1 h1).1).2.1
    · exact (not_perc_of_splOwner df (hSPLB.1 a1 h1).1).2.1
  have hNoMkt2 : ∀ k a2, DirtyKeys k → (commitTx c metas signers sPost).accts k = some a2 → ¬ isLiveMktAcct df.percProgId a2 := fun _ a2 hd h2 => by
    rcases hd with rfl | rfl | rfl | rfl
    · rw [hdPost] at h2; cases h2; exact isLiveDexAcct_not_mkt hdPostLive
    · rw [hfPost] at h2; cases h2; exact isLivePflAcct_not_mkt hfPostLive
    · exact (not_perc_of_splOwner df (hSPLA.2 a2 h2).1).2.1
    · exact (not_perc_of_splOwner df (hSPLB.2 a2 h2).1).2.1
  have hPflEq1 : ∀ {k a1}, DirtyKeys k → c.accts k = some a1 → isLivePflAcct df.percProgId a1 → k = k1 ∧ a1 = fPre := fun {k a1} hd h1 hL1 => by
    rcases hd with rfl | rfl | rfl | rfl
    · rw [hdPre] at h1; cases h1; exact absurd hL1 (isLiveDexAcct_not_pfl hdLive)
    · rw [hfPre] at h1; cases h1; exact ⟨rfl, rfl⟩
    · exact absurd hL1 (not_perc_of_splOwner df (hSPLA.1 a1 h1).1).2.2.1
    · exact absurd hL1 (not_perc_of_splOwner df (hSPLB.1 a1 h1).1).2.2.1
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem hDexCons
    (fun hd a1 a2 h1 h2 hL1 => by
      rcases hd with h | h | h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2; exact ⟨hdPostLive, hdBF⟩
      · rw [h, hfPre] at h1; cases h1; exact absurd hL1 (isLivePflAcct_not_dex hfLive)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPLA.1 a1 (h ▸ h1)).1).1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPLB.1 a1 (h ▸ h1)).1).1)
    (fun _ _ _ hd h1 _ hL1 _ => absurd hL1 (hNoMkt1 _ _ hd h1))
    (fun _ a1 hd h1 hC1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hC1 (isLiveDexAcct_not_closed hdLive)
      · rw [hfPre] at h1; cases h1; exact absurd hC1 (isLivePflAcct_not_closed hfLive)
      · exact absurd hC1 (not_perc_of_splOwner df (hSPLA.1 a1 h1).1).2.2.2
      · exact absurd hC1 (not_perc_of_splOwner df (hSPLB.1 a1 h1).1).2.2.2)
    (fun _ _ hd h1 hL1 _ => by obtain ⟨rfl, rfl⟩ := hPflEq1 hd h1 hL1; exact ⟨fPost, hfPost, hfPostLive, hfOwn, hfDex, hfMC⟩)
    (fun _ _ _ hd _ h2 _ hL2 => absurd hL2 (hNoMkt2 _ _ hd h2)) (fun _ _ _ hd h1 _ _ hL1 _ => absurd hL1 (hNoMkt1 _ _ hd h1))
    (fun _ _ _ hd h1 _ hL1 _ _ _ => absurd hL1 (hNoMkt1 _ _ hd h1)) (fun _ _ _ hd _ h2 _ _ hL2 => absurd hL2 (hNoMkt2 _ _ hd h2))
    (fun _ _ _ hd _ h2 _ _ hL2 => absurd hL2 (hNoMkt2 _ _ hd h2)) (fun _ _ _ hd h1 _ hL1 _ _ _ _ _ => absurd hL1 (hNoMkt1 _ _ hd h1))
    (fun u _ hd ⟨_, h1, hL1, hD1, hO1⟩ => by obtain ⟨rfl, rfl⟩ := hPflEq1 hd h1 hL1; exact hPflEv u hL1 hD1 hO1)
    (fun _ _ hd h1 hL1 => absurd hL1 (hNoMkt1 _ _ hd h1)) (fun _ _ hd _ h2 => hNoMkt2 _ _ hd h2)

private theorem mkEmptyEventsSummary_splMkt (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    {k0 k1 kA kB : Pubkey} {dPre dPost mPre mPost : ChainAcct} (hB : AgaveTxBounds c metas signers ix) (hMem : DirtyKeys4Mem c metas signers ix df.percProgId sPost k0 k1 kA kB)
    (hdPre : c.accts k0 = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre) (hdPost : (commitTx c metas signers sPost).accts k0 = some dPost) (hdPostLive : isLiveDexAcct df.percProgId dPost)
    (hdBF : ∀ i, DexBirthFrozenOff i → byteArrayRead dPost.data i = byteArrayRead dPre.data i)
    (hmPre : c.accts k1 = some mPre) (hmLive : isLiveMktAcct df.percProgId mPre) (hmPost : (commitTx c metas signers sPost).accts k1 = some mPost) (hmPostLive : isLiveMktAcct df.percProgId mPost)
    (hmBF : ∀ i, MktBirthFrozenOff i → byteArrayRead mPost.data i = byteArrayRead mPre.data i)
    (hmFront : acctMktInsFronted mPost = acctMktInsFronted mPre) (hmMaxF : acctMktMaxFrontBps mPost = acctMktMaxFrontBps mPre) (hmDef : acctMktDeficitMode mPost = acctMktDeficitMode mPre)
    (hmOrac : acctMktMarkPrice mPost = acctMktMarkPrice mPre ∧ acctMktKLong mPost = acctMktKLong mPre ∧ acctMktKShort mPost = acctMktKShort mPre)
    (hmNoBk : ChainMktNoBankruptcyNoAdl df.percProgId mPre → ChainMktNoBankruptcyNoAdl df.percProgId mPost)
    (hmAdl : ChainMktAdlProRataInv df.percProgId mPre → ChainMktAdlProRataInv df.percProgId mPost)
    (hmVal : (MktValueEvent.zero k1).valid mPre mPost) (hmInsLaw : MktInsStepLaw df.percProgId signers mPre mPost)
    (hSPLA : SplSlot165 c metas signers sPost kA) (hSPLB : SplSlot165 c metas signers sPost kB)
    (hDexCons : ChainDexConserved df c → ChainDexConserved df (commitTx c metas signers sPost)) :
    EmptyEventsGoal df c metas signers sPost := by
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1 ∨ k = kA ∨ k = kB
  have hNoPfl1 : ∀ k a1, DirtyKeys k → c.accts k = some a1 → ¬ isLivePflAcct df.percProgId a1 := fun _ a1 hd h1 => by
    rcases hd with rfl | rfl | rfl | rfl
    · rw [hdPre] at h1; cases h1; exact isLiveDexAcct_not_pfl hdLive
    · rw [hmPre] at h1; cases h1; exact isLiveMktAcct_not_pfl hmLive
    · exact (not_perc_of_splOwner df (hSPLA.1 a1 h1).1).2.2.1
    · exact (not_perc_of_splOwner df (hSPLB.1 a1 h1).1).2.2.1
  have hMktEq1 : ∀ {k a1}, DirtyKeys k → c.accts k = some a1 → isLiveMktAcct df.percProgId a1 → k = k1 ∧ a1 = mPre := fun {k a1} hd h1 hL1 => by
    rcases hd with rfl | rfl | rfl | rfl
    · rw [hdPre] at h1; cases h1; exact absurd hL1 (isLiveDexAcct_not_mkt hdLive)
    · rw [hmPre] at h1; cases h1; exact ⟨rfl, rfl⟩
    · exact absurd hL1 (not_perc_of_splOwner df (hSPLA.1 a1 h1).1).2.1
    · exact absurd hL1 (not_perc_of_splOwner df (hSPLB.1 a1 h1).1).2.1
  have hMktEq2 : ∀ {k a1 a2}, DirtyKeys k → c.accts k = some a1 → (commitTx c metas signers sPost).accts k = some a2 → isLiveMktAcct df.percProgId a2 → k = k1 ∧ a1 = mPre ∧ a2 = mPost := fun {k a1 a2} hd h1 h2 hL2 => by
    rcases hd with rfl | rfl | rfl | rfl
    · rw [hdPost] at h2; cases h2; exact absurd hL2 (isLiveDexAcct_not_mkt hdPostLive)
    · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
    · exact absurd hL2 (not_perc_of_splOwner df (hSPLA.2 a2 h2).1).2.1
    · exact absurd hL2 (not_perc_of_splOwner df (hSPLB.2 a2 h2).1).2.1
  exact mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem hDexCons
    (fun hd a1 a2 h1 h2 hL1 => by
      rcases hd with h | h | h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2; exact ⟨hdPostLive, hdBF⟩
      · rw [h, hmPre] at h1; cases h1; exact absurd hL1 (isLiveMktAcct_not_dex hmLive)
      · exact absurd hL1 (not_perc_of_splOwner df (hSPLA.1 a1 (h ▸ h1)).1).1
      · exact absurd hL1 (not_perc_of_splOwner df (hSPLB.1 a1 (h ▸ h1)).1).1)
    (fun _ _ _ hd h1 h2 hL1 _ i hi => by obtain ⟨rfl, rfl⟩ := hMktEq1 hd h1 hL1; rw [hmPost] at h2; cases h2; exact hmBF i hi)
    (fun _ a1 hd h1 hC1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hC1 (isLiveDexAcct_not_closed hdLive)
      · rw [hmPre] at h1; cases h1; exact absurd hC1 (isLiveMktAcct_not_closed hmLive)
      · exact absurd hC1 (not_perc_of_splOwner df (hSPLA.1 a1 h1).1).2.2.2
      · exact absurd hC1 (not_perc_of_splOwner df (hSPLB.1 a1 h1).1).2.2.2)
    (fun _ _ hd h1 hL1 _ => absurd hL1 (hNoPfl1 _ _ hd h1))
    (fun _ _ _ hd h1 h2 hMF1 hL2 => by obtain ⟨rfl, rfl, rfl⟩ := hMktEq2 hd h1 h2 hL2; rw [hmMaxF, hmFront]; exact hMF1 hmLive)
    (fun _ _ _ hd h1 h2 _ hL1 _ => by obtain ⟨rfl, rfl⟩ := hMktEq1 hd h1 hL1; rw [hmPost] at h2; cases h2; exact hmInsLaw hmLive hmPostLive)
    (fun _ _ _ hd h1 h2 hL1 _ _ _ => by obtain ⟨rfl, rfl⟩ := hMktEq1 hd h1 hL1; rw [hmPost] at h2; cases h2; exact oracleClamp_of_unchanged_fields hmOrac.1 hmOrac.2.1 hmOrac.2.2)
    (fun _ _ _ hd h1 h2 hNB1 _ hL2 => by obtain ⟨rfl, rfl, rfl⟩ := hMktEq2 hd h1 h2 hL2; exact hmNoBk hNB1 hmPostLive)
    (fun _ _ _ hd h1 h2 _ hAdl1 hL2 => by obtain ⟨rfl, rfl, rfl⟩ := hMktEq2 hd h1 h2 hL2; exact hmAdl hAdl1 hmPostLive)
    (fun _ _ _ hd h1 h2 hL1 _ _ _ _ _ => by obtain ⟨rfl, rfl⟩ := hMktEq1 hd h1 hL1; rw [hmPost] at h2; cases h2; exact hmVal)
    (fun _ _ hd ⟨_, h1, hL1, _, _⟩ => absurd hL1 (hNoPfl1 _ _ hd h1))
    (fun _ _ hd h1 hL1 => by obtain ⟨rfl, rfl⟩ := hMktEq1 hd h1 hL1; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ hD0 => hmDef.trans hD0⟩)
    (fun _ a2 hd hNone h2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at hNone; cases hNone
      · rw [hmPre] at hNone; cases hNone
      · exact (not_perc_of_splOwner df (hSPLA.2 a2 h2).1).2.1
      · exact (not_perc_of_splOwner df (hSPLB.2 a2 h2).1).2.1)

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
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hParse, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hParse
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  obtain ⟨h0, h1, h2, h3, h5, h6⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have ⟨_, k⟩ := bind_require_ok k
  rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, hSig2, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt0, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hDexEq, k⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, hNe35, k⟩
  have k := bind_loadU64_ok k; have ⟨hAmtPosB, k⟩ := bind_require_ok k; have k := bind_loadU8_ok k
  let amt := s0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1)
  have hAmtPos : 0 < amt.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB)
  rcases (bind_ok_iff ..).mp k with ⟨_, s1, hCpi, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s2, hAdd1, k⟩
  rcases (bind_ok_iff ..).mp k with ⟨_, s3, hAdd2, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s4, hAdd3, k⟩
  have k := bind_loadU64_ok k; have k := bind_loadU64_ok k
  have ⟨hLogMem, _⟩ := log64_spec _ _ _ _ _ s4 sPost k
  obtain ⟨dPre, hdPre, hdLive, hSpan0, _, _, _⟩ := Spec.requireDexAcct_ok rfl hB h0 hnd0 hChk0
  obtain ⟨fPre, hfPre, hfLive, _, hSpan1, _, _, _⟩ := Spec.requirePflAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hDexEq
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hW0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWrt0).1
  have hW1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWrt1).1
  have hSig2Mem : (metas[2]'h2).key ∈ signers := hI2.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff ..).mp hSig2).1
  have hVM' := (prog_checkDexVaultAndMint_ok_iff ..).mp hVM
  have ⟨hAdd1NW, _, hAdd1R, _, hAdd1F⟩ := DoStep.memLoadAddStoreU64_ok ((SpanValid.off_noWrap hSpan0 (by decide) (by decide))).2.1 hAdd1
  have ⟨hAdd2NW, _, hAdd2R, _, hAdd2F⟩ := DoStep.memLoadAddStoreU64_ok ((SpanValid.off_noWrap hSpan0 (by decide) (by decide))).2.1 hAdd2
  have ⟨hAdd3NW, _, hAdd3R, _, hAdd3F⟩ := DoStep.memLoadAddStoreU64_ok ((SpanValid.off_noWrap hSpan1 (by decide) (by decide))).2.1 hAdd3
  have hPostOut01 : ∀ x, ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) 8 x → sPost.mem x = s1.mem x :=
    fun x h1' h2' h3' => by rw [hLogMem, hAdd3F x h3', hAdd2F x h2', hAdd1F x h1']
  obtain ⟨hSz3, hSz5, hSPL3, hSPL5, hSrcNotVault, hDstPost, hFrCpi, hS1Ag0, hS1Ag1⟩ :=
    spl_inflow7_step df c metas signers ix s1 sPost hVaultNotSig hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6 hSig2Mem hVM'.2.2.2.1 ((prog_requireKeyNe_ok_iff ..).mp hNe35).1 hCpi
      (fun x hIn3 => hPostOut01 x (disj_data_span (progId := df.percProgId) hB h3 h0 (by omega) hnd3 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn3)
        (disj_data_span (progId := df.percProgId) hB h3 h0 (by omega) hnd3 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn3)
        (disj_data_span (progId := df.percProgId) hB h3 h1 (by omega) hnd3 hnd1 (by rw [hOr1, hfLive.2.1]; decide) hIn3))
      (fun x hIn5 => hPostOut01 x (disj_data_span (progId := df.percProgId) hB h5 h0 (by omega) hnd5 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn5)
        (disj_data_span (progId := df.percProgId) hB h5 h0 (by omega) hnd5 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn5)
        (disj_data_span (progId := df.percProgId) hB h5 h1 (by omega) hnd5 hnd1 (by rw [hOr1, hfLive.2.1]; decide) hIn5))
  have hMem := dirtyKeys4_mem_of_01_cpi (progId := df.percProgId) hB h0 h1 h3 h5 hnd0 hnd1 hnd3 hnd5 hSz3 hSz5
    (fun x _ hn0 hn1 => hPostOut01 x (fun hin => hn0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin))
      (fun hin => hn0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin))
      (fun hin => hn1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfLive.2.1]; decide) x hin))) hFrCpi
  have hOldV : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x _ hIn0 => hS1Ag0 x hIn0
  have hOldC : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hAdd1F x (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx), hS1Ag0 x hIn0]
  have hOldI : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hPostOut01 x (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)
        (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)
        (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hfLive.2.1]; decide) hIn0), hS1Ag0 x hIn0]
  have hOldCap : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) = acctPflCapital fPre :=
    slot_readU64_eq_pre hB h1 hnd1 hfPre (by rw [hfLive.2.1]; decide) fun x _ hIn1 => by
      rw [hAdd2F x (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn1),
          hAdd1F x (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn1), hS1Ag1 x hIn1]
  have hPostV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre + amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s2) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hLogMem, hAdd3F x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hfLive.2.1]; decide) hIn0),
          hAdd2F x (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)], hAdd1R, hOldV]
  have hPostC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre + amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s3) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) fun x _ hIn0 => by
      rw [hLogMem, hAdd3F x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hfLive.2.1]; decide) hIn0)], hAdd2R, hOldC]
  have hPostCap : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) = acctPflCapital fPre + amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s4) hB h1 hnd1 (by rw [hOr1, hfLive.2.1]; decide) fun _ _ _ => by rw [hLogMem], hAdd3R, hOldCap]
  obtain ⟨dPost, hdPost, hdPostLive, hdBF, hQM, hVP, hDPV, hDPC, hDPI, hDPR, hDPF⟩ :=
    dex_mut_4b_post df c metas signers ix sPost hB h0 hnd0 hW0 hdPre hdLive
      (fun x _ hIn0 hOut88 => by
        rw [hPostOut01 x (fun hin => hOut88 (dex_span_in_4b hSpan0.2 (by decide) (by decide) hin))
          (fun hin => hOut88 (dex_span_in_4b hSpan0.2 (by decide) (by decide) hin))
          (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hfLive.2.1]; decide) (by rw [hOr0]; exact hIn0))]
        exact hS1Ag0 x (by rw [hOr0]; exact hIn0)) hPostV hPostC hOldI
  obtain ⟨fPost, hfPost, hfPostLive, hfDex, hfOwn2, hfMC, hfLock, hfLegs, hfCap⟩ :=
    pfl_cap_mut_post df c metas signers ix sPost hB h1 hnd1 hW1 hfPre hfLive
      (fun x _ hIn1 hOutCap => by
        rw [hPostOut01 x (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr1]; exact hIn1))
          (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr1]; exact hIn1)) hOutCap]
        exact hS1Ag1 x (by rw [hOr1]; exact hIn1)) hPostCap
  have hdVltKey := dex_slot_vaultPda_eq hB h0 h5 hnd0 hnd5 hdPre hdLive.2.1 hVM'.2.2.2.2.2.1.symm
  have hVPostNat : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat + amt.toNat := by rw [hDPV, u64_add_toNat_noWrap (by rw [← hOldV]; exact hAdd1NW)]
  have hCPostNat : (acctDexTotalCapital dPost).toNat = (acctDexTotalCapital dPre).toNat + amt.toNat := by rw [hDPC, u64_add_toNat_noWrap (by rw [← hOldC]; exact hAdd2NW)]
  have hCapPostNat : (acctPflCapital fPost).toNat = (acctPflCapital fPre).toNat + amt.toNat := by rw [hfCap, u64_add_toNat_noWrap (by rw [← hOldCap]; exact hAdd3NW)]
  exact mkEmptyEventsSummary_splPfl df c metas signers ix sPost hB hMem
    hdPre hdLive hdPost hdPostLive hdBF hfPre hfLive hfPost hfPostLive hfDex hfOwn2 hfMC hSPL3 hSPL5
    (dexConserved_of_inflow4 df c metas signers ix sPost hB hMem hdPre hdLive hdPost hdPostLive hQM hVP hdVltKey hVPostNat
      (by unfold acctDexFourBuckets; rw [hCPostNat, hDPI, hDPR, hDPF]; omega) hfPre (isLivePflAcct_not_dex hfLive) hfLive.1 hSPL3.1 hSPL5.1 hSrcNotVault hDstPost)
    (fun _ hL1 hD1 hO1 => ⟨.deposit amt.toNat, hAmtPos, fPre, fPost, hfPre, hfPost, hL1, hfPostLive, hfDex.trans hD1, hfOwn2.trans hO1, hCapPostNat, hfLock, hfLegs⟩)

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
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hParse, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hParse
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  obtain ⟨h0, h1, h2, h3, h5, h6⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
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
  have ⟨hAmtPosB, k⟩ := bind_require_ok (bind_loadU64_ok k)
  let amt := s0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1)
  have hAmtPos : 0 < amt.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB)
  rcases (bind_ok_iff ..).mp k with ⟨curSlot, sClk, hClk, k⟩
  have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
  have hClkStep := getClockSlot_step curSlot s0 sClk ⟨by rw [hSp0]; decide, by rw [hSp0]; exact Nat.le_refl _⟩ hClk
  have hClkMeta := getClockSlot_meta hClk
  rcases (bind_ok_iff ..).mp k with ⟨nAccs, sNA, hNA, k⟩; have hsNA : sNA = sClk := PureM.numAccounts _ _ _ _ hNA; subst sNA
  rcases do_if_val_jp_ok k with ⟨_, sTS, hTS, k⟩
  have hsTS : sTS = sClk := by by_cases hgt : (if nAccs > 7 then nAccs - 7 else 0) > 0 <;> simp only [hgt, ↓reduceIte] at hTS; exact PureM.nextCursor _ _ _ _ hTS; exact ((pure_ok_iff ..).mp hTS).2
  subst sTS
  have hStHiGe : 800 ≤ STACK_MEM_HI.toNat := by decide
  rcases (bind_ok_iff ..).mp k with ⟨fc, _, hAl, k⟩
  rw [stackAlloc_ok_iff, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide] at hAl; rcases hAl with ⟨hfcEq, rfl⟩
  have hfcNat : fc.toNat = sClk.stackSp.toNat - 40 := by rw [hfcEq]; exact u64_sub_toNat_noWrap (by have := hClkStep.2.2.1; rw [hSp0] at this; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hfcHi : fc.toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hClkStep.2.2.2; rw [hSp0] at this; omega
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  rcases (bind_ok_iff ..).mp k with ⟨_, sFC1, hfc1, k⟩; rw [storeU64_ok_iff] at hfc1; rcases (bind_ok_iff ..).mp k with ⟨_, sFC2, hfc2, k⟩; rw [storeU64_ok_iff] at hfc2
  rcases (bind_ok_iff ..).mp k with ⟨_, sFC3, hfc3, k⟩; rw [storeU64_ok_iff] at hfc3; rcases (bind_ok_iff ..).mp k with ⟨_, sFC4, hfc4, k⟩; rw [storeU64_ok_iff] at hfc4
  rcases (bind_ok_iff ..).mp k with ⟨_, sFC5, hfc5, k⟩; rw [storeU64_ok_iff] at hfc5
  have hFCMeta : sFC5.stackSp = fc ∧ sFC5.cpiHandler = defaultCpiHandler ∧ sFC5.callerProgramId = s0.callerProgramId :=
    ⟨by rw [hfc5, hfc4, hfc3, hfc2, hfc1]; rfl, by rw [hfc5, hfc4, hfc3, hfc2, hfc1]; exact hClkMeta.1, by rw [hfc5, hfc4, hfc3, hfc2, hfc1]; exact hClkMeta.2⟩
  have hFCAcc : AccMemUnchanged s0 sFC5 := fun x hx => by
    have hxO : x.toNat < fc.toNat ∨ fc.toNat + 40 ≤ x.toNat := Or.inr (by omega)
    rw [w64_mem_out_off x hfc5 (by omega) (by decide) hxO, w64_mem_out_off x hfc4 (by omega) (by decide) hxO, w64_mem_out_off x hfc3 (by omega) (by decide) hxO,
        w64_mem_out_off x hfc2 (by omega) (by decide) hxO, w64_mem_out_off x hfc1 (by omega) (by decide) hxO]; exact hClkStep.2.1 x hx
  rcases (bind_ok_iff ..).mp k with ⟨_, sFresh, hFresh, k⟩
  have hFreshRoom : StackRoom sFC5 ((MAX_LEGS - 0).toNat * 24) :=
    ⟨by rw [hFCMeta.1]; have := hClkStep.2.2.1; rw [hSp0] at this; have : (MAX_LEGS - 0).toNat * 24 = 192 := (by decide); omega, by rw [hFCMeta.1]; omega⟩
  have ⟨hFreshAcc, hFreshSt⟩ := kernel_checkAllLegsFreshLoop_spec _ fc curSlot 0 true sFC5 sFresh hFreshRoom hFresh
  have hFreshMeta := checkAllLegsFreshLoop_true_meta _ fc curSlot 0 sFC5 sFresh hFresh
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAbvFresh : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sFresh.mem x = s0.mem x := fun x hx => (hFCAcc.trans hFreshAcc) x (by omega)
  rcases (bind_ok_iff ..).mp (bind_loadU64_ok k) with ⟨remFree, sSub, hSub, k⟩; rw [checkedSub64_ok_iff] at hSub; rcases hSub with ⟨hAmtLeCap, hRemEq, _, hsSub⟩; subst sSub
  rcases (bind_ok_iff ..).mp (bind_loadU64_ok k) with ⟨_, sTC, hTC, k⟩; rw [checkedAdd64_ok_iff] at hTC; rcases hTC with ⟨_, _, _, hsTC⟩; subst sTC
  have k := bind_loadU64_ok k; have ⟨_, k⟩ := bind_require_ok k
  rcases (bind_ok_iff ..).mp k with ⟨_, s1, hSt1, k⟩; rw [storeU64_ok_iff] at hSt1
  rcases (bind_ok_iff ..).mp k with ⟨_, s2, hSub2, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s3, hSub3, k⟩
  have k := bind_loadU8_ok k; have k := bind_loadU8_ok k
  rcases (bind_ok_iff ..).mp k with ⟨_, s4, hCpi, k⟩
  have k := bind_loadU64_ok k; have ⟨hLogMem, _⟩ := log64_spec _ _ _ _ _ s4 sPost k
  obtain ⟨dPre, hdPre, hdLive, hSpan0, _, _, _⟩ := Spec.requireDexAcct_ok rfl hB h0 hnd0 hChk0
  obtain ⟨fPre, hfPre, hfLive, _, hSpan1, _, _, _⟩ := Spec.requirePflAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hDexEq
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0; have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1; have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hW0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWrt0).1
  have hW1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWrt1).1
  have hSig2Mem : (metas[2]'h2).key ∈ signers := hI2.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff ..).mp hSig2).1
  have hVM' := (prog_checkDexVaultAndMint_ok_iff ..).mp hVM
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hPD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have ⟨hSub2Le, hs2Eq, hSub2R, _, hSub2F⟩ := DoStep.memLoadSubStoreU64_ok ((SpanValid.off_noWrap hSpan0 (by decide) (by decide))).2.1 hSub2
  have ⟨hSub3Le, hs3Eq, hSub3R, _, hSub3F⟩ := DoStep.memLoadSubStoreU64_ok ((SpanValid.off_noWrap hSpan0 (by decide) (by decide))).2.1 hSub3
  have hS3Out01 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x → s3.mem x = s0.mem x := fun x hx h1' h2' h3' => by
    rw [hSub3F x h3', hSub2F x h2', hSt1, mem_writeU64_outside_span _ _ x _ (by rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega) h1']; exact hAbvFresh x hx
  have hS3Meta : s3.stackSp = sFresh.stackSp ∧ s3.cpiHandler = defaultCpiHandler ∧ s3.callerProgramId = pubkeyToBytes df.percProgId :=
    ⟨by rw [hs3Eq, hs2Eq, hSt1]; rfl, by rw [hs3Eq, hs2Eq, hSt1]; exact hFreshMeta.1.trans hFCMeta.2.1, by rw [hs3Eq, hs2Eq, hSt1]; exact hFreshMeta.2.trans hFCMeta.2.2⟩
  obtain ⟨hSz5, hSz3, hSPL5, hSPL3, hPdaAuth, hSrcPost, hDstPost, hFrCpi, hPostAg0, hPostAg1⟩ :=
    spl_outflow7_step df c metas signers ix s3 s4 sPost hB h0 h1 h3 h5 h6 hnd0 hnd1 hnd3 hnd5 hnd6
      (by rw [hS3Meta.1]; have := hFreshSt.1; have := hClkStep.2.2.1; rw [hFCMeta.1, hfcNat, hSp0] at *; have : (MAX_LEGS - 0).toNat * 24 = 192 := (by decide); omega)
      (by rw [hS3Meta.1]; have := hFreshSt.2; rw [hFCMeta.1] at this; omega) hS3Meta.2.1 hS3Meta.2.2 hVM'.2.2.2.1 ((prog_requireKeyNe_ok_iff ..).mp hNe35).1
      (fun x hx => hS3Out01 x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; have := hI0.1; omega)
        (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hfLive.2.1]; decide) (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalCapital 96 (by have := hI0.2.1; omega)] at hin; omega)
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; omega))
      (fun hj hj0 hj1 hndj _ hxj => hS3Out01 _ (by unfold inSlotFull inSpanNat at hxj; have := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj).1; omega)
        (disj_data_span (progId := df.percProgId) hB hj h1 hj1 hndj hnd1 (by rw [hOr1, hfLive.2.1]; decide) hxj)
        (disj_data_span (progId := df.percProgId) hB hj h0 hj0 hndj hnd0 (by rw [hOr0, hdLive.2.1]; decide) hxj)
        (disj_data_span (progId := df.percProgId) hB hj h0 hj0 hndj hnd0 (by rw [hOr0, hdLive.2.1]; decide) hxj)) hCpi hLogMem
  have hMem := dirtyKeys4_mem_of_cpi_01 (progId := df.percProgId) hB h0 h1 h3 h5 hnd0 hnd1 hnd3 hnd5 hSz3 hSz5 hFrCpi
    (fun x hx hn0 hn1 => hS3Out01 x hx (fun hin => hn1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfLive.2.1]; decide) x hin))
      (fun hin => hn0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin))
      (fun hin => hn0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin)))
  have hOldCap : sFresh.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) = acctPflCapital fPre :=
    slot_readU64_eq_pre hB h1 hnd1 hfPre (by rw [hfLive.2.1]; decide) fun x _ hIn1 => hAbvFresh x (by unfold inSlotFull inSpanNat at hIn1; have := hI1.1; omega)
  have hOldC : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x _ hIn0 => by
      rw [hSt1, mem_writeU64_outside_span _ _ x _ (by rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
        (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hfLive.2.1]; decide) hIn0)]
      exact hAbvFresh x (by unfold inSlotFull inSpanNat at hIn0; have := hI0.1; omega)
  have hOldV : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hSub2F x (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx),
          hSt1, mem_writeU64_outside_span _ _ x _ (by rw [ptr_add PflOff.capital 88 (by have := hI1.2.1; omega)]; have := hI1.2.1; omega)
            (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hfLive.2.1]; decide) hIn0)]
      exact hAbvFresh x (by unfold inSlotFull inSpanNat at hIn0; have := hI0.1; omega)
  have hOldI : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hPostAg0 x hIn0]; exact hS3Out01 x (by unfold inSlotFull inSpanNat at hIn0; have := hI0.1; omega)
        (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hfLive.2.1]; decide) hIn0)
        (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)
        (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)
  have hPostV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre - amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s3) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) fun x _ hIn0 => hPostAg0 x hIn0, hSub3R, hOldV]
  have hPostC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre - amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s2) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hPostAg0 x hIn0, hSub3F x (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)], hSub2R, hOldC]
  have hPostCap : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + PflOff.capital) = acctPflCapital fPre - amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s1) hB h1 hnd1 (by rw [hOr1, hfLive.2.1]; decide) fun x _ hIn1 => by
      rw [hPostAg1 x hIn1, hSub3F x (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn1),
          hSub2F x (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn1)], hSt1, SvmState.readU64_writeU64_same, hRemEq, hOldCap]
  obtain ⟨dPost, hdPost, hdPostLive, hdBF, hQM, hVP, hDPV, hDPC, hDPI, hDPR, hDPF⟩ :=
    dex_mut_4b_post df c metas signers ix sPost hB h0 hnd0 hW0 hdPre hdLive
      (fun x hx hIn0 hOut88 => by
        rw [hPostAg0 x (by rw [hOr0]; exact hIn0)]
        exact hS3Out01 x hx (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hfLive.2.1]; decide) (by rw [hOr0]; exact hIn0))
          (fun hin => hOut88 (dex_span_in_4b hSpan0.2 (by decide) (by decide) hin))
          (fun hin => hOut88 (dex_span_in_4b hSpan0.2 (by decide) (by decide) hin))) hPostV hPostC hOldI
  obtain ⟨fPost, hfPost, hfPostLive, hfDex, hfOwn2, hfMC, hfLock, hfLegs, hfCap⟩ :=
    pfl_cap_mut_post df c metas signers ix sPost hB h1 hnd1 hW1 hfPre hfLive
      (fun x hx hIn1 hOutCap => by
        rw [hPostAg1 x (by rw [hOr1]; exact hIn1)]
        exact hS3Out01 x hx hOutCap (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr1]; exact hIn1))
          (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr1]; exact hIn1))) hPostCap
  have hdVltKey := dex_slot_vaultPda_eq hB h0 h5 hnd0 hnd5 hdPre hdLive.2.1 hVM'.2.2.2.2.2.1.symm
  have hfOwnKey : acctPflOwner fPre = (metas[2]'h2).key := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 56 (by rw [hOr1, hfLive.2.1]; decide)
    rw [hOr1] at hR; exact hR.symm.trans (((prog_requireKeyEq_ok_iff ..).mp hOwnEq).1.symm.trans hI2.2.2.2.1)
  have hVPostNat : (acctDexVaultBalance dPost).toNat + amt.toNat = (acctDexVaultBalance dPre).toNat := by
    rw [hDPV, u64_sub_toNat_noWrap (by rw [← hOldV]; exact hSub3Le)]; exact Nat.sub_add_cancel (by rw [← hOldV]; exact hSub3Le)
  have hCPostNat : (acctDexTotalCapital dPost).toNat + amt.toNat = (acctDexTotalCapital dPre).toNat := by
    rw [hDPC, u64_sub_toNat_noWrap (by rw [← hOldC]; exact hSub2Le)]; exact Nat.sub_add_cancel (by rw [← hOldC]; exact hSub2Le)
  have hCapPostNat : (acctPflCapital fPost).toNat + amt.toNat = (acctPflCapital fPre).toNat := by
    rw [hfCap, u64_sub_toNat_noWrap (by rw [← hOldCap]; exact hAmtLeCap)]; exact Nat.sub_add_cancel (by rw [← hOldCap]; exact hAmtLeCap)
  exact mkEmptyEventsSummary_splPfl df c metas signers ix sPost hB hMem
    hdPre hdLive hdPost hdPostLive hdBF hfPre hfLive hfPost hfPostLive hfDex hfOwn2 hfMC hSPL3 hSPL5
    (dexConserved_of_outflow4 df tcb c metas signers ix sPost hVaultNotSig hB hMem
      hdPre hdLive hdPost hdPostLive hQM hVP hdVltKey hVPostNat (by unfold acctDexFourBuckets; rw [hDPI, hDPR, hDPF]; omega) hPdaAuth
      hfPre (isLivePflAcct_not_dex hfLive) hfLive.1 hSPL3.1 hSPL5.1 hSrcPost hDstPost)
    (fun _ hL1 hD1 hO1 => ⟨.withdraw amt.toNat, by rw [← hO1, hfOwnKey]; exact hSig2Mem, hAmtPos,
      fPre, fPost, hfPre, hfPost, hL1, hfPostLive, hfDex.trans hD1, hfOwn2.trans hO1, hCapPostNat, hfLock, hfLegs⟩)

/-! #### 4.3 Op 8 (`DepositInsurance`) — Compiled `ChainStepSummary` (7-Account Core) -/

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
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hParse, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hParse
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  obtain ⟨h0, h1, h2, h3, h5, h6⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have ⟨_, k⟩ := bind_require_ok k
  rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, hSig2, k⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt0, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩; rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩; rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩; rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hDexEq, k⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩; rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, hNe35, k⟩
  have k := bind_loadU8_ok k; have ⟨_, k⟩ := bind_require_ok k; have k := bind_loadU64_ok k; have ⟨_, k⟩ := bind_require_ok k; have k := bind_loadU8_ok k
  let amt := s0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1)
  rcases (bind_ok_iff ..).mp k with ⟨_, s1, hCpi, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s2, hAdd1, k⟩
  rcases (bind_ok_iff ..).mp k with ⟨_, s3, hAdd2, hAdd3⟩
  obtain ⟨dPre, hdPre, hdLive, hSpan0, _, _, _⟩ := Spec.requireDexAcct_ok rfl hB h0 hnd0 hChk0
  obtain ⟨mPre, hmPre, hmLive, _, hSpan1, _, _, _⟩ := Spec.requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hDexEq
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hW0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWrt0).1
  have hW1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWrt1).1
  have hSig2Mem : (metas[2]'h2).key ∈ signers := hI2.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff ..).mp hSig2).1
  have hVM' := (prog_checkDexVaultAndMint_ok_iff ..).mp hVM
  have ⟨hAdd1NW, _, hAdd1R, _, hAdd1F⟩ := DoStep.memLoadAddStoreU64_ok ((SpanValid.off_noWrap hSpan1 (by decide) (by decide))).2.1 hAdd1
  have ⟨hAdd2NW, _, hAdd2R, _, hAdd2F⟩ := DoStep.memLoadAddStoreU64_ok ((SpanValid.off_noWrap hSpan0 (by decide) (by decide))).2.1 hAdd2
  have ⟨hAdd3NW, _, hAdd3R, _, hAdd3F⟩ := DoStep.memLoadAddStoreU64_ok ((SpanValid.off_noWrap hSpan0 (by decide) (by decide))).2.1 hAdd3
  have hPostOut01 : ∀ x, ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x → sPost.mem x = s1.mem x :=
    fun x h1' h2' h3' => by rw [hAdd3F x h3', hAdd2F x h2', hAdd1F x h1']
  obtain ⟨hSz3, hSz5, hSPL3, hSPL5, hSrcNotVault, hDstPost, hFrCpi, hS1Ag0, hS1Ag1⟩ :=
    spl_inflow7_step df c metas signers ix s1 sPost hVaultNotSig hB h0 h1 h2 h3 h5 h6 hnd0 hnd1 hnd2 hnd3 hnd5 hnd6 hSig2Mem hVM'.2.2.2.1 ((prog_requireKeyNe_ok_iff ..).mp hNe35).1 hCpi
      (fun x hIn3 => hPostOut01 x (disj_data_span (progId := df.percProgId) hB h3 h1 (by omega) hnd3 hnd1 (by rw [hOr1, hmLive.2.1]; decide) hIn3)
        (disj_data_span (progId := df.percProgId) hB h3 h0 (by omega) hnd3 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn3)
        (disj_data_span (progId := df.percProgId) hB h3 h0 (by omega) hnd3 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn3))
      (fun x hIn5 => hPostOut01 x (disj_data_span (progId := df.percProgId) hB h5 h1 (by omega) hnd5 hnd1 (by rw [hOr1, hmLive.2.1]; decide) hIn5)
        (disj_data_span (progId := df.percProgId) hB h5 h0 (by omega) hnd5 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn5)
        (disj_data_span (progId := df.percProgId) hB h5 h0 (by omega) hnd5 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn5))
  have hMem := dirtyKeys4_mem_of_01_cpi (progId := df.percProgId) hB h0 h1 h3 h5 hnd0 hnd1 hnd3 hnd5 hSz3 hSz5
    (fun x _ hn0 hn1 => hPostOut01 x (fun hin => hn1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmLive.2.1]; decide) x hin))
      (fun hin => hn0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin))
      (fun hin => hn0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin))) hFrCpi
  have hOldMIns : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre :=
    slot_readU64_eq_pre hB h1 hnd1 hmPre (by rw [hmLive.2.1]; decide) fun x _ hIn1 => hS1Ag1 x hIn1
  have hOldI : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x _ hIn0 => by
      rw [hAdd1F x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hmLive.2.1]; decide) hIn0), hS1Ag0 x hIn0]
  have hOldV : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hAdd2F x (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx),
          hAdd1F x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hmLive.2.1]; decide) hIn0), hS1Ag0 x hIn0]
  have hOldC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hPostOut01 x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hmLive.2.1]; decide) hIn0)
        (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)
        (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx), hS1Ag0 x hIn0]
  have hPostMIns : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre + amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s2) hB h1 hnd1 (by rw [hOr1, hmLive.2.1]; decide) fun x _ hIn1 => by
      rw [hAdd3F x (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn1),
          hAdd2F x (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn1)], hAdd1R, hOldMIns]
  have hPostI : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre + amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s3) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) fun x hx _ => by
      rw [hAdd3F x (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)], hAdd2R, hOldI]
  have hPostV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre + amt := by rw [hAdd3R, hOldV]
  obtain ⟨dPost, hdPost, hdPostLive, hdBF, hQM, hVP, hDPV, hDPC, hDPI, hDPR, hDPF⟩ :=
    dex_mut_4b_post df c metas signers ix sPost hB h0 hnd0 hW0 hdPre hdLive
      (fun x _ hIn0 hOut88 => by
        rw [hPostOut01 x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hmLive.2.1]; decide) (by rw [hOr0]; exact hIn0))
          (fun hin => hOut88 (dex_span_in_4b hSpan0.2 (by decide) (by decide) hin))
          (fun hin => hOut88 (dex_span_in_4b hSpan0.2 (by decide) (by decide) hin))]
        exact hS1Ag0 x (by rw [hOr0]; exact hIn0)) hPostV hOldC hPostI
  obtain ⟨mPost, hmPost, hmPostLive, hmBF, hmIns, hmFront, hmMaxF, hmDef, hmOrac, hmNoBk, hmAdl, hmVal⟩ :=
    mkt_ins_mut_post df c metas signers ix sPost hB h1 hnd1 hW1 hmPre hmLive
      (fun x _ hIn1 hOutIns => by
        rw [hPostOut01 x hOutIns (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr1]; exact hIn1))
          (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr1]; exact hIn1))]
        exact hS1Ag1 x (by rw [hOr1]; exact hIn1)) hPostMIns
  have hdVltKey := dex_slot_vaultPda_eq hB h0 h5 hnd0 hnd5 hdPre hdLive.2.1 hVM'.2.2.2.2.2.1.symm
  have hVPostNat : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat + amt.toNat := by rw [hDPV, u64_add_toNat_noWrap (by rw [← hOldV]; exact hAdd3NW)]
  have hIPostNat : (acctDexTotalInsurance dPost).toNat = (acctDexTotalInsurance dPre).toNat + amt.toNat := by rw [hDPI, u64_add_toNat_noWrap (by rw [← hOldI]; exact hAdd2NW)]
  have hMInsPostNat : (acctMktInsurance mPost).toNat = (acctMktInsurance mPre).toNat + amt.toNat := by rw [hmIns, u64_add_toNat_noWrap (by rw [← hOldMIns]; exact hAdd1NW)]
  exact mkEmptyEventsSummary_splMkt df c metas signers ix sPost hB hMem
    hdPre hdLive hdPost hdPostLive hdBF hmPre hmLive hmPost hmPostLive hmBF hmFront hmMaxF hmDef hmOrac hmNoBk hmAdl hmVal
    (Spec.mktInsStepLaw_of_deposit (by omega) (by rw [hmFront]; exact Nat.le_refl _)) hSPL3 hSPL5
    (dexConserved_of_inflow4 df c metas signers ix sPost hB hMem hdPre hdLive hdPost hdPostLive hQM hVP hdVltKey hVPostNat
      (by unfold acctDexFourBuckets; rw [hDPC, hIPostNat, hDPR, hDPF]; omega) hmPre (isLiveMktAcct_not_dex hmLive) hmLive.1 hSPL3.1 hSPL5.1 hSrcNotVault hDstPost)

/-! #### 4.4 Op 9 (`WithdrawInsurance`) — Compiled `ChainStepSummary` (7-Account Core) -/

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
  rcases (bind_ok_iff ..).mp hCall with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hParse, k⟩
  obtain ⟨rfl, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩ := hv.parseStrict7_ok hParse
  have hMLen : 7 ≤ metas.length := by rw [txAccSpecs_length] at hLen7; exact hLen7
  obtain ⟨h0, h1, h2, h3, h5, h6⟩ : 0 < metas.length ∧ 1 < metas.length ∧ 2 < metas.length ∧ 3 < metas.length ∧ 5 < metas.length ∧ 6 < metas.length := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have ⟨_, k⟩ := bind_require_ok k
  rcases bind_pureM_ok (pureM_prog_requireSigner _) k with ⟨_, hSig2, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt0, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, hWrt1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) k with ⟨_, _, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk0, k⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) k with ⟨_, hChk1, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hDexEq, k⟩
  have k := bind_loadU8_ok k; have ⟨_, k⟩ := bind_require_ok k
  rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) k with ⟨isZ, hPubZ, k⟩; have ⟨hNotZ, k⟩ := bind_require_ok k
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) k with ⟨_, hAuthEq, k⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) k with ⟨_, hVM, k⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) k with ⟨_, hNe35, k⟩
  have k := bind_loadU64_ok k; have ⟨_, k⟩ := bind_require_ok k; have k := bind_loadU64_ok k; have ⟨_, k⟩ := bind_require_ok k
  let amt := s0.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1)
  rcases (bind_ok_iff ..).mp k with ⟨_, s1, hSub1, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s2, hSub2, k⟩; rcases (bind_ok_iff ..).mp k with ⟨_, s3, hSub3, k⟩
  have k := bind_loadU8_ok k; have hCpi := bind_loadU8_ok k
  obtain ⟨dPre, hdPre, hdLive, hSpan0, _, _, _⟩ := Spec.requireDexAcct_ok rfl hB h0 hnd0 hChk0
  obtain ⟨mPre, hmPre, hmLive, _, hSpan1, _, _, _⟩ := Spec.requireMktAcct_ok rfl hB h0 h1 hnd0 hnd1 hChk1 hDexEq
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0; have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hW0 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff ..).mp hWrt0).1
  have hW1 := metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff ..).mp hWrt1).1
  have hSig2Mem : (metas[2]'h2).key ∈ signers := hI2.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff ..).mp hSig2).1
  have hVM' := (prog_checkDexVaultAndMint_ok_iff ..).mp hVM
  have hPD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := hI0.2.1; omega)
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have ⟨hSub1Le, hs1Eq, hSub1R, _, hSub1F⟩ := DoStep.memLoadSubStoreU64_ok ((SpanValid.off_noWrap hSpan1 (by decide) (by decide))).2.1 hSub1
  have ⟨hSub2Le, hs2Eq, hSub2R, _, hSub2F⟩ := DoStep.memLoadSubStoreU64_ok ((SpanValid.off_noWrap hSpan0 (by decide) (by decide))).2.1 hSub2
  have ⟨hSub3Le, hs3Eq, hSub3R, _, hSub3F⟩ := DoStep.memLoadSubStoreU64_ok ((SpanValid.off_noWrap hSpan0 (by decide) (by decide))).2.1 hSub3
  have hS3Out01 : ∀ x, ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) 8 x → s3.mem x = s0.mem x :=
    fun x h1' h2' h3' => by rw [hSub3F x h3', hSub2F x h2', hSub1F x h1']
  have hRst := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hS3Meta : s3.stackSp = STACK_MEM_HI ∧ s3.cpiHandler = defaultCpiHandler ∧ s3.callerProgramId = pubkeyToBytes df.percProgId :=
    ⟨by rw [hs3Eq, hs2Eq, hs1Eq]; exact hRst.1, by rw [hs3Eq, hs2Eq, hs1Eq]; exact hRst.2.2.1, by rw [hs3Eq, hs2Eq, hs1Eq]; exact hRst.2.2.2.2⟩
  obtain ⟨hSz5, hSz3, hSPL5, hSPL3, hPdaAuth, hSrcPost, hDstPost, hFrCpi, hPostAg0, hPostAg1⟩ :=
    spl_outflow7_step df c metas signers ix s3 sPost sPost hB h0 h1 h3 h5 h6 hnd0 hnd1 hnd3 hnd5 hnd6
      (by rw [hS3Meta.1]; decide) (by rw [hS3Meta.1]; exact Nat.le_refl _) hS3Meta.2.1 hS3Meta.2.2 hVM'.2.2.2.1 ((prog_requireKeyNe_ok_iff ..).mp hNe35).1
      (fun x hx => hS3Out01 x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hmLive.2.1]; decide) (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; unfold inSlotFull inSpanNat; omega))
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.totalInsurance 104 (by have := hI0.2.1; omega)] at hin; omega)
        (fun hin => by unfold inSpanNat at hx; unfold inSpan at hin; rw [keyPtr_toNat_of_lt (by have := hI0.2.1; omega)] at hx; rw [ptr_add DexOff.vaultBalance 88 (by have := hI0.2.1; omega)] at hin; omega))
      (fun hj hj0 hj1 hndj _ hxj => hS3Out01 _ (disj_data_span (progId := df.percProgId) hB hj h1 hj1 hndj hnd1 (by rw [hOr1, hmLive.2.1]; decide) hxj)
        (disj_data_span (progId := df.percProgId) hB hj h0 hj0 hndj hnd0 (by rw [hOr0, hdLive.2.1]; decide) hxj)
        (disj_data_span (progId := df.percProgId) hB hj h0 hj0 hndj hnd0 (by rw [hOr0, hdLive.2.1]; decide) hxj)) hCpi rfl
  have hMem := dirtyKeys4_mem_of_cpi_01 (progId := df.percProgId) hB h0 h1 h3 h5 hnd0 hnd1 hnd3 hnd5 hSz3 hSz5 hFrCpi
    (fun x _ hn0 hn1 => hS3Out01 x (fun hin => hn1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmLive.2.1]; decide) x hin))
      (fun hin => hn0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin))
      (fun hin => hn0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x hin)))
  have hOldMIns : s0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre :=
    slot_readU64_eq_pre hB h1 hnd1 hmPre (by rw [hmLive.2.1]; decide) fun _ _ _ => rfl
  have hOldI : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x _ hIn0 =>
      hSub1F x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hmLive.2.1]; decide) hIn0)
  have hOldV : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hSub2F x (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx),
          hSub1F x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hmLive.2.1]; decide) hIn0)]
  have hOldC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalCapital) = acctDexTotalCapital dPre :=
    slot_readU64_eq_pre hB h0 hnd0 hdPre (by rw [hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hPostAg0 x hIn0]; exact hS3Out01 x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hmLive.2.1]; decide) hIn0)
        (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)
        (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)
  have hPostV : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre - amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s3) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) fun x _ hIn0 => hPostAg0 x hIn0, hSub3R, hOldV]
  have hPostI : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre - amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s2) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) fun x hx hIn0 => by
      rw [hPostAg0 x hIn0, hSub3F x (same_slot_disj (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr0, hdLive.2.1]; decide) (by decide) hx)], hSub2R, hOldI]
  have hPostMIns : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insurance) = acctMktInsurance mPre - amt := by
    rw [slot_readU64_eq (progId := df.percProgId) (s2 := s1) hB h1 hnd1 (by rw [hOr1, hmLive.2.1]; decide) fun x _ hIn1 => by
      rw [hPostAg1 x hIn1, hSub3F x (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn1),
          hSub2F x (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) hIn1)], hSub1R, hOldMIns]
  obtain ⟨dPost, hdPost, hdPostLive, hdBF, hQM, hVP, hDPV, hDPC, hDPI, hDPR, hDPF⟩ :=
    dex_mut_4b_post df c metas signers ix sPost hB h0 hnd0 hW0 hdPre hdLive
      (fun x _ hIn0 hOut88 => by
        rw [hPostAg0 x (by rw [hOr0]; exact hIn0)]
        exact hS3Out01 x (disj_data_span (progId := df.percProgId) hB h0 h1 (by omega) hnd0 hnd1 (by rw [hOr1, hmLive.2.1]; decide) (by rw [hOr0]; exact hIn0))
          (fun hin => hOut88 (dex_span_in_4b hSpan0.2 (by decide) (by decide) hin))
          (fun hin => hOut88 (dex_span_in_4b hSpan0.2 (by decide) (by decide) hin))) hPostV hOldC hPostI
  obtain ⟨mPost, hmPost, hmPostLive, hmBF, hmIns, hmFront, hmMaxF, hmDef, hmOrac, hmNoBk, hmAdl, hmVal⟩ :=
    mkt_ins_mut_post df c metas signers ix sPost hB h1 hnd1 hW1 hmPre hmLive
      (fun x _ hIn1 hOutIns => by
        rw [hPostAg1 x (by rw [hOr1]; exact hIn1)]
        exact hS3Out01 x hOutIns (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr1]; exact hIn1))
          (disj_data_span (progId := df.percProgId) hB h1 h0 (by omega) hnd1 hnd0 (by rw [hOr0, hdLive.2.1]; decide) (by rw [hOr1]; exact hIn1))) hPostMIns
  have hdVltKey := dex_slot_vaultPda_eq hB h0 h5 hnd0 hnd5 hdPre hdLive.2.1 hVM'.2.2.2.2.2.1.symm
  have hInsAuthRd : readPubkey s0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.insuranceAuth) = acctMktInsuranceAuth mPre := by
    have hR := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1 MktOff.insuranceAuth.toNat (by rw [hOr1, hmLive.2.1]; decide)
    rw [hOr1, show UInt64.ofNat MktOff.insuranceAuth.toNat = MktOff.insuranceAuth from rfl] at hR; exact hR
  have hAuthNZ : acctMktInsuranceAuth mPre ≠ Pubkey.zero := by
    have hIsZ := ((prog_pubkeyIsZero_ok_iff ..).mp hPubZ).1
    rw [hIsZ, Bool.not_eq_true', decide_eq_false_iff_not, hInsAuthRd] at hNotZ; exact hNotZ
  have hAuthSig : acctMktInsuranceAuth mPre ∈ signers := by
    have hEq := ((prog_requireKeyEq_ok_iff ..).mp hAuthEq).1; rw [hInsAuthRd] at hEq; exact (hEq.symm.trans hI2.2.2.2.1) ▸ hSig2Mem
  have hVPostNat : (acctDexVaultBalance dPost).toNat + amt.toNat = (acctDexVaultBalance dPre).toNat := by
    rw [hDPV, u64_sub_toNat_noWrap (by rw [← hOldV]; exact hSub3Le)]; exact Nat.sub_add_cancel (by rw [← hOldV]; exact hSub3Le)
  have hIPostNat : (acctDexTotalInsurance dPost).toNat + amt.toNat = (acctDexTotalInsurance dPre).toNat := by
    rw [hDPI, u64_sub_toNat_noWrap (by rw [← hOldI]; exact hSub2Le)]; exact Nat.sub_add_cancel (by rw [← hOldI]; exact hSub2Le)
  have hMInsLe : (acctMktInsurance mPost).toNat ≤ (acctMktInsurance mPre).toNat := by
    rw [hmIns, u64_sub_toNat_noWrap (by rw [← hOldMIns]; exact hSub1Le)]; exact Nat.sub_le _ _
  exact mkEmptyEventsSummary_splMkt df c metas signers ix sPost hB hMem
    hdPre hdLive hdPost hdPostLive hdBF hmPre hmLive hmPost hmPostLive hmBF hmFront hmMaxF hmDef hmOrac hmNoBk hmAdl hmVal
    (Spec.mktInsStepLaw_of_withdraw hAuthNZ hAuthSig hmFront hMInsLe) hSPL3 hSPL5
    (dexConserved_of_outflow4 df tcb c metas signers ix sPost hVaultNotSig hB hMem
      hdPre hdLive hdPost hdPostLive hQM hVP hdVltKey hVPostNat (by unfold acctDexFourBuckets; rw [hDPC, hDPR, hDPF]; omega) hPdaAuth
      hmPre (isLiveMktAcct_not_dex hmLive) hmLive.1 hSPL3.1 hSPL5.1 hSrcPost hDstPost)

end Percolator.Verify.HandlerFramesA
