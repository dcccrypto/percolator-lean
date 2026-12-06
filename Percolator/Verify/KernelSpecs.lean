/-
  Percolator.Verify.KernelSpecs
  Unified `WritesWithin` / `MemStackOr` + accounting/math specifications for ALL 12 shared
  kernel helpers in `Percolator.Program` directly over `SvmState` using `LeanSVM.Verify`:
    1.  `kernel_writeOffShortfall_spec`      (I3 Pure ADL, deficitMode latch)
    2.  `kernel_creditMarketFromLoser_spec`  (senior `insFronted → I_m` repay + `R_m` credit)
    3.  `kernel_settleFirewallLoss_spec`     (P1 firewall inequality + P4 value identity + 4-bucket + fronting)
    4.  `kernel_realizeFrontedPnl_spec` & `kernel_realizeWinnerPnl_spec` (U7 escrow + bounded fronting + P4 + 4-bucket)
    5.  `kernel_creditTradeFee_spec`         (100% trade fees to rewards + 4-bucket conservation)
    6.  `kernel_sweepResolvedDust_spec`      (S2 dust, `insFronted` write-off & orphanIns routing + 4-bucket)
    7.  `kernel_syncLegMargins_spec` & `kernel_freeLegIfEmpty_spec` (zero-sum lockedMm rebalance)
    8.  `kernel_settleAndRefreshLeg_spec`    (unified P1 + P4 + 4-bucket + other-7-legs frozen)
    9.  `kernel_applyExecSpread_spec` & `kernel_validateMatcherLeg_spec` (zero-sum + M1–M3 clamp)
    10. `kernel_tradeCore_core_spec` & `kernel_tradeNettedCore_core_spec` (4-bucket + S1(a) + ADL + P4)
    11. `kernel_checkFundingCfg_spec` & `kernel_computeBuiltInFunding_spec` (S2 feeBudget + cap)
    12. `kernel_checkAllLegsFreshLoop_spec`  (AccMemUnchanged + U9 zero-market-read fast path)

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings,
  0 `UserSecurity.*` references.
-/
import Percolator.Verify.Spec

namespace Percolator.Verify.KernelSpecs

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec

/-! ===========================================================================
    SECTION 1: GEOMETRY, STACK-BUDGET, WRITE-FOOTPRINT & MATH PRIMITIVE SPECS
    =========================================================================== -/

/-- Valid account-memory span `[base, base + len)` strictly above stack memory without wrap. -/
def SpanValid (base len : Ptr) : Prop :=
  STACK_MEM_HI.toNat ≤ base.toNat ∧ base.toNat + len.toNat < 2 ^ 64

abbrev DexPtrValid (dData : Ptr) : Prop := SpanValid dData DexOff.size
abbrev MktPtrValid (mData : Ptr) : Prop := SpanValid mData MktOff.size
abbrev PflPtrValid (fData : Ptr) : Prop := SpanValid fData PflOff.size

export LeanSVM.Verify.MathSpecs (
  StackRoom StackStep StackRoom.mono StackStep.refl StackStep.trans StackStep.room_after StackStep.of_mulDiv)

/-- Region combining stack memory `[0, STACK_MEM_HI)` with an account-memory footprint `R`. -/
def MemStackOr (R : UInt64 → Prop) : UInt64 → Prop :=
  fun x => x.toNat < STACK_MEM_HI.toNat ∨ R x

/-- Account memory (`≥ STACK_MEM_HI`) is byte-for-byte unchanged. -/
def AccMemUnchanged (s s' : SvmState) : Prop :=
  memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)

theorem stackStep_mono {s1 s2 : SvmState} {k1 k2 : Nat}
    (h : StackStep s1 s2 k1) (hle : k1 ≤ k2) : StackStep s1 s2 k2 :=
  ⟨by have := h.1; omega, h.2⟩

theorem AccMemUnchanged.refl (s : SvmState) : AccMemUnchanged s s :=
  memEqOutside_refl s.mem _

theorem AccMemUnchanged.trans {s1 s2 s3 : SvmState}
    (h12 : AccMemUnchanged s1 s2) (h23 : AccMemUnchanged s2 s3) : AccMemUnchanged s1 s3 :=
  memEqOutside_trans h23 h12

theorem AccMemUnchanged.to_memStackOr {s s' : SvmState} {R : UInt64 → Prop}
    (h : AccMemUnchanged s s') : memEqOutside s'.mem s.mem (MemStackOr R) :=
  DoStep.memEqOutside_union_left h

theorem SpanValid.off_noWrap {base len off : Ptr} {w : Nat}
    (hv : SpanValid base len) (hfit : off.toNat + w ≤ len.toNat) (hw : 0 < w) :
    (base + off).toNat = base.toNat + off.toNat ∧
    (base + off).toNat + w ≤ 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ (base + off).toNat := by
  have h1 : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap (by have := hv.2; omega)
  exact ⟨h1, by have := hv.2; omega, by have := hv.1; omega⟩

theorem SpanValid.inSpan_sub {base len off w x : UInt64}
    (hv : SpanValid base len) (hfit : off.toNat + w.toNat ≤ len.toNat)
    (hx : inSpan (base + off) w x) : inSpan base len x := by
  by_cases hw : w.toNat = 0
  · unfold inSpan at hx; omega
  · exact DoStep.inSpan_offset_sub_nat (by have := hv.2; omega) hfit hx

theorem SpanValid.memEqOutside_readU8 {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 1 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ¬ R (base + off)) :
    s'.readU8 (base + off) = s.readU8 (base + off) :=
  DoStep.readU8_eq_of_mem_eq_outside hOut fun h =>
    h.elim (fun hlt => by have := (hv.off_noWrap hfit (by decide)).2.2; omega) hDisj

theorem SpanValid.memEqOutside_readU16 {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 2 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (base + off) 2 x → ¬ R x) :
    s'.readU16 (base + off) = s.readU16 (base + off) :=
  have ⟨_, hNW, hSt⟩ := hv.off_noWrap hfit (by decide)
  DoStep.readU16_eq_of_mem_eq_outside hNW hOut fun x hx h =>
    h.elim (fun hlt => by unfold inSpan at hx; omega) (hDisj x hx)

theorem SpanValid.memEqOutside_readU64 {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 8 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (base + off) 8 x → ¬ R x) :
    s'.readU64 (base + off) = s.readU64 (base + off) :=
  have ⟨_, hNW, hSt⟩ := hv.off_noWrap hfit (by decide)
  DoStep.readU64_eq_of_mem_eq_outside hNW hOut fun x hx h =>
    h.elim (fun hlt => by unfold inSpan at hx; omega) (hDisj x hx)

theorem SpanValid.memEqOutside_readPubkey {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 32 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (base + off) 32 x → ¬ R x) :
    readPubkey s' (base + off) = readPubkey s (base + off) :=
  have ⟨_, hNW, hSt⟩ := hv.off_noWrap hfit (by decide)
  DoStep.readPubkey_eq_of_mem_eq_outside hNW hOut fun x hx h =>
    h.elim (fun hlt => by unfold inSpan at hx; omega) (hDisj x hx)

theorem memEqOutside_readU64_disj_span {s s' : SvmState} {R : UInt64 → Prop}
    {b1 l1 base len off : UInt64}
    (hv : SpanValid base len) (hfit : off.toNat + 8 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hSub : ∀ x, R x → inSpan b1 l1 x)
    (hDisj : spansDisjoint b1 l1 base len) :
    s'.readU64 (base + off) = s.readU64 (base + off) :=
  hv.memEqOutside_readU64 hfit hOut fun x hx hr =>
    not_inSpan_of_spansDisjoint hDisj (hv.inSpan_sub hfit hx) (hSub x hr)

theorem memEqOutside_readU8_disj_span {s s' : SvmState} {R : UInt64 → Prop}
    {b1 l1 base len off : UInt64}
    (hv : SpanValid base len) (hfit : off.toNat + 1 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hSub : ∀ x, R x → inSpan b1 l1 x)
    (hDisj : spansDisjoint b1 l1 base len) :
    s'.readU8 (base + off) = s.readU8 (base + off) :=
  hv.memEqOutside_readU8 hfit hOut fun hr =>
    not_inSpan_of_spansDisjoint hDisj
      (hv.inSpan_sub (w := 1) hfit ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)
      (hSub _ hr)

theorem spanValid_field_disj {base len off1 w1 off2 w2 x : UInt64}
    (hv : SpanValid base len)
    (h1 : off1.toNat + w1.toNat ≤ len.toNat) (h2 : off2.toNat + w2.toNat ≤ len.toNat)
    (hd : FieldSpan.disjoint ⟨off1, w1⟩ ⟨off2, w2⟩ = true)
    (hx : inSpan (base + off1) w1 x) : ¬ inSpan (base + off2) w2 x := by
  have hsd := FieldSpan.disjoint_sound (f1 := ⟨off1, w1⟩) (f2 := ⟨off2, w2⟩) (base := base) hd
    (by dsimp only; have := hv.2; omega) (by dsimp only; have := hv.2; omega)
  exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hsd) hx

theorem spanValid_disj_other_acct {b1 l1 o1 w1 b2 l2 o2 w2 x : UInt64}
    (hv1 : SpanValid b1 l1) (hv2 : SpanValid b2 l2)
    (h1 : o1.toNat + w1.toNat ≤ l1.toNat) (h2 : o2.toNat + w2.toNat ≤ l2.toNat)
    (hd : spansDisjoint b1 l1 b2 l2)
    (hx : inSpan (b1 + o1) w1 x) : ¬ inSpan (b2 + o2) w2 x := fun hx2 =>
  not_inSpan_of_spansDisjoint hd (hv2.inSpan_sub h2 hx2) (hv1.inSpan_sub h1 hx)

/-! #### 1.1 Portfolio Leg Pointer Geometry (`legPtrAt`) -/

theorem legPtrAt_toNat {fData slotIdx : UInt64}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) :
    (Program.legPtrAt fData slotIdx).toNat = fData.toNat + 144 + slotIdx.toNat * 104 := by
  unfold Program.legPtrAt
  have hHdr : PflOff.headerSize.toNat = 144 := rfl
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hSz  : PflOff.size.toNat = 976 := rfl
  have hMul : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
    rw [UInt64.toNat_mul, hStr, Nat.mod_eq_of_lt (by omega)]
  have hA1 : (fData + PflOff.headerSize).toNat = fData.toNat + 144 := by
    rw [u64_add_toNat_noWrap (by have := hf.2; omega), hHdr]
  rw [u64_add_toNat_noWrap (by rw [hA1, hMul]; have := hf.2; omega), hA1, hMul]

theorem legPtrAt_spanValid {fData slotIdx : UInt64}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) :
    SpanValid (Program.legPtrAt fData slotIdx) PflOff.legStride := by
  have hLp := legPtrAt_toNat hf hIdx
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hSz  : PflOff.size.toNat = 976 := rfl
  exact ⟨by have := hf.1; omega, by have := hf.2; omega⟩

theorem legPtrAt_inSpan_pfl {fData slotIdx x : UInt64}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hx : inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x) :
    inSpan fData PflOff.size x := by
  have hLp := legPtrAt_toNat hf hIdx
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hSz  : PflOff.size.toNat = 976 := rfl
  unfold inSpan at hx ⊢; omega

theorem legPtrAt_disj_hdr {fData slotIdx : UInt64}
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8) :
    spansDisjoint fData PflOff.headerSize (Program.legPtrAt fData slotIdx) PflOff.legStride := by
  have hLp := legPtrAt_toNat hf hIdx
  have hHdr : PflOff.headerSize.toNat = 144 := rfl
  left; omega

theorem legPtrAt_disj_other {fData i j : UInt64}
    (hf : PflPtrValid fData) (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j) :
    spansDisjoint (Program.legPtrAt fData i) PflOff.legStride
                  (Program.legPtrAt fData j) PflOff.legStride := by
  have hLi := legPtrAt_toNat hf hi
  have hLj := legPtrAt_toNat hf hj
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hneN : i.toNat ≠ j.toNat := fun h => hne (UInt64.toNat_inj.mp h)
  unfold spansDisjoint
  by_cases hlt : i.toNat < j.toNat
  · left; omega
  · right; omega

/-! #### 1.2 Exact `mulHi64`, `mulDiv64Sat`, `mulDiv64CeilSat`, `deriveAdlU64`, `haircutPayoutU64` -/

private theorem u64_and_ff32 (x : UInt64) : (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % 2 ^ 32 := by
  have hEq : x &&& (0xFFFFFFFF : UInt64) = UInt64.ofNat (x.toNat % 2 ^ 32) := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hMask : ((0xFFFFFFFF : UInt64).toBitVec.getLsbD i) = decide (i < 32) := by
      have hm : (0xFFFFFFFF : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
      rw [hm, BitVec.getLsbD_ofNat]
      by_cases h32 : i < 32
      · simp only [h32, decide_true, hi]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt : 2 ^ i ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
        have hpos2 : 1 ≤ 2 ^ (32 - i) := Nat.pow_pos (by decide)
        have hdiv : (2 ^ 32 - 1) / 2 ^ i = 2 ^ (32 - i) - 1 := by
          have hdec : 2 ^ 32 - 1 = 2 ^ i * (2 ^ (32 - i) - 1) + (2 ^ i - 1) := by
            have hp : 2 ^ i * 2 ^ (32 - i) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, hp]; omega
          rw [hdec, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [hdiv]
        have heven : 2 ∣ 2 ^ (32 - i) := by
          have : 2 ^ (32 - i) = 2 * 2 ^ (32 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
          rw [this]; exact Nat.dvd_mul_right 2 _
        rcases heven with ⟨q, hq⟩
        have : (2 ^ (32 - i) - 1) % 2 = 1 := by rw [hq]; omega
        simp [this]
      · simp only [h32, decide_false, hi]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hge : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        have hdiv : (2 ^ 32 - 1) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hMask]
    change (x.toBitVec.getLsbD i && decide (i < 32)) = (BitVec.ofNat 64 (x.toNat % 2 ^ 32)).getLsbD i
    rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
    by_cases h32 : i < 32
    · simp only [hi, h32, decide_true, Bool.and_true, Bool.true_and]
      rfl
    · simp [hi, h32]
  rw [hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem u64_shr32 (x : UInt64) : (x >>> (32 : UInt64)).toNat = x.toNat / 2 ^ 32 := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [UInt64.toNat_shiftRight, h32]
  change x.toNat >>> 32 = x.toNat / 2 ^ 32
  exact Nat.shiftRight_eq_div_pow x.toNat 32

/-- Exact pure-`Nat` semantics of `Program.mulHi64`: `(mulHi64 a b).toNat = (a * b) / 2^64`. -/
theorem mulHi64_toNat (a b : UInt64) :
    (Program.mulHi64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold Program.mulHi64; dsimp only
  let aLo := a &&& (0xFFFFFFFF : UInt64)
  let aHi := a >>> (32 : UInt64)
  let bLo := b &&& (0xFFFFFFFF : UInt64)
  let bHi := b >>> (32 : UInt64)
  let p0 := aLo * bLo; let p1 := aLo * bHi; let p2 := aHi * bLo; let p3 := aHi * bHi
  let mid := (p0 >>> 32) + (p1 &&& 0xFFFFFFFF) + (p2 &&& 0xFFFFFFFF)
  change (p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)).toNat = (a.toNat * b.toNat) / 2 ^ 64
  have haLo : aLo.toNat = a.toNat % 2 ^ 32 := u64_and_ff32 a
  have haHi : aHi.toNat = a.toNat / 2 ^ 32 := u64_shr32 a
  have hbLo : bLo.toNat = b.toNat % 2 ^ 32 := u64_and_ff32 b
  have hbHi : bHi.toNat = b.toNat / 2 ^ 32 := u64_shr32 b
  have haLoLt : aLo.toNat < 2 ^ 32 := by rw [haLo]; exact Nat.mod_lt _ (by decide)
  have hbLoLt : bLo.toNat < 2 ^ 32 := by rw [hbLo]; exact Nat.mod_lt _ (by decide)
  have haHiLt : aHi.toNat < 2 ^ 32 := by rw [haHi]; have := a.toNat_lt; omega
  have hbHiLt : bHi.toNat < 2 ^ 32 := by rw [hbHi]; have := b.toNat_lt; omega
  have haEq : a.toNat = aHi.toNat * 2 ^ 32 + aLo.toNat := by
    rw [haHi, haLo, Nat.mul_comm]; exact (Nat.div_add_mod a.toNat (2 ^ 32)).symm
  have hbEq : b.toNat = bHi.toNat * 2 ^ 32 + bLo.toNat := by
    rw [hbHi, hbLo, Nat.mul_comm]; exact (Nat.div_add_mod b.toNat (2 ^ 32)).symm
  have hProdLt : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y < 2 ^ 64 := fun x y hx hy => by
    calc x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 64 := by decide
  have hp0 : p0.toNat = aLo.toNat * bLo.toNat := by
    change (aLo * bLo).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haLoLt hbLoLt)]
  have hp1 : p1.toNat = aLo.toNat * bHi.toNat := by
    change (aLo * bHi).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haLoLt hbHiLt)]
  have hp2 : p2.toNat = aHi.toNat * bLo.toNat := by
    change (aHi * bLo).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haHiLt hbLoLt)]
  have hp3 : p3.toNat = aHi.toNat * bHi.toNat := by
    change (aHi * bHi).toNat = _; rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (hProdLt _ _ haHiLt hbHiLt)]
  have hMidLt1 : (p0 >>> 32).toNat + (p1 &&& 0xFFFFFFFF).toNat < 2 ^ 64 := by
    rw [u64_shr32, u64_and_ff32]; have := p0.toNat_lt; have := Nat.mod_lt p1.toNat (by decide : 0 < 2 ^ 32); omega
  have hMidLt2 : ((p0 >>> 32) + (p1 &&& 0xFFFFFFFF)).toNat + (p2 &&& 0xFFFFFFFF).toNat < 2 ^ 64 := by
    rw [u64_add_toNat_noWrap hMidLt1, u64_shr32, u64_and_ff32, u64_and_ff32]
    have := p0.toNat_lt; have := Nat.mod_lt p1.toNat (by decide : 0 < 2 ^ 32)
    have := Nat.mod_lt p2.toNat (by decide : 0 < 2 ^ 32); omega
  have hMidEq : mid.toNat =
      p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32 := by
    change ((p0 >>> 32) + (p1 &&& 0xFFFFFFFF) + (p2 &&& 0xFFFFFFFF)).toNat = _
    rw [u64_add_toNat_noWrap hMidLt2, u64_add_toNat_noWrap hMidLt1, u64_shr32, u64_and_ff32, u64_and_ff32]
  have hFull : a.toNat * b.toNat =
      (p3.toNat + p1.toNat / 2 ^ 32 + p2.toNat / 2 ^ 32 +
        (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) / 2 ^ 32) * 2 ^ 64 +
      ((p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) % 2 ^ 32 * 2 ^ 32 + p0.toNat % 2 ^ 32) := by
    have hP0d := Nat.div_add_mod p0.toNat (2 ^ 32)
    have hP1d := Nat.div_add_mod p1.toNat (2 ^ 32)
    have hP2d := Nat.div_add_mod p2.toNat (2 ^ 32)
    let M := p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32
    have hMd := Nat.div_add_mod M (2 ^ 32)
    have hAB : a.toNat * b.toNat = p3.toNat * 2 ^ 64 + (p1.toNat + p2.toNat) * 2 ^ 32 + p0.toNat := by
      rw [haEq, hbEq, hp0, hp1, hp2, hp3]
      have h64 : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
      calc (aHi.toNat * 2 ^ 32 + aLo.toNat) * (bHi.toNat * 2 ^ 32 + bLo.toNat)
          = aHi.toNat * bHi.toNat * (2 ^ 32 * 2 ^ 32) +
            (aLo.toNat * bHi.toNat + aHi.toNat * bLo.toNat) * 2 ^ 32 +
            aLo.toNat * bLo.toNat := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              omega
        _ = aHi.toNat * bHi.toNat * 2 ^ 64 +
            (aLo.toNat * bHi.toNat + aHi.toNat * bLo.toNat) * 2 ^ 32 +
            aLo.toNat * bLo.toNat := by rw [h64]
    rw [hAB]; omega
  have hRemLt :
      ((p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) % 2 ^ 32 * 2 ^ 32 +
        p0.toNat % 2 ^ 32) < 2 ^ 64 := by
    have h1 := Nat.mod_lt (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) (by decide : 0 < 2 ^ 32)
    have h2 := Nat.mod_lt p0.toNat (by decide : 0 < 2 ^ 32)
    omega
  have hQeq : (a.toNat * b.toNat) / 2 ^ 64 =
      p3.toNat + p1.toNat / 2 ^ 32 + p2.toNat / 2 ^ 32 +
        (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) / 2 ^ 32 := by
    rw [hFull, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (by decide : 0 < 2 ^ 64),
        Nat.div_eq_of_lt hRemLt, Nat.add_zero]
  have hQLt : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := by
    have ha := a.toNat_lt; have hb := b.toNat_lt
    apply Nat.div_lt_of_lt_mul
    calc a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 64 * 2 ^ 64 := by decide
  rw [hQeq] at hQLt ⊢
  have hMidShr : (mid >>> 32).toNat = (p0.toNat / 2 ^ 32 + p1.toNat % 2 ^ 32 + p2.toNat % 2 ^ 32) / 2 ^ 32 := by
    rw [u64_shr32, hMidEq]
  have hP1s : (p1 >>> 32).toNat = p1.toNat / 2 ^ 32 := u64_shr32 p1
  have hP2s : (p2 >>> 32).toNat = p2.toNat / 2 ^ 32 := u64_shr32 p2
  rw [u64_add_toNat_noWrap (by
        rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), hP1s, hP2s]; omega),
            u64_add_toNat_noWrap (by omega), hP1s, hP2s, hMidShr]; omega),
      u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), hP1s, hP2s]; omega),
      u64_add_toNat_noWrap (by omega), hP1s, hP2s, hMidShr]

/-- Exact spec of `Program.mulDiv64Sat`: `min (2^64 - 1) ⌊a * b / denom⌋` + `AccMemUnchanged`. -/
theorem mulDiv64Sat_spec (a b denom r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hDen : 0 < denom.toNat)
    (hok : Program.mulDiv64Sat a b denom s = .ok r s') :
    r.toNat = mulDivSatNat a.toNat b.toNat denom.toNat ∧
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.mulDiv64Sat at hok
  by_cases hHi : Program.mulHi64 a b ≥ denom
  · simp only [hHi, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hHiGe : denom.toNat ≤ (a.toNat * b.toNat) / 2 ^ 64 := by
      rw [← mulHi64_toNat]; exact UInt64.le_iff_toNat_le.mp hHi
    have hDivGe : 2 ^ 64 ≤ (a.toNat * b.toNat) / denom.toNat :=
      (Nat.le_div_iff_mul_le hDen).mpr (Nat.le_trans (Nat.mul_le_mul_left _ hHiGe) (Nat.mul_div_le _ _))
    refine ⟨?_, AccMemUnchanged.refl s', StackStep.refl s' 8⟩
    unfold mulDivSatNat mulDivNat
    have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    omega
  · simp only [hHi, ↓reduceIte] at hok
    have ⟨_, hr, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec a b denom r s s' hSp hok
    have hLt : r.toNat < 2 ^ 64 := r.toNat_lt
    rw [MathSpecs.floorMulDiv_eq_mulDivNat] at hr
    exact ⟨by unfold mulDivSatNat; omega, hMem, hStep⟩

private theorem u64_lt_pow32_of_or_le (a b : UInt64) (h : (a ||| b) ≤ 0xFFFFFFFF) :
    a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 := by
  have hOrLt : (a ||| b).toNat < 2 ^ 32 := by
    have hle := UInt64.le_iff_toNat_le.mp h
    have hff : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
    omega
  have hOrMask : (a ||| b) &&& (0xFFFFFFFF : UInt64) = (a ||| b) := by
    apply UInt64.toNat_inj.mp; rw [u64_and_ff32, Nat.mod_eq_of_lt hOrLt]
  have hHalf : ∀ x y : UInt64, (x ||| y) &&& (0xFFFFFFFF : UInt64) = (x ||| y) → x.toNat < 2 ^ 32 := by
    intro x y hxy
    have hxMask : x &&& (0xFFFFFFFF : UInt64) = x := by
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbit := congrArg (fun v : UInt64 => v.toBitVec.getLsbD i) hxy
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hbit ⊢
      cases hm : (0xFFFFFFFF : UInt64).toBitVec.getLsbD i
      · rw [hm] at hbit; simp only [Bool.and_false] at hbit ⊢
        cases hx : x.toBitVec.getLsbD i
        · rfl
        · simp [hx] at hbit
      · simp
    have hN := congrArg UInt64.toNat hxMask
    rw [u64_and_ff32] at hN
    rw [← hN]; exact Nat.mod_lt _ (by decide)
  have hComm : b ||| a = a ||| b := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_or, Bool.or_comm]
  exact ⟨hHalf a b hOrMask, hHalf b a (by rw [hComm]; exact hOrMask)⟩

/-- Exact spec of `Program.mulDiv64CeilSat`: `min (2^64 - 1) ⌈a * b / denom⌉` + `AccMemUnchanged`. -/
theorem mulDiv64CeilSat_spec (a b denom r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hDen : 0 < denom.toNat)
    (hok : Program.mulDiv64CeilSat a b denom s = .ok r s') :
    r.toNat = mulDivCeilSatNat a.toNat b.toNat denom.toNat ∧
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.mulDiv64CeilSat at hok
  have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  by_cases hHi : Program.mulHi64 a b ≥ denom
  · simp only [hHi, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, rfl⟩
    have hHiGe : denom.toNat ≤ (a.toNat * b.toNat) / 2 ^ 64 := by
      rw [← mulHi64_toNat]; exact UInt64.le_iff_toNat_le.mp hHi
    have hDivGe : 2 ^ 64 ≤ (a.toNat * b.toNat) / denom.toNat :=
      (Nat.le_div_iff_mul_le hDen).mpr (Nat.le_trans (Nat.mul_le_mul_left _ hHiGe) (Nat.mul_div_le _ _))
    have hCeilGe : 2 ^ 64 ≤ mulDivCeilNat a.toNat b.toNat denom.toNat :=
      Nat.le_trans hDivGe (mulDivNat_le_ceil _ _ _)
    exact ⟨by unfold mulDivCeilSatNat; omega, AccMemUnchanged.refl s', StackStep.refl s' 8⟩
  · simp only [hHi, ↓reduceIte] at hok
    rw [bind_ok_iff] at hok
    rcases hok with ⟨q, s1, hMd, hRest⟩
    have ⟨_, hq, _, _, hStep1, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec a b denom q s s1 hSp hMd
    have hCeilCases :
        (a.toNat * b.toNat) % denom.toNat = 0 ∧ mulDivCeilNat a.toNat b.toNat denom.toNat = q.toNat ∨
        (a.toNat * b.toNat) % denom.toNat ≠ 0 ∧ mulDivCeilNat a.toNat b.toNat denom.toNat = q.toNat + 1 := by
      rw [← MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hDen, hq]
      by_cases hrem : (a.toNat * b.toNat) % denom.toNat = 0
      · exact Or.inl ⟨hrem, MathSpecs.ceilDiv_eq_floor_of_dvd hDen hrem⟩
      · exact Or.inr ⟨hrem, MathSpecs.ceilDiv_eq_floor_add_one_of_mod_pos hDen hrem⟩
    by_cases hQmax : q = 0xFFFFFFFFFFFFFFFF
    · simp only [hQmax, beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hRest
      rcases hRest with ⟨rfl, rfl⟩
      refine ⟨?_, hMem, hStep1⟩
      unfold mulDivCeilSatNat
      rcases hCeilCases with ⟨_, hC⟩ | ⟨_, hC⟩ <;> (rw [hC, hQmax, hMax]; omega)
    · have hQf : (q == 0xFFFFFFFFFFFFFFFF) = false := beq_false_of_ne hQmax
      have hQLt : q.toNat + 1 < 2 ^ 64 := by
        have := q.toNat_lt
        have hne : q.toNat ≠ 2 ^ 64 - 1 := fun heq => hQmax (UInt64.toNat_inj.mp (heq.trans hMax.symm))
        omega
      have hQ1 : (q + 1).toNat = q.toNat + 1 := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [u64_add_toNat_noWrap (by omega), h1]
      simp only [hQf, Bool.false_eq_true, ↓reduceIte] at hRest
      by_cases hSm : (a ||| b) ≤ 0xFFFFFFFF
      · simp only [hSm, ↓reduceIte] at hRest
        have ⟨ha32, hb32⟩ := u64_lt_pow32_of_or_le a b hSm
        have habLt : a.toNat * b.toNat < 2 ^ 64 := by
          calc a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
            _ < 2 ^ 64 := by decide
        have habNat : (a * b).toNat = a.toNat * b.toNat := by
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt habLt]
        have hModEq : ((a * b) % denom).toNat = (a.toNat * b.toNat) % denom.toNat := by
          rw [UInt64.toNat_mod, habNat]
        by_cases hRem : (a * b) % denom == 0
        · simp only [hRem, ↓reduceIte, pure_ok_iff] at hRest
          rcases hRest with ⟨rfl, rfl⟩
          have hR0 : (a.toNat * b.toNat) % denom.toNat = 0 := by
            have := congrArg UInt64.toNat (beq_iff_eq.mp hRem); rwa [hModEq] at this
          rcases hCeilCases with ⟨_, hC⟩ | ⟨hNe, _⟩
          · refine ⟨by unfold mulDivCeilSatNat; rw [hC]; omega, hMem, hStep1⟩
          · exact absurd hR0 hNe
        · simp only [hRem, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hRest
          rcases hRest with ⟨rfl, rfl⟩
          have hRne : (a.toNat * b.toNat) % denom.toNat ≠ 0 := fun h0 => hRem (beq_iff_eq.mpr
            (UInt64.toNat_inj.mp (by rw [hModEq]; exact h0)))
          rcases hCeilCases with ⟨h0, _⟩ | ⟨_, hC⟩
          · exact absurd h0 hRne
          · refine ⟨by unfold mulDivCeilSatNat; rw [hC, hQ1]; omega, hMem, hStep1⟩
      · simp only [hSm, ↓reduceIte] at hRest
        have hRemLt : (a.toNat * b.toNat) % denom.toNat < 2 ^ 64 :=
          Nat.lt_trans (Nat.mod_lt _ hDen) denom.toNat_lt
        have hModIff : q * denom = a * b ↔ (a.toNat * b.toNat) % denom.toNat = 0 := by
          have hdm : a.toNat * b.toNat = q.toNat * denom.toNat + (a.toNat * b.toNat) % denom.toNat := by
            have hD := Nat.div_add_mod (a.toNat * b.toNat) denom.toNat
            rw [Nat.mul_comm q.toNat denom.toNat, hq]; exact hD.symm
          have hLHS : (q * denom).toNat = (q.toNat * denom.toNat) % 2 ^ 64 := UInt64.toNat_mul q denom
          have hRHS : (a * b).toNat = (q.toNat * denom.toNat + (a.toNat * b.toNat) % denom.toNat) % 2 ^ 64 := by
            rw [UInt64.toNat_mul]; exact congrArg (· % 2 ^ 64) hdm
          constructor
          · intro heq
            have hN := congrArg UInt64.toNat heq
            rw [hLHS, hRHS, Nat.add_mod] at hN
            have hrm : (a.toNat * b.toNat) % denom.toNat % 2 ^ 64 = (a.toNat * b.toNat) % denom.toNat :=
              Nat.mod_eq_of_lt hRemLt
            rw [hrm] at hN
            have hxlt : (q.toNat * denom.toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
            by_cases hsum : (q.toNat * denom.toNat) % 2 ^ 64 + (a.toNat * b.toNat) % denom.toNat < 2 ^ 64
            · rw [Nat.mod_eq_of_lt hsum] at hN; omega
            · have hge : 2 ^ 64 ≤ (q.toNat * denom.toNat) % 2 ^ 64 + (a.toNat * b.toNat) % denom.toNat :=
                Nat.le_of_not_lt hsum
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hN; omega
          · intro h0
            apply UInt64.toNat_inj.mp; rw [hLHS, hRHS, h0, Nat.add_zero]
        by_cases hEq : q * denom == a * b
        · simp only [hEq, ↓reduceIte, pure_ok_iff] at hRest
          rcases hRest with ⟨rfl, rfl⟩
          have hR0 := hModIff.mp (beq_iff_eq.mp hEq)
          rcases hCeilCases with ⟨_, hC⟩ | ⟨hNe, _⟩
          · refine ⟨by unfold mulDivCeilSatNat; rw [hC]; omega, hMem, hStep1⟩
          · exact absurd hR0 hNe
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hRest
          rcases hRest with ⟨rfl, rfl⟩
          have hRne : (a.toNat * b.toNat) % denom.toNat ≠ 0 := fun h0 =>
            hEq (beq_iff_eq.mpr (hModIff.mpr h0))
          rcases hCeilCases with ⟨h0, _⟩ | ⟨_, hC⟩
          · exact absurd h0 hRne
          · refine ⟨by unfold mulDivCeilSatNat; rw [hC, hQ1]; omega, hMem, hStep1⟩


/-! #### 1.3 Crisp Monadic Step Combinators & Helper Specs -/

theorem bind_loadU64_ok {α : Type} {p off : UInt64} {f : UInt64 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU64 p off >>= f) s = .ok r s') : f (s.readU64 (p + off)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, hLd, hF⟩
  rcases DoStep.do_readU64_ok hLd with ⟨rfl, rfl⟩; exact hF

theorem bind_loadU8_ok {α : Type} {p off : UInt64} {f : UInt8 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU8 p off >>= f) s = .ok r s') : f (s.readU8 (p + off)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, hLd, hF⟩
  rcases DoStep.do_readU8_ok hLd with ⟨rfl, rfl⟩; exact hF

theorem bind_loadU16_ok {α : Type} {p off : UInt64} {f : UInt16 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU16 p off >>= f) s = .ok r s') : f (s.readU16 (p + off)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, hLd, hF⟩
  rcases DoStep.do_readU16_ok hLd with ⟨rfl, rfl⟩; exact hF

theorem bind_loadU32_ok {α : Type} {p off : UInt64} {f : UInt32 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU32 p off >>= f) s = .ok r s') : f (s.readU32 (p + off)) s = .ok r s' := by
  rcases (DoStep.do_bind_ok_iff ..).mp h with ⟨_, _, hLd, hF⟩
  rcases DoStep.do_readU32_ok hLd with ⟨rfl, rfl⟩; exact hF

theorem bind_require_ok {α : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (SolanaM.require c err >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' :=
  (DoStep.do_require_bind_ok c err f r s s').mp h

theorem bind_pureM_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (hp : PureM m) (h : (m >>= f) s = .ok r s') : ∃ a, m s = .ok a s ∧ f a s = .ok r s' :=
  (DoStep.do_bind_pure_ok_iff hp f r s s').mp h

theorem addU64At_step {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (hok : Program.addU64At b o v s = .ok () s') :
    memEqOutside s'.mem s.mem (inSpan (b + o) 8) ∧ s'.stackSp = s.stackSp ∧
    (s'.readU64 (b + o)).toNat = (s.readU64 (b + o)).toNat + v.toNat := by
  have ⟨_, hs', _, hNat, hOut⟩ := DoStep.memLoadAddStoreU64_ok (hv.off_noWrap hfit (by decide)).2.1 hok
  exact ⟨hOut, by rw [hs']; rfl, hNat⟩

theorem subU64At_step {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (hok : Program.subU64At b o v s = .ok () s') :
    memEqOutside s'.mem s.mem (inSpan (b + o) 8) ∧ s'.stackSp = s.stackSp ∧
    (s'.readU64 (b + o)).toNat + v.toNat = (s.readU64 (b + o)).toNat := by
  have ⟨hGe, hs', _, hNat, hOut⟩ := DoStep.memLoadSubStoreU64_ok (hv.off_noWrap hfit (by decide)).2.1 hok
  exact ⟨hOut, by rw [hs']; rfl, by omega⟩

theorem do_if_jp_ok {α : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then m else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; rcases h with ⟨⟨⟩, s1, h1, h2⟩; exact ⟨s1, h1, h2⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem do_if2_jp_ok {α : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m1 >>= fun _ => m2 >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then (m1 >>= fun _ => m2) else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
    rcases h with ⟨u1, sa, h1, u2, sb, h2, hjp⟩; exact ⟨sb, ⟨u1, sa, h1, h2⟩, hjp⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem do_if3_jp_ok {α : Type} {c : Prop} [Decidable c] {m1 m2 m3 : SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then (m1 >>= fun _ => m2 >>= fun _ => m3) else pure ()) s = .ok () s1 ∧
      jp () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
    rcases h with ⟨u1, s1, h1, u2, s2, h2, u3, s3, h3, hjp⟩
    exact ⟨s3, ⟨u1, s1, h1, u2, s2, h2, h3⟩, hjp⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem do_if4_jp_ok {α : Type} {c : Prop} [Decidable c] {m1 m2 m3 m4 : SolanaM Unit} {jp : Unit → SolanaM α}
    {r : α} {s s' : SvmState}
    (h : (if c then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4) else pure ()) s = .ok () s1 ∧
      jp () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
    rcases h with ⟨u1, s1, h1, u2, s2, h2, u3, s3, h3, u4, s4, h4, hjp⟩
    exact ⟨s4, ⟨u1, s1, h1, u2, s2, h2, u3, s3, h3, h4⟩, hjp⟩
  · simp only [hc, ↓reduceIte, pure_ok_iff] at h ⊢; exact ⟨s, ⟨trivial, rfl⟩, h⟩

theorem do_if_val_jp_ok {α β : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (if c then (m1 >>= jp) else (m2 >>= jp)) s = .ok r s') :
    ∃ a s1, (if c then m1 else m2) s = .ok a s1 ∧ jp a s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; exact h
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢; exact h

theorem pair_add_step {b1 l1 o1 b2 l2 o2 v : UInt64} {s s' : SvmState}
    (hv1 : SpanValid b1 l1) (hv2 : SpanValid b2 l2)
    (hf1 : o1.toNat + 8 ≤ l1.toNat) (hf2 : o2.toNat + 8 ≤ l2.toNat)
    (hDisj : spansDisjoint b1 l1 b2 l2)
    (hok : (do Program.addU64At b1 o1 v; Program.addU64At b2 o2 v) s = .ok () s') :
    memEqOutside s'.mem s.mem (fun x => inSpan (b1 + o1) 8 x ∨ inSpan (b2 + o2) 8 x) ∧
    s'.stackSp = s.stackSp ∧
    (s'.readU64 (b1 + o1)).toNat = (s.readU64 (b1 + o1)).toNat + v.toNat ∧
    (s'.readU64 (b2 + o2)).toNat = (s.readU64 (b2 + o2)).toNat + v.toNat := by
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, h1, h2⟩
  have ⟨hM1, hSp1, hR1⟩ := addU64At_step hv1 hf1 h1
  have ⟨hM2, hSp2, hR2⟩ := addU64At_step hv2 hf2 h2
  have h12 : s1.readU64 (b2 + o2) = s.readU64 (b2 + o2) :=
    DoStep.readU64_eq_of_mem_eq_outside (hv2.off_noWrap hf2 (by decide)).2.1 hM1 fun x hx =>
      spanValid_disj_other_acct hv2 hv1 hf2 hf1 (spansDisjoint_symm hDisj) hx
  have h21 : s'.readU64 (b1 + o1) = s1.readU64 (b1 + o1) :=
    DoStep.readU64_eq_of_mem_eq_outside (hv1.off_noWrap hf1 (by decide)).2.1 hM2 fun x hx =>
      spanValid_disj_other_acct hv1 hv2 hf1 hf2 hDisj hx
  exact ⟨DoStep.memEqOutside_trans_union hM1 hM2, hSp2.trans hSp1, by rw [h21]; exact hR1, by rw [h12] at hR2; exact hR2⟩

theorem pair_sub_step {b1 l1 o1 b2 l2 o2 v : UInt64} {s s' : SvmState}
    (hv1 : SpanValid b1 l1) (hv2 : SpanValid b2 l2)
    (hf1 : o1.toNat + 8 ≤ l1.toNat) (hf2 : o2.toNat + 8 ≤ l2.toNat)
    (hDisj : spansDisjoint b1 l1 b2 l2)
    (hok : (do Program.subU64At b1 o1 v; Program.subU64At b2 o2 v) s = .ok () s') :
    memEqOutside s'.mem s.mem (fun x => inSpan (b1 + o1) 8 x ∨ inSpan (b2 + o2) 8 x) ∧
    s'.stackSp = s.stackSp ∧
    (s'.readU64 (b1 + o1)).toNat + v.toNat = (s.readU64 (b1 + o1)).toNat ∧
    (s'.readU64 (b2 + o2)).toNat + v.toNat = (s.readU64 (b2 + o2)).toNat := by
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, h1, h2⟩
  have ⟨hM1, hSp1, hR1⟩ := subU64At_step hv1 hf1 h1
  have ⟨hM2, hSp2, hR2⟩ := subU64At_step hv2 hf2 h2
  have h12 : s1.readU64 (b2 + o2) = s.readU64 (b2 + o2) :=
    DoStep.readU64_eq_of_mem_eq_outside (hv2.off_noWrap hf2 (by decide)).2.1 hM1 fun x hx =>
      spanValid_disj_other_acct hv2 hv1 hf2 hf1 (spansDisjoint_symm hDisj) hx
  have h21 : s'.readU64 (b1 + o1) = s1.readU64 (b1 + o1) :=
    DoStep.readU64_eq_of_mem_eq_outside (hv1.off_noWrap hf1 (by decide)).2.1 hM2 fun x hx =>
      spanValid_disj_other_acct hv1 hv2 hf1 hf2 hDisj hx
  exact ⟨DoStep.memEqOutside_trans_union hM1 hM2, hSp2.trans hSp1, by rw [h21]; exact hR1, by rw [h12] at hR2; exact hR2⟩

theorem deriveAdlU64_spec (oi rawB r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.deriveAdlU64 oi rawB s = .ok r s') :
    r.toNat = deriveAdlNat oi.toNat rawB.toNat ∧ AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.deriveAdlU64 at hok
  by_cases hC : (rawB == 0 || oi >= rawB) = true
  · simp only [hC, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    have hD : rawB.toNat = 0 ∨ rawB.toNat ≤ oi.toNat := by
      rw [Bool.or_eq_true] at hC
      rcases hC with h0 | hge
      · left; exact congrArg UInt64.toNat (beq_iff_eq.mp h0)
      · right; exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hge)
    exact ⟨by unfold deriveAdlNat; simp [hD], AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hr, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec ADL_ONE oi rawB r s s' hSp hok
    have hNot : ¬ (rawB.toNat = 0 ∨ rawB.toNat ≤ oi.toNat) := by
      rintro (h0 | hge)
      · exact hC (by simp [UInt64.toNat_inj.mp (h0.trans (rfl : (0 : UInt64).toNat = 0).symm)])
      · exact hC (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true (UInt64.le_iff_toNat_le.mpr hge))))
    exact ⟨by unfold deriveAdlNat; simp [hNot, hr, MathSpecs.floorMulDiv_eq_mulDivNat], hMem, hStep⟩

/-- **Item 5 / P4 Exact 1-ULP Derived-ADL Bracket Spec (`deriveAdlU64_bracket_spec`)**:
    Whenever `oi ≤ rawB`, `deriveAdlU64 oi rawB` satisfies BOTH upper AND lower 1-ULP bounds:
      `r * rawB ≤ ADL_ONE * oi` and `(0 < rawB → ADL_ONE * oi < (r + 1) * rawB)`. -/
theorem deriveAdlU64_bracket_spec (oi rawB r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hLe : oi.toNat ≤ rawB.toNat)
    (hok : Program.deriveAdlU64 oi rawB s = .ok r s') :
    r.toNat = deriveAdlNat oi.toNat rawB.toNat ∧
    r.toNat ≤ ADL_ONE.toNat ∧
    r.toNat * rawB.toNat ≤ ADL_ONE.toNat * oi.toNat ∧
    (0 < rawB.toNat → ADL_ONE.toNat * oi.toNat < (r.toNat + 1) * rawB.toNat) ∧
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  have ⟨hEq, hAcc, hSt⟩ := deriveAdlU64_spec oi rawB r s s' hSp hok
  have ⟨hUp, hLo⟩ := deriveAdlNat_bracket hLe
  exact ⟨hEq, by rw [hEq]; exact deriveAdlNat_le_adlOne _ _, by rw [hEq]; exact hUp,
    fun hPos => by rw [hEq]; exact hLo hPos, hAcc, hSt⟩

theorem haircutPayoutU64_spec (p rPool totPnl r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.haircutPayoutU64 p rPool totPnl s = .ok r s') :
    r.toNat = haircutPayoutNat p.toNat rPool.toNat totPnl.toNat ∧ AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.haircutPayoutU64 at hok
  have h0eq : ∀ x : UInt64, x.toNat = 0 → x = 0 := fun x hx => UInt64.toNat_inj.mp hx
  by_cases hC : (totPnl == 0 || p == 0 || rPool == 0) = true
  · simp only [hC, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    have hD : totPnl.toNat = 0 ∨ p.toNat = 0 ∨ rPool.toNat = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hC
      rcases hC with (rfl | rfl) | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    exact ⟨by unfold haircutPayoutNat; simp [hD], AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hok
    have hNot : ¬ (totPnl.toNat = 0 ∨ p.toNat = 0 ∨ rPool.toNat = 0) := by
      rintro (h1 | h2 | h3)
      · exact hC (by simp [h0eq totPnl h1])
      · exact hC (by simp [h0eq p h2])
      · exact hC (by simp [h0eq rPool h3])
    have ⟨_, hr, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec p _ totPnl r s s' hSp hok
    have hMin : (if rPool < totPnl then rPool else totPnl).toNat = min rPool.toNat totPnl.toNat := by
      by_cases hlt : rPool < totPnl
      · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      · simp only [hlt, ↓reduceIte]; have : ¬ rPool.toNat < totPnl.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega
    exact ⟨by unfold haircutPayoutNat; simp only [hNot, ↓reduceIte, hr, MathSpecs.floorMulDiv_eq_mulDivNat, hMin], hMem, hStep⟩

theorem computeMarginReq_spec (effQty markPrice bps r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 16) (hok : Program.computeMarginReq effQty markPrice bps s = .ok r s') :
    r.toNat = marginReqNat effQty.toNat markPrice.toNat bps.toNat ∧
    AccMemUnchanged s s' ∧ StackStep s s' 16 := by
  unfold Program.computeMarginReq at hok
  by_cases h0 : effQty = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨by unfold marginReqNat; rfl, AccMemUnchanged.refl s, StackStep.refl s 16⟩
  · have hf : (effQty == 0) = false := beq_false_of_ne h0
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨hd1, hd2, hEq, _, _, hStep, hMem, _⟩ :=
      MathSpecs.chained_mulDiv64Ceil_rounds_up effQty markPrice POS_SCALE bps BPS_DEN r s s' hSp hok
    have hNe0 : effQty.toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp hz)
    refine ⟨?_, hMem, hStep⟩
    unfold marginReqNat; simp only [hNe0, ↓reduceIte]
    rw [hEq, MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hd2, MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hd1]

theorem computeMarginWithFloor_spec (effQty markPrice bps floor r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 16) (hok : Program.computeMarginWithFloor effQty markPrice bps floor s = .ok r s') :
    r.toNat = marginWithFloorNat effQty.toNat markPrice.toNat bps.toNat floor.toNat ∧
    AccMemUnchanged s s' ∧ StackStep s s' 16 := by
  unfold Program.computeMarginWithFloor at hok
  by_cases h0 : effQty = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨by unfold marginWithFloorNat; rfl, AccMemUnchanged.refl s, StackStep.refl s 16⟩
  · have hf : (effQty == 0) = false := beq_false_of_ne h0
    simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hok
    rcases hok with ⟨mReq, s1, hReq, rfl, hs'⟩; subst s'
    have ⟨hm, hMem, hSt⟩ := computeMarginReq_spec effQty markPrice bps mReq s s1 hSp hReq
    have hNe0 : effQty.toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp hz)
    refine ⟨?_, hMem, hSt⟩
    unfold marginWithFloorNat; simp only [hNe0, ↓reduceIte]
    by_cases hlt : mReq < floor
    · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · simp only [hlt, ↓reduceIte]; have : ¬ mReq.toNat < floor.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega

theorem legEffectiveQty_spec (mData lp r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.legEffectiveQty mData lp s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.legEffectiveQty at hok
  have hok := bind_loadU64_ok (bind_loadU8_ok hok)
  by_cases hC : (s.readU8 (lp + LegOff.side) == SIDE_FLAT || s.readU64 (lp + LegOff.rawBasis) == 0) = true
  · simp only [hC, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, _, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE r s s' hSp (bind_loadU64_ok hok)
    exact ⟨hMem, hStep⟩

theorem proportionalRawRedU64_spec (qty rawLeg rawSide oiSide r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 ∧
    (oiSide = rawSide → 0 < oiSide.toNat → r = if qty < rawLeg then qty else rawLeg) := by
  unfold Program.proportionalRawRedU64 at hok
  by_cases h0 : (oiSide == 0 || rawSide == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    refine ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun hEq hPos => ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with rfl | rfl
    · exact absurd hPos (by decide)
    · rw [hEq] at hPos; exact absurd hPos (by decide)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hEq : oiSide == rawSide
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
      exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun _ _ => rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hok
      rcases hok with ⟨c, s1, hMd, rfl, hs'⟩; subst s'
      have ⟨_, _, _, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec qty rawSide oiSide c s s1 hSp hMd
      exact ⟨hMem, hStep, fun hE _ => absurd (beq_iff_eq.mpr hE) hEq⟩

theorem postAdlRawAddU64_spec (qty oiSide rawSide r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 ∧ (oiSide = rawSide → r = qty) ∧ qty.toNat ≤ r.toNat := by
  unfold Program.postAdlRawAddU64 at hok
  by_cases h0 : rawSide == 0
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun _ => rfl, Nat.le_refl _⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hRest⟩ := bind_require_ok hok
    by_cases hEq : oiSide == rawSide
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at hRest; rcases hRest with ⟨rfl, hs'⟩; subst s'
      exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun _ => rfl, Nat.le_refl _⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hRest
      rcases hRest with ⟨c, s1, hMd, rfl, hs'⟩; subst s'
      have ⟨_, _, _, _, _, hStep, hMem, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec qty rawSide oiSide c s s1 hSp hMd
      refine ⟨hMem, hStep, fun hE => absurd (beq_iff_eq.mpr hE) hEq, ?_⟩
      by_cases hlt : c < qty
      · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hlt, ↓reduceIte]
        exact Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)

theorem creditSatGain_spec (mData posPnl rawGain posPnl' : UInt64) (s s' : SvmState)
    (hm : MktPtrValid mData)
    (hok : Program.creditSatGain mData posPnl rawGain s = .ok posPnl' s') :
    let gain := Program.satAddGain rawGain posPnl (s.readU64 (mData + MktOff.totalPosPnl))
    gain.toNat ≤ rawGain.toNat ∧
    posPnl'.toNat = posPnl.toNat + gain.toNat ∧
    (s'.readU64 (mData + MktOff.totalPosPnl)).toNat =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + gain.toNat ∧
    s'.stackSp = s.stackSp ∧
    memEqOutside s'.mem s.mem (inSpan (mData + MktOff.totalPosPnl) 8) := by
  unfold Program.creditSatGain at hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hSt, hRet⟩
  rw [storeU64_ok_iff] at hSt; rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'; subst hSt
  dsimp only
  let curTot := s.readU64 (mData + MktOff.totalPosPnl)
  have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hSatBounds : (Program.satAddGain rawGain posPnl curTot).toNat ≤ rawGain.toNat ∧
      posPnl.toNat + (Program.satAddGain rawGain posPnl curTot).toNat < 2 ^ 64 ∧
      curTot.toNat + (Program.satAddGain rawGain posPnl curTot).toNat < 2 ^ 64 := by
    unfold Program.satAddGain; dsimp only
    have hpLt := posPnl.toNat_lt; have htLt := curTot.toNat_lt
    have hr1 : (0xFFFFFFFFFFFFFFFF - posPnl).toNat = 2 ^ 64 - 1 - posPnl.toNat := by
      rw [u64_sub_toNat_noWrap (by rw [hMax]; omega), hMax]
    have hr2 : (0xFFFFFFFFFFFFFFFF - curTot).toNat = 2 ^ 64 - 1 - curTot.toNat := by
      rw [u64_sub_toNat_noWrap (by rw [hMax]; omega), hMax]
    by_cases h1 : (0xFFFFFFFFFFFFFFFF - posPnl) < (0xFFFFFFFFFFFFFFFF - curTot)
    · simp only [h1, ↓reduceIte]
      have h1N := UInt64.lt_iff_toNat_lt.mp h1
      by_cases h2 : rawGain < 0xFFFFFFFFFFFFFFFF - posPnl
      · simp only [h2, ↓reduceIte]; have h2N := UInt64.lt_iff_toNat_lt.mp h2; omega
      · simp only [h2, ↓reduceIte]; have h2N : ¬ rawGain.toNat < (0xFFFFFFFFFFFFFFFF - posPnl).toNat := fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h); omega
    · simp only [h1, ↓reduceIte]
      have h1N : ¬ (0xFFFFFFFFFFFFFFFF - posPnl).toNat < (0xFFFFFFFFFFFFFFFF - curTot).toNat := fun h => h1 (UInt64.lt_iff_toNat_lt.mpr h)
      by_cases h2 : rawGain < 0xFFFFFFFFFFFFFFFF - curTot
      · simp only [h2, ↓reduceIte]; have h2N := UInt64.lt_iff_toNat_lt.mp h2; omega
      · simp only [h2, ↓reduceIte]; have h2N : ¬ rawGain.toNat < (0xFFFFFFFFFFFFFFFF - curTot).toNat := fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h); omega
  have ⟨_, hNW, _⟩ := hm.off_noWrap (off := MktOff.totalPosPnl) (w := 8) (by decide) (by decide)
  refine ⟨hSatBounds.1, u64_add_toNat_noWrap hSatBounds.2.1, ?_, rfl,
    fun x hx => mem_writeU64_outside_span s _ x _ hNW hx⟩
  rw [SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hSatBounds.2.2]

theorem zeroWordsLoop_writesWithin (base off nWords : UInt64)
    (hNW : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hONW : off.toNat + nWords.toNat * 8 < 2 ^ 64) :
    WritesWithin (inSpanNat (base + off) (nWords.toNat * 8)) (Program.zeroWordsLoop base off nWords) := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64), nw.toNat = n →
      (base + o).toNat + nw.toNat * 8 ≤ 2 ^ 64 → o.toNat + nw.toNat * 8 < 2 ^ 64 →
      WritesWithin (inSpanNat (base + o) (nw.toNat * 8)) (Program.zeroWordsLoop base o nw) from
    this nWords.toNat off nWords rfl hNW hONW
  intro n
  induction n with
  | zero =>
    intro o nw hnw _ _ s u s' hok x _
    have h0 : nw = 0 := UInt64.toNat_inj.mp hnw; subst h0
    unfold Program.zeroWordsLoop at hok; simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok; rfl
  | succ k ih =>
    intro o nw hnw hN hON s u s' hok x hx
    have hne : ¬ (nw == 0) = true := fun h => by have h0 := beq_iff_eq.mp h; subst h0; simp at hnw
    unfold Program.zeroWordsLoop at hok; simp only [hne] at hok
    rcases (bind_ok_iff _ _ u s s').mp hok with ⟨u1, s1, hst, hrec⟩
    have hs1 := (storeU64_ok_iff base o 0 u1 s s1).mp hst
    have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have hSub : (nw - 1).toNat = k := by rw [u64_sub_toNat_noWrap (by omega), h1]; omega
    have ho8 : (o + 8).toNat = o.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
    have hMemRec : s'.mem x = s1.mem x := by
      cases k with
      | zero =>
        have hnw1 : nw - 1 = 0 := UInt64.toNat_inj.mp hSub
        rw [hnw1] at hrec; unfold Program.zeroWordsLoop at hrec
        simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at hrec; cases hrec; rfl
      | succ k' =>
        have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
          rw [← u64_add_assoc, u64_add_toNat_noWrap (by rw [h8]; omega), h8]
        exact ih (o + 8) (nw - 1) hSub (by rw [hbo8, hSub]; omega) (by rw [ho8, hSub]; omega) s1 u s' hrec x
          (fun hin => hx (by unfold inSpanNat at hin ⊢; rw [hbo8, hSub] at hin; omega))
    rw [hMemRec, hs1]
    exact mem_writeU64_outside_span s (base + o) x 0 (by omega)
      (fun hin => hx (by unfold inSpan at hin; unfold inSpanNat; rw [h8] at hin; omega))

theorem zeroWordsLoop_stackSp (base off nWords : UInt64) (s s' : SvmState)
    (hok : Program.zeroWordsLoop base off nWords s = .ok () s') : s'.stackSp = s.stackSp := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64) (st st' : SvmState), nw.toNat = n →
      Program.zeroWordsLoop base o nw st = .ok () st' → st'.stackSp = st.stackSp from
    this nWords.toNat off nWords s s' rfl hok
  intro n
  induction n with
  | zero =>
    intro o nw st st' hnw h
    have h0 : nw = 0 := UInt64.toNat_inj.mp hnw; subst h0
    unfold Program.zeroWordsLoop at h; simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at h
    cases h; rfl
  | succ k ih =>
    intro o nw st st' hnw h
    have hne : ¬ (nw == 0) = true := fun hb => by have h0 := beq_iff_eq.mp hb; subst h0; simp at hnw
    unfold Program.zeroWordsLoop at h; simp only [hne] at h
    rcases (bind_ok_iff _ _ () st st').mp h with ⟨u1, s1, hst, hrec⟩
    have hs1 := (storeU64_ok_iff base o 0 u1 st s1).mp hst
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSp1 : s1.stackSp = st.stackSp := by rw [hs1]; rfl
    exact (ih (o + 8) (nw - 1) s1 st' (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega) hrec).trans hSp1

theorem findLegLoop_pure (pflData mid idx : UInt64) : PureM (Program.findLegLoop pflData mid idx) := by
  suffices ∀ n : Nat, ∀ i : UInt64, (MAX_LEGS - i).toNat = n → PureM (Program.findLegLoop pflData mid i) from
    this (MAX_LEGS - idx).toNat idx rfl
  intro n; induction n with
  | zero =>
    intro i hn s r s' hok; unfold Program.findLegLoop at hok
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
    · exfalso; have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
  | succ k ih =>
    intro i hn s r s' hok; unfold Program.findLegLoop at hok
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
    · simp only [hge, ↓reduceDIte] at hok; have hok := bind_loadU8_ok hok
      have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl
      have hAdd : (i + 1).toNat = i.toNat + 1 := by rw [u64_add_toNat_noWrap (by omega), h1]
      have hNext : (MAX_LEGS - (i + 1)).toNat = k := by
        rw [u64_sub_toNat_noWrap (by omega), hAdd]; rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
      by_cases hAct : (s.readU8 (Program.legPtrAt pflData i + LegOff.active) != 0) = true
      · simp only [hAct, ↓reduceIte] at hok; have hok := bind_loadU64_ok hok
        by_cases hMid : s.readU64 (Program.legPtrAt pflData i + LegOff.marketId) == mid
        · simp only [hMid, ↓reduceIte, pure_ok_iff] at hok; exact hok.2
        · simp only [hMid, Bool.false_eq_true, ↓reduceIte] at hok; exact ih (i + 1) hNext s r s' hok
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hok; exact ih (i + 1) hNext s r s' hok

theorem findEmptySlotLoop_pure (pflData idx : UInt64) : PureM (Program.findEmptySlotLoop pflData idx) := by
  suffices ∀ n : Nat, ∀ i : UInt64, (MAX_LEGS - i).toNat = n → PureM (Program.findEmptySlotLoop pflData i) from
    this (MAX_LEGS - idx).toNat idx rfl
  intro n; induction n with
  | zero =>
    intro i hn s r s' hok; unfold Program.findEmptySlotLoop at hok
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
    · exfalso; have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
      rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
  | succ k ih =>
    intro i hn s r s' hok; unfold Program.findEmptySlotLoop at hok
    by_cases hge : i ≥ MAX_LEGS
    · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
    · simp only [hge, ↓reduceDIte] at hok; have hok := bind_loadU8_ok hok
      by_cases hAct : s.readU8 (Program.legPtrAt pflData i + LegOff.active) == 0
      · simp only [hAct, ↓reduceIte, pure_ok_iff] at hok; exact hok.2
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hok
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun h => hge (UInt64.le_iff_toNat_le.mpr h))
        have h1 : (1 : UInt64).toNat = 1 := rfl; have h8 : MAX_LEGS.toNat = 8 := rfl
        have hAdd : (i + 1).toNat = i.toNat + 1 := by rw [u64_add_toNat_noWrap (by omega), h1]
        have hNext : (MAX_LEGS - (i + 1)).toNat = k := by
          rw [u64_sub_toNat_noWrap (by omega), hAdd]; rw [u64_sub_toNat_noWrap (by omega)] at hn; omega
        exact ih (i + 1) hNext s r s' hok

theorem findLegLoop_found (pflData mid idx slot : UInt64) (s s' : SvmState)
    (hok : Program.findLegLoop pflData mid idx s = .ok slot s')
    (hLt : slot.toNat < 8) :
    s' = s ∧
    s.readU8 (Program.legPtrAt pflData slot + LegOff.active) ≠ 0 ∧
    s.readU64 (Program.legPtrAt pflData slot + LegOff.marketId) = mid := by
  have hAux : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      Program.findLegLoop pflData mid i s = .ok slot s' →
      s' = s ∧
      s.readU8 (Program.legPtrAt pflData slot + LegOff.active) ≠ 0 ∧
      s.readU64 (Program.legPtrAt pflData slot + LegOff.marketId) = mid := by
    intro n
    induction n with
    | zero =>
      intro i hn h
      unfold Program.findLegLoop at h
      split at h
      · rw [pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hLt (by decide)
      · rename_i hge
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        rw [u64_sub_toNat_noWrap (Nat.le_of_lt hlt)] at hn; omega
    | succ k ih =>
      intro i hn h
      unfold Program.findLegLoop at h
      split at h
      · rw [pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hLt (by decide)
      · rename_i hge
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hmax : MAX_LEGS.toNat = 8 := rfl
        have hNext : (MAX_LEGS - (i + 1)).toNat = k := by
          have ha : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
          rw [u64_sub_toNat_noWrap (by rw [ha]; omega), ha]
          rw [u64_sub_toNat_noWrap (Nat.le_of_lt hlt)] at hn; omega
        have h := bind_loadU8_ok h
        by_cases hAct : (s.readU8 (Program.legPtrAt pflData i + LegOff.active) != 0) = true
        · simp only [hAct, ↓reduceIte] at h
          have h := bind_loadU64_ok h
          by_cases hMid : (s.readU64 (Program.legPtrAt pflData i + LegOff.marketId) == mid) = true
          · simp only [hMid, ↓reduceIte, pure_ok_iff] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, bne_iff_ne.mp hAct, beq_iff_eq.mp hMid⟩
          · simp only [hMid, Bool.false_eq_true, ↓reduceIte] at h
            exact ih (i + 1) hNext h
        · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (i + 1) hNext h
  exact hAux (MAX_LEGS - idx).toNat idx rfl hok

theorem findEmptySlotLoop_found (pflData idx emp : UInt64) (s s' : SvmState)
    (hok : Program.findEmptySlotLoop pflData idx s = .ok emp s')
    (hLt : emp.toNat < 8) :
    s' = s ∧ s.readU8 (Program.legPtrAt pflData emp + LegOff.active) = 0 := by
  have hAux : ∀ (n : Nat) (i : UInt64), (MAX_LEGS - i).toNat = n →
      Program.findEmptySlotLoop pflData i s = .ok emp s' →
      s' = s ∧ s.readU8 (Program.legPtrAt pflData emp + LegOff.active) = 0 := by
    intro n
    induction n with
    | zero =>
      intro i hn h
      unfold Program.findEmptySlotLoop at h
      split at h
      · rw [pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hLt (by decide)
      · rename_i hge
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        rw [u64_sub_toNat_noWrap (Nat.le_of_lt hlt)] at hn; omega
    | succ k ih =>
      intro i hn h
      unfold Program.findEmptySlotLoop at h
      split at h
      · rw [pure_ok_iff] at h; rcases h with ⟨rfl, _⟩; exact absurd hLt (by decide)
      · rename_i hge
        have hlt : i.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hmax : MAX_LEGS.toNat = 8 := rfl
        have hNext : (MAX_LEGS - (i + 1)).toNat = k := by
          have ha : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
          rw [u64_sub_toNat_noWrap (by rw [ha]; omega), ha]
          rw [u64_sub_toNat_noWrap (Nat.le_of_lt hlt)] at hn; omega
        have h := bind_loadU8_ok h
        by_cases hAct : (s.readU8 (Program.legPtrAt pflData i + LegOff.active) == 0) = true
        · simp only [hAct, ↓reduceIte, pure_ok_iff] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, beq_iff_eq.mp hAct⟩
        · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at h
          exact ih (i + 1) hNext h
  exact hAux (MAX_LEGS - idx).toNat idx rfl hok

theorem checkOracleFresh_pure (mData curSlot : UInt64) : PureM (Program.checkOracleFresh mData curSlot) := by
  intro s _ s' hok; unfold Program.checkOracleFresh at hok
  have hok := bind_loadU64_ok (bind_loadU64_ok hok)
  exact (require_ok_iff _ _ () s s').mp hok |>.2

theorem findOrAllocLegSlot_spec (fData mktKey mid slot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData)
    (hok : Program.findOrAllocLegSlot fData mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧ s'.stackSp = s.stackSp ∧
    memEqOutside s'.mem s.mem (fun x =>
      inSpan (fData + PflOff.legCount) 1 x ∨
      inSpan (Program.legPtrAt fData slot) PflOff.legStride x) := by
  unfold Program.findOrAllocLegSlot at hok
  rcases bind_pureM_ok (findLegLoop_pure fData mid 0) hok with ⟨ex, _, hRest⟩
  by_cases hEx : ex < MAX_LEGS
  · simp only [hEx, ↓reduceIte] at hRest
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, _, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    exact ⟨UInt64.lt_iff_toNat_lt.mp hEx, rfl, memEqOutside_refl _ _⟩
  · simp only [hEx, ↓reduceIte] at hRest
    have hRest := bind_loadU8_ok hRest
    rcases bind_pureM_ok (findEmptySlotLoop_pure fData 0) hRest with ⟨emp, _, hRest2⟩
    have ⟨hEmpLtB, hWrites⟩ := bind_require_ok hRest2
    have hEmpLt : emp.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmpLtB)
    have hLpV := legPtrAt_spanValid hf hEmpLt
    let lp := Program.legPtrAt fData emp
    have hSub : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ∀ x, inSpan (lp + off) w x → inSpan (fData + PflOff.legCount) 1 x ∨ inSpan lp PflOff.legStride x :=
      fun off w hfit x hx => Or.inr (hLpV.inSpan_sub hfit hx)
    have hNW : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat → 0 < w.toNat →
        (lp + off).toNat + w.toNat ≤ 2 ^ 64 := fun off w hf' hw => (hLpV.off_noWrap hf' hw).2.1
    have hW : WritesWithin (fun x => inSpan (fData + PflOff.legCount) 1 x ∨ inSpan lp PflOff.legStride x)
        (do
          storeU8 lp LegOff.active 1; storeU8 lp LegOff.side SIDE_FLAT
          storeU64 lp LegOff.marketId mid; pubkeyCopy (lp + LegOff.market) mktKey
          storeU64 lp LegOff.rawBasis 0; storeU64 lp LegOff.entryK K_ZERO
          storeU64 lp LegOff.posPnl 0; storeU64 lp LegOff.cachedMm 0
          storeU64 lp LegOff.cachedIm 0; storeU64 lp LegOff.lastRefreshSlot 0
          storeU64 lp LegOff.lockedMm 0
          storeU8 fData PflOff.legCount (s.readU8 (fData + PflOff.legCount) + 1)
          return emp) :=
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.active 1 (by decide)) (WritesWithin.storeU8 lp _ _)) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.side 1 (by decide)) (WritesWithin.storeU8 lp _ _)) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.marketId 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.market 32 (by decide)) (WritesWithin.pubkeyCopy _ _ (hNW _ 32 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.rawBasis 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.entryK 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.posPnl 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.cachedMm 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.cachedIm 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.lastRefreshSlot 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (hSub LegOff.lockedMm 8 (by decide)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ hx => Or.inl hx) (WritesWithin.storeU8 fData _ _)) fun _ =>
      WritesWithin.pure _ emp
    have hSlotEq : slot = emp ∧ s'.stackSp = s.stackSp := by
      have hStSp : ∀ {m1 : SolanaM Unit} {m2 : SolanaM UInt64} {a : UInt64} {st st' : SvmState},
          (∀ x y, m1 x = .ok () y → y.stackSp = x.stackSp) →
          (∀ x y, m2 x = .ok a y → a = emp ∧ y.stackSp = x.stackSp) →
          (m1 >>= fun _ => m2) st = .ok a st' → a = emp ∧ st'.stackSp = st.stackSp := by
        intro _ _ _ _ st' h1 h2 hb
        rw [bind_ok_iff] at hb; rcases hb with ⟨⟨⟩, sm, hm1, hm2⟩
        have ⟨he, hsp2⟩ := h2 sm st' hm2; exact ⟨he, hsp2.trans (h1 _ _ hm1)⟩
      have hU8 : ∀ p o v x y, storeU8 p o v x = .ok () y → y.stackSp = x.stackSp := fun _ _ _ _ _ h => by
        rw [storeU8_ok_iff] at h; rw [h]; rfl
      have hU64 : ∀ p o v x y, storeU64 p o v x = .ok () y → y.stackSp = x.stackSp := fun _ _ _ _ _ h => by
        rw [storeU64_ok_iff] at h; rw [h]; rfl
      have hPc : ∀ dst src x y, pubkeyCopy dst src x = .ok () y → y.stackSp = x.stackSp := fun dst src x y h => by
        unfold pubkeyCopy at h
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawStoreU64_ok_iff] at h1; subst h1
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawStoreU64_ok_iff] at h1; subst h1
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawStoreU64_ok_iff] at h1; subst h1
        rw [bind_ok_iff] at h; rcases h with ⟨_, _, h1, h⟩; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨_, rfl⟩
        rw [rawStoreU64_ok_iff] at h; rw [h]; rfl
      refine hStSp (hU8 _ _ _) (fun _ _ h => hStSp (hU8 _ _ _) (fun _ _ h =>
        hStSp (hU64 _ _ _) (fun _ _ h => hStSp (hPc _ _) (fun _ _ h =>
        hStSp (hU64 _ _ _) (fun _ _ h => hStSp (hU64 _ _ _) (fun _ _ h =>
        hStSp (hU64 _ _ _) (fun _ _ h => hStSp (hU64 _ _ _) (fun _ _ h =>
        hStSp (hU64 _ _ _) (fun _ _ h => hStSp (hU64 _ _ _) (fun _ _ h =>
        hStSp (hU64 _ _ _) (fun _ _ h => hStSp (hU8 _ _ _) (fun _ _ h => by
          rw [pure_ok_iff] at h; exact ⟨h.1, by rw [h.2]⟩) h) h) h) h) h) h) h) h) h) h) h) hWrites
    rw [hSlotEq.1]; exact ⟨hEmpLt, hSlotEq.2, hW s slot s' hWrites⟩

/-- Exact leg-slot postcondition of `Program.findOrAllocLegSlot`:
    either reuses an existing active slot for `mid` (`s' = s`), OR initializes a previously
    inactive slot (`active = 0`) with `active = 1`, `side = SIDE_FLAT`, `marketId = mid`, `rawBasis = 0`. -/
theorem findOrAllocLegSlot_leg_props (fData mktKey mid slot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData)
    (hok : Program.findOrAllocLegSlot fData mktKey mid s = .ok slot s') :
    let lp := Program.legPtrAt fData slot
    slot.toNat < 8 ∧
    s'.readU8 (lp + LegOff.active) ≠ 0 ∧
    s'.readU64 (lp + LegOff.marketId) = mid ∧
    (s' = s ∨ (s.readU8 (lp + LegOff.active) = 0 ∧
      s'.readU8 (lp + LegOff.side) = SIDE_FLAT ∧
      s'.readU64 (lp + LegOff.rawBasis) = 0)) := by
  unfold Program.findOrAllocLegSlot at hok
  rcases bind_pureM_ok (findLegLoop_pure fData mid 0) hok with ⟨ex, hFind, hRest⟩
  by_cases hEx : ex < MAX_LEGS
  · simp only [hEx, ↓reduceIte] at hRest
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hRest with ⟨_, _, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    have hLt : slot.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hEx
    have ⟨_, hAct, hMid⟩ := findLegLoop_found fData mid 0 slot s s hFind hLt
    exact ⟨hLt, hAct, hMid, Or.inl rfl⟩
  · simp only [hEx, ↓reduceIte] at hRest
    have hRest := bind_loadU8_ok hRest
    rcases bind_pureM_ok (findEmptySlotLoop_pure fData 0) hRest with ⟨emp, hEmpF, hRest2⟩
    have ⟨hEmpLtB, hWrites⟩ := bind_require_ok hRest2
    have hEmpLt : emp.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmpLtB)
    have ⟨_, hPreAct0⟩ := findEmptySlotLoop_found fData 0 emp s s hEmpF hEmpLt
    have hLpV := legPtrAt_spanValid hf hEmpLt
    have hHdrV : SpanValid fData PflOff.headerSize :=
      ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
    have hDisjHdrLp := legPtrAt_disj_hdr hf hEmpLt
    let lp := Program.legPtrAt fData emp
    have hNW : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat → 0 < w.toNat →
        (lp + off).toNat + w.toNat ≤ 2 ^ 64 := fun off w hf' hw => (hLpV.off_noWrap hf' hw).2.1
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s1, hW1, hWrites⟩; rw [storeU8_ok_iff] at hW1; subst s1
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s2, hW2, hWrites⟩; rw [storeU8_ok_iff] at hW2; subst s2
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s3, hW3, hWrites⟩; rw [storeU64_ok_iff] at hW3; subst s3
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s4, hW4, hWrites⟩
    have hW4Out := WritesWithin.pubkeyCopy (lp + LegOff.market) mktKey (hNW LegOff.market 32 (by decide) (by decide)) _ _ _ hW4
    rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, s5, hW5, hWrites⟩; rw [storeU64_ok_iff] at hW5; subst s5
    have hTailW : WritesWithin (fun x =>
        inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.posPnl) 8 x ∨
        inSpan (lp + LegOff.cachedMm) 8 x ∨ inSpan (lp + LegOff.cachedIm) 8 x ∨
        inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x ∨
        inSpan (fData + PflOff.legCount) 1 x)
        (do
          storeU64 lp LegOff.entryK K_ZERO
          storeU64 lp LegOff.posPnl 0
          storeU64 lp LegOff.cachedMm 0
          storeU64 lp LegOff.cachedIm 0
          storeU64 lp LegOff.lastRefreshSlot 0
          storeU64 lp LegOff.lockedMm 0
          storeU8 fData PflOff.legCount (s.readU8 (fData + PflOff.legCount) + 1)
          return emp) :=
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inl h) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inl h)) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inl h))) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) (WritesWithin.storeU64 lp _ _ (hNW _ 8 (by decide) (by decide)))) fun _ =>
      WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) (WritesWithin.storeU8 fData _ _)) fun _ =>
      WritesWithin.pure _ emp
    have hTailMem := hTailW _ slot s' hWrites
    have hSlotEq : slot = emp := by
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [bind_ok_iff] at hWrites; rcases hWrites with ⟨_, _, _, hWrites⟩
      rw [pure_ok_iff] at hWrites; exact hWrites.1
    subst hSlotEq
    have hNotInTail : ∀ o w : UInt64, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.entryK, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.posPnl, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedMm, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedIm, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lastRefreshSlot, size := 8 } = true →
        ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
        ∀ x, inSpan (lp + o) w x →
          ¬ (inSpan (lp + LegOff.entryK) 8 x ∨ inSpan (lp + LegOff.posPnl) 8 x ∨
             inSpan (lp + LegOff.cachedMm) 8 x ∨ inSpan (lp + LegOff.cachedIm) 8 x ∨
             inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨ inSpan (lp + LegOff.lockedMm) 8 x ∨
             inSpan (fData + PflOff.legCount) 1 x) := fun o w hf' d1 d2 d3 d4 d5 d6 x hx => by
      rintro (h | h | h | h | h | h | h)
      · exact spanValid_field_disj hLpV hf' (by decide) d1 hx h
      · exact spanValid_field_disj hLpV hf' (by decide) d2 hx h
      · exact spanValid_field_disj hLpV hf' (by decide) d3 hx h
      · exact spanValid_field_disj hLpV hf' (by decide) d4 hx h
      · exact spanValid_field_disj hLpV hf' (by decide) d5 hx h
      · exact spanValid_field_disj hLpV hf' (by decide) d6 hx h
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
    have hIn1 : ∀ o : UInt64, inSpan (lp + o) 1 (lp + o) := fun o =>
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    have hRaw' : s'.readU64 (lp + LegOff.rawBasis) = 0 := by
      have h1 := readU64_eq_of_memEqRange (hNW LegOff.rawBasis 8 (by decide) (by decide)) fun x hx =>
        hTailMem x (hNotInTail LegOff.rawBasis 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x hx)
      rw [h1, SvmState.readU64_writeU64_same]
    have hMid' : s'.readU64 (lp + LegOff.marketId) = mid := by
      have h1 := readU64_eq_of_memEqRange (hNW LegOff.marketId 8 (by decide) (by decide)) fun x hx =>
        hTailMem x (hNotInTail LegOff.marketId 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x hx)
      have h2 := readU64_eq_of_memEqRange (hNW LegOff.marketId 8 (by decide) (by decide)) fun x hx =>
        mem_writeU64_outside_span s4 (lp + LegOff.rawBasis) x 0 (hNW LegOff.rawBasis 8 (by decide) (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
      have h3 := readU64_eq_of_memEqRange (hNW LegOff.marketId 8 (by decide) (by decide)) fun x hx =>
        hW4Out x (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
      rw [h1, h2, h3, SvmState.readU64_writeU64_same]
    have hSide' : s'.readU8 (lp + LegOff.side) = SIDE_FLAT := by
      have h1 : s'.readU8 (lp + LegOff.side) = (s4.writeU64 (lp + LegOff.rawBasis) 0).readU8 (lp + LegOff.side) :=
        DoStep.readU8_eq_of_mem_eq_outside hTailMem (hNotInTail LegOff.side 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (hIn1 _))
      have h2 : (s4.writeU64 (lp + LegOff.rawBasis) 0).readU8 (lp + LegOff.side) = s4.readU8 (lp + LegOff.side) :=
        mem_writeU64_outside_span s4 _ _ 0 (hNW LegOff.rawBasis 8 (by decide) (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      have h3 : s4.readU8 (lp + LegOff.side) =
          (((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).writeU64 (lp + LegOff.marketId) mid).readU8 (lp + LegOff.side) :=
        hW4Out _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      have h4 : (((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).writeU64 (lp + LegOff.marketId) mid).readU8 (lp + LegOff.side) =
          ((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).readU8 (lp + LegOff.side) :=
        mem_writeU64_outside_span _ _ _ mid (hNW LegOff.marketId 8 (by decide) (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      rw [h1, h2, h3, h4]; exact mem_writeU8_same _ _ _
    have hAct' : s'.readU8 (lp + LegOff.active) = 1 := by
      have h1 : s'.readU8 (lp + LegOff.active) = (s4.writeU64 (lp + LegOff.rawBasis) 0).readU8 (lp + LegOff.active) :=
        DoStep.readU8_eq_of_mem_eq_outside hTailMem (hNotInTail LegOff.active 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (hIn1 _))
      have h2 : (s4.writeU64 (lp + LegOff.rawBasis) 0).readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) :=
        mem_writeU64_outside_span s4 _ _ 0 (hNW LegOff.rawBasis 8 (by decide) (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      have h3 : s4.readU8 (lp + LegOff.active) =
          (((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).writeU64 (lp + LegOff.marketId) mid).readU8 (lp + LegOff.active) :=
        hW4Out _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      have h4 : (((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).writeU64 (lp + LegOff.marketId) mid).readU8 (lp + LegOff.active) =
          ((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).readU8 (lp + LegOff.active) :=
        mem_writeU64_outside_span _ _ _ mid (hNW LegOff.marketId 8 (by decide) (by decide))
          (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      have h5 : ((s.writeU8 (lp + LegOff.active) 1).writeU8 (lp + LegOff.side) SIDE_FLAT).readU8 (lp + LegOff.active) =
          (s.writeU8 (lp + LegOff.active) 1).readU8 (lp + LegOff.active) :=
        mem_writeU8_outside _ _ _ _ (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
      rw [h1, h2, h3, h4, h5]; exact mem_writeU8_same _ _ _
    exact ⟨hEmpLt, by rw [hAct']; decide, hMid', Or.inr ⟨hPreAct0, hSide', hRaw'⟩⟩

/-! ===========================================================================
    SECTION 2: KERNEL SPECS 1–6 (SHORTFALL, LOSER CREDIT, FIREWALL, REALIZE, FEE, DUST)
    =========================================================================== -/

/-! #### Kernel 1: `writeOffShortfall` (I3 Pure ADL — NEVER touches `mData.insurance`!) -/

theorem kernel_writeOffShortfall_spec (mData sf ret : UInt64) (allowBankrupt : Bool) (s s' : SvmState)
    (hok : Program.writeOffShortfall mData sf allowBankrupt s = .ok ret s') :
    memEqOutside s'.mem s.mem (inSpan (mData + MktOff.deficitMode) 1) ∧
    s'.stackSp = s.stackSp ∧ ret = sf ∧
    (sf = 0 → s' = s) ∧
    (sf ≠ 0 → allowBankrupt = true ∧ s' = s.writeU8 (mData + MktOff.deficitMode) 1) := by
  unfold Program.writeOffShortfall at hok
  by_cases h0 : sf = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
  · have hf : (sf == 0) = false := beq_false_of_ne h0
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
    cases allowBankrupt with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, bind_ok_iff] at hok
      rcases hok with ⟨_, _, hFail, _⟩; unfold SolanaM.fail at hFail; cases hFail
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, storeU8_ok_iff, pure_ok_iff] at hok
      rcases hok with ⟨_, _, rfl, rfl, hs'⟩; subst s'
      exact ⟨fun x hx => mem_writeU8_outside s _ x 1 hx, rfl, rfl, fun hz => absurd hz h0, fun _ => ⟨rfl, rfl⟩⟩

theorem writesWithin_writeOffShortfall (mData sf : UInt64) (allowBankrupt : Bool) :
    WritesWithin (inSpan (mData + MktOff.deficitMode) 1) (Program.writeOffShortfall mData sf allowBankrupt) :=
  fun s r s' hok => (kernel_writeOffShortfall_spec mData sf r allowBankrupt s s' hok).1

/-! #### Svm-Level Bounded Insurance Fronting Invariant -/

/-- Svm-level bounded insurance fronting invariant matching `Spec.ChainMktFrontingInv`. -/
def SvmMktFrontingInv (mData : Ptr) (s : SvmState) : Prop :=
  (s.readU16 (mData + MktOff.maxFrontBps)).toNat ≤ BPS_DEN.toNat ∧
  (s.readU64 (mData + MktOff.insFronted)).toNat * BPS_DEN.toNat ≤
    ((s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat) *
      (s.readU16 (mData + MktOff.maxFrontBps)).toNat

/-- Corollary: when `maxFrontBps = 0`, `SvmMktFrontingInv` immediately implies `insFronted = 0`. -/
theorem svmMktFrontingInv_zero_of_maxFrontZero {mData : Ptr} {s : SvmState}
    (hFr : SvmMktFrontingInv mData s)
    (hMax0 : s.readU16 (mData + MktOff.maxFrontBps) = 0) :
    s.readU64 (mData + MktOff.insFronted) = 0 := by
  have hF := hFr.2
  have hBps : BPS_DEN.toNat = 10_000 := rfl
  have h0 : (0 : UInt16).toNat = 0 := rfl
  have h064 : (0 : UInt64).toNat = 0 := rfl
  rw [hMax0, hBps, h0, Nat.mul_zero] at hF
  exact UInt64.toNat_inj.mp (by rw [h064]; omega)

/-- Helper: `SvmMktFrontingInv` is preserved whenever `maxFrontBps`, `insurance`, `insFronted` are unchanged. -/
theorem svmMktFrontingInv_of_fields_eq {mData : Ptr} {s s' : SvmState}
    (hMax : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps))
    (hIns : s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance))
    (hFr  : s'.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted)) :
    SvmMktFrontingInv mData s → SvmMktFrontingInv mData s' := by
  unfold SvmMktFrontingInv; rw [hMax, hIns, hFr]; exact id

/-- Helper: when `I + F`, `dI + F`, `maxFrontBps`, and `SvmMktFrontingInv` are preserved,
    `maxFrontBps = 0` implies `I' = I`, `F' = 0`, and `dI' = dI`. -/
theorem fronting_zero_preserves_ins {dData mData : Ptr} {s s' : SvmState}
    (hNav : (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
            (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat)
    (hDNav : (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
             (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat)
    (hMaxEq : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps))
    (hPres : SvmMktFrontingInv mData s → SvmMktFrontingInv mData s')
    (hMax0 : s.readU16 (mData + MktOff.maxFrontBps) = 0)
    (hFr : SvmMktFrontingInv mData s) :
    s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
    s'.readU64 (mData + MktOff.insFronted) = 0 ∧
    s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) := by
  have hF1 : s.readU64 (mData + MktOff.insFronted) = 0 :=
    svmMktFrontingInv_zero_of_maxFrontZero hFr hMax0
  have hF2 : s'.readU64 (mData + MktOff.insFronted) = 0 :=
    svmMktFrontingInv_zero_of_maxFrontZero (hPres hFr) (hMaxEq.trans hMax0)
  rw [hF1, hF2] at hNav hDNav
  exact ⟨UInt64.toNat_inj.mp (by omega), hF2, UInt64.toNat_inj.mp (by omega)⟩

/-! #### Kernel 2: `creditMarketFromLoser` (Senior `insFronted → I_m` Repay + `R_m` Credit) -/

def CreditLoserFootprint (dData mData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (dData + DexOff.totalInsurance) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x

theorem kernel_creditMarketFromLoser_spec (dData mData capDeb : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hok : Program.creditMarketFromLoser dData mData capDeb s = .ok () s') :
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let repay := min capDeb.toNat mF1
    memEqOutside s'.mem s.mem (CreditLoserFootprint dData mData) ∧ s'.stackSp = s.stackSp ∧
    mF2 + repay = mF1 ∧
    mI2 = mI1 + repay ∧
    dI2 = dI1 + repay ∧
    mR2 = mR1 + (capDeb.toNat - repay) ∧
    dR2 = dR1 + (capDeb.toNat - repay) ∧
    mI2 + mF2 = mI1 + mF1 ∧
    dI2 + mF2 = dI1 + mF1 ∧
    mR2 + mF1 = mR1 + mF2 + capDeb.toNat ∧
    dI2 + dR2 = dI1 + dR1 + capDeb.toNat ∧
    (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s') := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.creditMarketFromLoser at hok
  have hok := bind_loadU64_ok hok
  let fronted := s.readU64 (mData + MktOff.insFronted)
  have hFrDef : fronted.toNat = (s.readU64 (mData + MktOff.insFronted)).toNat := rfl
  let repay := if capDeb < fronted then capDeb else fronted
  have hRepNat : repay.toNat = min capDeb.toNat fronted.toNat := by
    change (if capDeb < fronted then capDeb else fronted).toNat = _
    by_cases h : capDeb < fronted
    · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · simp only [h, ↓reduceIte]; have : ¬ capDeb.toNat < fronted.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  rcases do_if3_jp_ok hok with ⟨s1, hRepStep, hToRStep⟩
  have hS1 : memEqOutside s1.mem s.mem (fun x =>
      inSpan (mData + MktOff.insFronted) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
      inSpan (dData + DexOff.totalInsurance) 8 x) ∧
      s1.stackSp = s.stackSp ∧
      (s1.readU64 (mData + MktOff.insFronted)).toNat + repay.toNat = fronted.toNat ∧
      (s1.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat + repay.toNat ∧
      (s1.readU64 (dData + DexOff.totalInsurance)).toNat = (s.readU64 (dData + DexOff.totalInsurance)).toNat + repay.toNat := by
    change (if repay > 0 then (Program.subU64At mData MktOff.insFronted repay >>= fun _ =>
        Program.addU64At mData MktOff.insurance repay >>= fun _ =>
        Program.addU64At dData DexOff.totalInsurance repay) else pure ()) s = .ok () s1 at hRepStep
    by_cases hp : repay > 0
    · simp only [hp, ↓reduceIte, bind_ok_iff] at hRepStep
      rcases hRepStep with ⟨_, sa, hSubF, _, sb, hAddMI, hAddDI⟩
      have ⟨hMF, hSpF, hRF⟩ := subU64At_step hm (by decide) hSubF
      have ⟨hMI, hSpI, hRI, hRDI⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM)
        ((bind_ok_iff _ _ () sa s1).mpr ⟨(), sb, hAddMI, hAddDI⟩)
      have hReadMI : sa.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx =>
          hMF x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hReadDI : sa.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) :=
        readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
          hMF x (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
      have hReadF1 : s1.readU64 (mData + MktOff.insFronted) = sa.readU64 (mData + MktOff.insFronted) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.insFronted (by decide)) fun x hx =>
          hMI x (by rintro (h | h)
                    · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                    · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
      rw [hReadMI] at hRI; rw [hReadDI] at hRDI
      exact ⟨fun x hx => by rw [hMI x (by rintro (h | h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr h))),
                                hMF x (fun h => hx (Or.inl h))],
        hSpI.trans hSpF, by rw [hReadF1]; exact hRF, hRI, hRDI⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at hRepStep; rcases hRepStep with ⟨_, hs1⟩; subst s1
      have h0 : repay.toNat = 0 := by have : ¬ 0 < repay.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by omega, by omega, by omega⟩
  let toR := capDeb - repay
  have hToRNat : toR.toNat = capDeb.toNat - repay.toNat := u64_sub_toNat_noWrap (by omega)
  have hS2 : memEqOutside s'.mem s1.mem (fun x =>
      inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x) ∧
      s'.stackSp = s1.stackSp ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat = (s1.readU64 (mData + MktOff.realizedPool)).toNat + toR.toNat ∧
      (s'.readU64 (dData + DexOff.totalResidual)).toNat = (s1.readU64 (dData + DexOff.totalResidual)).toNat + toR.toNat := by
    change (if toR > 0 then (do Program.addU64At mData MktOff.realizedPool toR; Program.addU64At dData DexOff.totalResidual toR) else pure ()) s1 = .ok () s' at hToRStep
    by_cases hp : toR > 0
    · simp only [hp, ↓reduceIte] at hToRStep
      exact pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hToRStep
    · simp only [hp, ↓reduceIte, pure_ok_iff] at hToRStep; rcases hToRStep with ⟨_, hs'⟩; subst s'
      have h0 : toR.toNat = 0 := by have : ¬ 0 < toR.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by omega, by omega⟩
  have hMOut : memEqOutside s'.mem s.mem (CreditLoserFootprint dData mData) := fun x hx => by
    rw [hS2.1 x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr h))))),
        hS1.1 x (by rintro (h | h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))))]
  have hS1mR : s1.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx =>
      hS1.1 x (by rintro (h | h | h)
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
  have hS1dR : s1.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) :=
    readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx =>
      hS1.1 x (by rintro (h | h | h)
                  · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
                  · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
                  · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
  have hS2mF : s'.readU64 (mData + MktOff.insFronted) = s1.readU64 (mData + MktOff.insFronted) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.insFronted (by decide)) fun x hx =>
      hS2.1 x (by rintro (h | h)
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
  have hS2mI : s'.readU64 (mData + MktOff.insurance) = s1.readU64 (mData + MktOff.insurance) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx =>
      hS2.1 x (by rintro (h | h)
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
  have hS2dI : s'.readU64 (dData + DexOff.totalInsurance) = s1.readU64 (dData + DexOff.totalInsurance) :=
    readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
      hS2.1 x (by rintro (h | h)
                  · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
                  · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
  have hMaxEq : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMOut fun x hx hr => by
      rcases hr with h | h | h | h | h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
  have hF2e := hS1.2.2.1; rw [← hS2mF] at hF2e
  have hI2e := hS1.2.2.2.1; rw [← hS2mI] at hI2e
  have hDI2e := hS1.2.2.2.2; rw [← hS2dI] at hDI2e
  have hR2e := hS2.2.2.1; rw [hS1mR] at hR2e
  have hDR2e := hS2.2.2.2; rw [hS1dR] at hDR2e
  dsimp only
  refine ⟨hMOut, hS2.2.1.trans hS1.2.1,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun hFr => ?_⟩
  unfold SvmMktFrontingInv at hFr ⊢
  rw [hMaxEq]
  refine ⟨hFr.1, ?_⟩
  have hNavEq : (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
      (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := by omega
  rw [hNavEq]
  exact Nat.le_trans (Nat.mul_le_mul_right BPS_DEN.toNat (by omega)) hFr.2

/-! #### Kernel 3: `settleFirewallLoss` (P1 Firewall Inequality + P4 Pure-`Nat` Identity + 4-Bucket + Fronting) -/

def SettleFirewallFootprint (dData mData fData lp : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalInsurance) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
    inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (mData + MktOff.deficitMode) 1 x

theorem kernel_settleFirewallLoss_spec (dData mData fData lp posPnl loss posPnl' sf : UInt64)
    (allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (slotIdx : UInt64) (hIdx : slotIdx.toNat < 8) (hLpEq : lp = Program.legPtrAt fData slotIdx)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hok : Program.settleFirewallLoss dData mData fData lp posPnl loss allowBankrupt s = .ok (posPnl', sf) s') :
    let freeCap1 := (s.readU64 (fData + PflOff.capital)).toNat
    let totLock1 := (s.readU64 (fData + PflOff.totalLockedMm)).toNat
    let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
    let freeCap2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let totLock2 := (s'.readU64 (fData + PflOff.totalLockedMm)).toNat
    let dC1 := (s.readU64 (dData + DexOff.totalCapital)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let capDeb := (freeCap1 - freeCap2) + (totLock1 - totLock2)
    memEqOutside s'.mem s.mem (SettleFirewallFootprint dData mData fData lp) ∧ s'.stackSp = s.stackSp ∧
    dC2 + capDeb = dC1 ∧ dI2 + dR2 = dI1 + dR1 + capDeb ∧ dC2 + dI2 + dR2 = dC1 + dI1 + dR1 ∧
    mI2 + mF2 = mI1 + mF1 ∧ dI2 + mF2 = dI1 + mF1 ∧
    sf.toNat ≤ loss.toNat - posPnl.toNat - legLock1 ∧
    capDeb ≤ freeCap1 + legLock1 ∧ capDeb ≤ loss.toNat ∧
    freeCap2 + totLock2 + capDeb = freeCap1 + totLock1 ∧
    (freeCap1 + totLock1) - (freeCap1 + legLock1) ≤ freeCap2 + totLock2 ∧
    mP2 + mR1 + mF2 + loss.toNat = mP1 + mR2 + mF1 + sf.toNat ∧
    posPnl'.toNat = posPnl.toNat - min loss.toNat posPnl.toNat ∧
    (sf = 0 → s'.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode)) ∧
    (sf ≠ 0 → allowBankrupt = true ∧ s'.readU8 (mData + MktOff.deficitMode) = 1) ∧
    (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s') ∧
    (s.readU16 (mData + MktOff.maxFrontBps) = 0 → SvmMktFrontingInv mData s →
      s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
      s'.readU64 (mData + MktOff.insFronted) = 0 ∧
      s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance)) := by
  subst hLpEq
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hL : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold spansDisjoint at hDF ⊢; rcases hDF with h | h <;> omega
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hL : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have : PflOff.size.toNat = 976 := rfl; have : PflOff.legStride.toNat = 104 := rfl
    unfold spansDisjoint at hMF ⊢; rcases hMF with h | h <;> omega
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := (hLpV.off_noWrap (off := LegOff.lockedMm) (w := 8) (by decide) (by decide)).2.1
  unfold Program.settleFirewallLoss at hok
  let pnlBurned := if loss < posPnl then loss else posPnl
  have hPB : pnlBurned.toNat = min loss.toNat posPnl.toNat := by
    change (if loss < posPnl then loss else posPnl).toNat = _
    by_cases h : loss < posPnl
    · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · simp only [h, ↓reduceIte]; have : ¬ loss.toNat < posPnl.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  -- Step 1: pnlBurned
  rcases do_if_jp_ok hok with ⟨s1, h1, hok⟩
  have hS1 : memEqOutside s1.mem s.mem (inSpan (mData + MktOff.totalPosPnl) 8) ∧ s1.stackSp = s.stackSp ∧
      (s1.readU64 (mData + MktOff.totalPosPnl)).toNat + pnlBurned.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
    change (if pnlBurned > 0 then Program.subU64At mData MktOff.totalPosPnl pnlBurned else pure ()) s = .ok () s1 at h1
    by_cases hp : pnlBurned > 0
    · simp only [hp, ↓reduceIte] at h1; exact subU64At_step hm (by decide) h1
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h1; rcases h1 with ⟨_, hs1⟩; subst s1
      have h0 : pnlBurned.toNat = 0 := by have : ¬ 0 < pnlBurned.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by omega⟩
  -- Step 2: freeDeb
  have hok := bind_loadU64_ok hok
  have hFree1 : s1.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
    readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
      hS1.1 x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
  let rem1 := loss - pnlBurned
  let freeDeb := if rem1 < s1.readU64 (fData + PflOff.capital) then rem1 else s1.readU64 (fData + PflOff.capital)
  have hRem1 : rem1.toNat = loss.toNat - pnlBurned.toNat := u64_sub_toNat_noWrap (by omega)
  have hFD : freeDeb.toNat = min rem1.toNat (s.readU64 (fData + PflOff.capital)).toNat := by
    change (if rem1 < s1.readU64 (fData + PflOff.capital) then rem1 else s1.readU64 (fData + PflOff.capital)).toNat = _
    rw [hFree1]
    by_cases h : rem1 < s.readU64 (fData + PflOff.capital)
    · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · simp only [h, ↓reduceIte]; have : ¬ rem1.toNat < (s.readU64 (fData + PflOff.capital)).toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  rcases do_if_jp_ok hok with ⟨s2, h2, hok⟩
  have hS2 : memEqOutside s2.mem s1.mem (inSpan (fData + PflOff.capital) 8) ∧ s2.stackSp = s1.stackSp ∧
      (s2.readU64 (fData + PflOff.capital)).toNat + freeDeb.toNat = (s.readU64 (fData + PflOff.capital)).toNat := by
    change (if freeDeb > 0 then storeU64 fData PflOff.capital (s1.readU64 (fData + PflOff.capital) - freeDeb) else pure ()) s1 = .ok () s2 at h2
    by_cases hp : freeDeb > 0
    · simp only [hp, ↓reduceIte, storeU64_ok_iff] at h2; subst h2
      have hNW := hNW_F PflOff.capital (by decide)
      exact ⟨fun x hx => mem_writeU64_outside_span s1 _ x _ hNW hx, rfl,
        by rw [SvmState.readU64_writeU64_same, hFree1, u64_sub_toNat_noWrap (by omega)]; omega⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h2; rcases h2 with ⟨_, hs2⟩; subst s2
      have h0 : freeDeb.toNat = 0 := by have : ¬ 0 < freeDeb.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by rw [hFree1]; omega⟩
  -- Step 3: lockDeb
  have hok := bind_loadU64_ok hok
  have hLock1 : s2.readU64 (lp + LegOff.lockedMm) = s.readU64 (lp + LegOff.lockedMm) :=
    readU64_eq_of_memEqRange hNW_L fun x hx => by
      rw [hS2.1 x (fun hxF => not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hx)
        (hHdrV.inSpan_sub (by decide) hxF)),
        hS1.1 x (spanValid_disj_other_acct hLpV hm (by decide) (by decide) (spansDisjoint_symm hDisjMLp) hx)]
  have hTotLock1 : s2.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => by
      rw [hS2.1 x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx),
          hS1.1 x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)]
  let rem2 := rem1 - freeDeb
  let lockDeb := if rem2 < s2.readU64 (lp + LegOff.lockedMm) then rem2 else s2.readU64 (lp + LegOff.lockedMm)
  have hRem2 : rem2.toNat = rem1.toNat - freeDeb.toNat := u64_sub_toNat_noWrap (by omega)
  have hLD : lockDeb.toNat = min rem2.toNat (s.readU64 (lp + LegOff.lockedMm)).toNat := by
    change (if rem2 < s2.readU64 (lp + LegOff.lockedMm) then rem2 else s2.readU64 (lp + LegOff.lockedMm)).toNat = _
    rw [hLock1]
    by_cases h : rem2 < s.readU64 (lp + LegOff.lockedMm)
    · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · simp only [h, ↓reduceIte]; have : ¬ rem2.toNat < (s.readU64 (lp + LegOff.lockedMm)).toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
  rcases do_if2_jp_ok hok with ⟨s3, h3, hok⟩
  have hS3 : memEqOutside s3.mem s2.mem (fun x => inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x) ∧
      s3.stackSp = s2.stackSp ∧
      (s3.readU64 (fData + PflOff.totalLockedMm)).toNat + lockDeb.toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    change (if lockDeb > 0 then (storeU64 lp LegOff.lockedMm (s2.readU64 (lp + LegOff.lockedMm) - lockDeb) >>= fun _ => Program.subU64At fData PflOff.totalLockedMm lockDeb) else pure ()) s2 = .ok () s3 at h3
    by_cases hp : lockDeb > 0
    · simp only [hp, ↓reduceIte, bind_ok_iff, storeU64_ok_iff] at h3
      rcases h3 with ⟨_, s2a, rfl, hSubT⟩
      have ⟨hMT, hSpT, hRT⟩ := subU64At_step hf (by decide) hSubT
      have hReadT : (s2.writeU64 (lp + LegOff.lockedMm) (s2.readU64 (lp + LegOff.lockedMm) - lockDeb)).readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
        rw [readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
          mem_writeU64_outside_span s2 _ x _ hNW_L (fun hxL => not_inSpan_of_spansDisjoint hDisjHdrLp
            (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)), hTotLock1]
      rw [hReadT] at hRT
      exact ⟨fun x hx => by rw [hMT x (fun h => hx (Or.inr h)), mem_writeU64_outside_span s2 _ x _ hNW_L (fun h => hx (Or.inl h))],
        hSpT, hRT⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h3; rcases h3 with ⟨_, hs3⟩; subst s3
      have h0 : lockDeb.toNat = 0 := by have : ¬ 0 < lockDeb.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by rw [hTotLock1]; omega⟩
  -- Step 4: writeOffShortfall
  rw [bind_ok_iff] at hok; rcases hok with ⟨sf1, s4, hWO, hok⟩
  have ⟨hWOm, hWOsp, hSfEq, hSf0, hSfNe⟩ := kernel_writeOffShortfall_spec mData (rem2 - lockDeb) sf1 allowBankrupt s3 s4 hWO
  -- Step 5: capDeb → subU64At dData.totalCapital + creditMarketFromLoser
  rcases do_if2_jp_ok hok with ⟨s5, h5, hRet⟩
  rw [pure_ok_iff] at hRet; rcases hRet with ⟨hPair, hs'⟩; subst s'; injection hPair with hPeq hSfeq; subst hPeq; subst hSfeq
  have hCapNat : (freeDeb + lockDeb).toNat = freeDeb.toNat + lockDeb.toNat :=
    u64_add_toNat_noWrap (by have := loss.toNat_lt; omega)
  have hS4Out : memEqOutside s4.mem s.mem (fun x =>
      inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨
      inSpan (lp + LegOff.lockedMm) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
      inSpan (mData + MktOff.deficitMode) 1 x) := fun x hx => by
    rw [hWOm x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr h))))),
        hS3.1 x (fun h => by rcases h with h | h; exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        hS2.1 x (fun h => hx (Or.inr (Or.inl h))), hS1.1 x (fun h => hx (Or.inl h))]
  have hS4D : ∀ off : UInt64, off.toNat + 8 ≤ DexOff.size.toNat → s4.readU64 (dData + off) = s.readU64 (dData + off) :=
    fun off hf' => readU64_eq_of_memEqRange (hNW_D off hf') fun x hx => hS4Out x (by
      rintro (h | h | h | h | h)
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
      · exact spanValid_disj_other_acct hd hLpV hf' (by decide) hDisjDLp hx h
      · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h)
  have hS4M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.deficitMode, size := 1 } = true →
      s4.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 =>
    readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hS4Out x (by
      rintro (h | h | h | h | h)
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hLpV hf' (by decide) hDisjMLp hx h
      · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h)
  have hS4mR := hS4M MktOff.realizedPool (by decide) (by decide) (by decide)
  have hS4mI := hS4M MktOff.insurance (by decide) (by decide) (by decide)
  have hS4mF := hS4M MktOff.insFronted (by decide) (by decide) (by decide)
  have hS4Max : s4.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hS4Out fun x hx hr => by
      rcases hr with h | h | h | h | h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hLpV (by decide) (by decide) hDisjMLp hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
  have hS5 : memEqOutside s5.mem s4.mem (fun x => inSpan (dData + DexOff.totalCapital) 8 x ∨ CreditLoserFootprint dData mData x) ∧
      s5.stackSp = s4.stackSp ∧
      (s5.readU64 (dData + DexOff.totalCapital)).toNat + (freeDeb + lockDeb).toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (s5.readU64 (dData + DexOff.totalInsurance)).toNat + (s5.readU64 (dData + DexOff.totalResidual)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat + (freeDeb + lockDeb).toNat ∧
      (s5.readU64 (mData + MktOff.insurance)).toNat + (s5.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
      (s5.readU64 (dData + DexOff.totalInsurance)).toNat + (s5.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
      (s5.readU64 (mData + MktOff.realizedPool)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.realizedPool)).toNat + (s5.readU64 (mData + MktOff.insFronted)).toNat + (freeDeb + lockDeb).toNat ∧
      (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s5) := by
    change (if freeDeb + lockDeb > 0 then (Program.subU64At dData DexOff.totalCapital (freeDeb + lockDeb) >>= fun _ => Program.creditMarketFromLoser dData mData (freeDeb + lockDeb)) else pure ()) s4 = .ok () s5 at h5
    by_cases hp : freeDeb + lockDeb > 0
    · simp only [hp, ↓reduceIte, bind_ok_iff] at h5; rcases h5 with ⟨_, s4a, hSubC, hCred⟩
      have ⟨hMC, hSpC, hRC⟩ := subU64At_step hd (by decide) hSubC
      have ⟨hML, hSpL, _, _, _, _, _, hNavL, hDNavL, hMRFL, hDIRL, hFrL⟩ :=
        kernel_creditMarketFromLoser_spec dData mData (freeDeb + lockDeb) s4a s5 hd hm hDM hCred
      have hC' : s5.readU64 (dData + DexOff.totalCapital) = s4a.readU64 (dData + DexOff.totalCapital) :=
        readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => hML x (by
          rintro (h | h | h | h | h)
          · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
          · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
          · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
          · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
      have hD4a : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
          s4a.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' hdj => by
        rw [readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMC x (spanValid_field_disj hd hf' (by decide) hdj hx), hS4D o hf']
      have hM4a : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          s4a.readU64 (mData + o) = s4.readU64 (mData + o) := fun o hf' =>
        readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMC x (spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx)
      have hMax4a : s4a.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
        rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMC
              (fun x hx => spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx), hS4Max]
      rw [hS4D _ (by decide)] at hRC
      rw [hD4a DexOff.totalInsurance (by decide) (by decide), hD4a DexOff.totalResidual (by decide) (by decide)] at hDIRL
      rw [hD4a DexOff.totalInsurance (by decide) (by decide), hM4a MktOff.insFronted (by decide), hS4mF] at hDNavL
      rw [hM4a MktOff.insurance (by decide), hS4mI, hM4a MktOff.insFronted (by decide), hS4mF] at hNavL
      rw [hM4a MktOff.realizedPool (by decide), hS4mR, hM4a MktOff.insFronted (by decide), hS4mF] at hMRFL
      exact ⟨fun x hx => by rw [hML x (fun h => hx (Or.inr h)), hMC x (fun h => hx (Or.inl h))],
        hSpL.trans hSpC, by rw [hC']; exact hRC, hDIRL, hNavL, hDNavL, hMRFL,
        fun hFr => hFrL (svmMktFrontingInv_of_fields_eq hMax4a
          ((hM4a MktOff.insurance (by decide)).trans hS4mI)
          ((hM4a MktOff.insFronted (by decide)).trans hS4mF) hFr)⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h5; rcases h5 with ⟨_, hs5⟩; subst s5
      have h0 : (freeDeb + lockDeb).toNat = 0 := by have : ¬ 0 < (freeDeb + lockDeb).toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl,
        by rw [hS4D _ (by decide)]; omega,
        by rw [hS4D DexOff.totalInsurance (by decide), hS4D DexOff.totalResidual (by decide)]; omega,
        by rw [hS4mI, hS4mF],
        by rw [hS4D DexOff.totalInsurance (by decide), hS4mF],
        by rw [hS4mR, hS4mF]; omega,
        svmMktFrontingInv_of_fields_eq hS4Max hS4mI hS4mF⟩
  have hS5NotF : ∀ {o : UInt64}, o.toNat + 8 ≤ PflOff.size.toNat →
      s5.readU64 (fData + o) = s4.readU64 (fData + o) := fun {o} hf' =>
    readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hS5.1 x (by
      rintro (h | h | h | h | h | h)
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd hf' (by decide) (spansDisjoint_symm hDF) hx h)
  have hFree2 : s5.readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) := by
    rw [hS5NotF (by decide)]
    exact readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => by
      rw [hWOm x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx),
          hS3.1 x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx); exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h)]
  have hLock2 : s5.readU64 (fData + PflOff.totalLockedMm) = s3.readU64 (fData + PflOff.totalLockedMm) := by
    rw [hS5NotF (by decide)]
    exact readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
      hWOm x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
  have hPnl2 : s5.readU64 (mData + MktOff.totalPosPnl) = s1.readU64 (mData + MktOff.totalPosPnl) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx => by
      rw [hS5.1 x (by rintro (h | h | h | h | h | h)
                      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h),
          hWOm x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
          hS3.1 x (by rintro (h | h); exact spanValid_disj_other_acct hm hLpV (by decide) (by decide) hDisjMLp hx h; exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h),
          hS2.1 x (spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx)]
  have hInDef : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  have hDef2 : s5.readU8 (mData + MktOff.deficitMode) = s4.readU8 (mData + MktOff.deficitMode) :=
    hS5.1 _ (by rintro (h | h | h | h | h | h)
                · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h
                · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h
                · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h
                · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h
                · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h
                · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h)
  have hDef3 : s3.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
    unfold SvmState.readU8
    rw [hS3.1 _ (by rintro (h | h); exact spanValid_disj_other_acct hm hLpV (by decide) (by decide) hDisjMLp hInDef h; exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInDef h),
        hS2.1 _ (spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInDef),
        hS1.1 _ (spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef)]
  have hMax5 : s5.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
    rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hS5.1 (fun x hx hr => by
          rcases hr with h | h | h | h | h | h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hS4Max]
  have hSfNat : sf.toNat = rem2.toNat - lockDeb.toNat := by rw [hSfEq]; exact u64_sub_toNat_noWrap (by omega)
  have hF2e := hS2.2.2; have hL2e := hS3.2.2; have hP2e := hS1.2.2
  have hCapEq : ((s.readU64 (fData + PflOff.capital)).toNat - (s2.readU64 (fData + PflOff.capital)).toNat) +
      ((s.readU64 (fData + PflOff.totalLockedMm)).toNat - (s3.readU64 (fData + PflOff.totalLockedMm)).toNat) =
      (freeDeb + lockDeb).toNat := by omega
  dsimp only at *
  rw [hFree2, hLock2, hPnl2, hDef2]
  have hLpLockEq : (s.readU64 (lp + LegOff.lockedMm)).toNat =
      (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)).toNat := rfl
  have hPbEq : (if loss < posPnl then loss else posPnl).toNat = pnlBurned.toNat := rfl
  have ⟨hM5, hSp5, hC5, hIR5, hNav5, hDNav5, hMRF5, hFr5⟩ := hS5
  refine ⟨fun x hx => ?_, by rw [hSp5, hWOsp, hS3.2.1, hS2.2.1, hS1.2.1],
    by rw [hCapEq]; exact hC5, by rw [hCapEq]; exact hIR5, by omega,
    hNav5, hDNav5,
    by rw [← hLpLockEq]; omega, by rw [← hLpLockEq]; omega, by omega, by omega,
    by rw [← hLpLockEq]; omega,
    by omega, by rw [u64_sub_toNat_noWrap (by rw [hPbEq]; omega), hPbEq, hPB], ?_, ?_, hFr5,
    fronting_zero_preserves_ins hNav5 hDNav5 hMax5 hFr5⟩
  · rw [hM5 x (by rintro (h | h | h | h | h | h)
                  · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                  · exact hx (Or.inr (Or.inr (Or.inl h)))
                  · exact hx (Or.inr (Or.inl h))
                  · exact hx (Or.inl h)
                  · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
                  · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))),
        hS4Out x (by rintro (h | h | h | h | h)
                     · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
                     · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
                     · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                     · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                     · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))]
  · intro h0; rw [hSf0 (by rw [← hSfEq]; exact h0), hDef3]
  · intro hne; rcases hSfNe (by rw [← hSfEq]; exact hne) with ⟨hAb, hWr⟩
    exact ⟨hAb, by rw [hWr]; exact mem_writeU8_same s3 _ 1⟩

/-! #### Kernel 4a & 4b: `realizeFrontedPnl` & `realizeWinnerPnl` (U7 Escrow + Bounded Fronting + P4 + 4-Bucket) -/

def RealizeFrontedFootprint (dData mData fData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalInsurance) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨
    inSpan (fData + PflOff.capital) 8 x

theorem kernel_realizeFrontedPnl_spec (dData mData fData posPnl rPool totPnl availIns ret : UInt64)
    (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hok : Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns s = .ok ret s') :
    let dC1 := (s.readU64 (dData + DexOff.totalCapital)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let fC1 := (s.readU64 (fData + PflOff.capital)).toNat
    let fC2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let pay := fC2 - fC1
    memEqOutside s'.mem s.mem (RealizeFrontedFootprint dData mData fData) ∧
    s'.stackSp = s.stackSp ∧
    (ret = 0 ∨ ret = posPnl) ∧
    fC1 ≤ fC2 ∧ pay = posPnl.toNat - ret.toNat ∧
    dC2 = dC1 + pay ∧
    dC2 + dI2 + dR2 = dC1 + dI1 + dR1 ∧
    mI2 + mF2 = mI1 + mF1 ∧
    dI2 + mF2 = dI1 + mF1 ∧
    mP2 + mR1 + mF2 = mP1 + mR2 + mF1 ∧
    mF1 ≤ mF2 ∧ mF2 ≤ mF1 + availIns.toNat ∧
    (ret ≠ 0 → s' = s) ∧
    s'.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  unfold Program.realizeFrontedPnl at hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨totAvail, hAdd, hok⟩
  rw [checkedAdd64_ok_iff] at hAdd
  rcases hAdd with ⟨hNoOv, _, hTotAvNat, _⟩
  by_cases hCond : (decide (totAvail ≥ totPnl) && decide (posPnl ≤ totPnl)) = true
  · simp only [hCond, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    have hGeTot : totPnl.toNat ≤ totAvail.toNat := UInt64.le_iff_toNat_le.mp hCond.1
    have hLeTot : posPnl.toNat ≤ totPnl.toNat := UInt64.le_iff_toNat_le.mp hCond.2
    let fromR := if posPnl < rPool then posPnl else rPool
    let fromIns := posPnl - fromR
    have hFromRNat : fromR.toNat = min posPnl.toNat rPool.toNat := by
      change (if posPnl < rPool then posPnl else rPool).toNat = _
      by_cases h : posPnl < rPool
      · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
      · simp only [h, ↓reduceIte]; have : ¬ posPnl.toNat < rPool.toNat := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h'); omega
    have hFromInsNat : fromIns.toNat = posPnl.toNat - fromR.toNat := u64_sub_toNat_noWrap (by omega)
    have hFromInsLe : fromIns.toNat ≤ availIns.toNat := by omega
    rcases do_if2_jp_ok hok with ⟨s1, hStepR, hok⟩
    rcases do_if3_jp_ok hok with ⟨s2, hStepI, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3a, hAddF, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hAddC, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hSubP, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    -- Step 1: fromR from mData.realizedPool & dData.totalResidual
    have hS1 : memEqOutside s1.mem s.mem (fun x =>
        inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x) ∧
        s1.stackSp = s.stackSp ∧
        (s1.readU64 (mData + MktOff.realizedPool)).toNat + fromR.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
        (s1.readU64 (dData + DexOff.totalResidual)).toNat + fromR.toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat := by
      change (if fromR > 0 then (Program.subU64At mData MktOff.realizedPool fromR >>= fun _ => Program.subU64At dData DexOff.totalResidual fromR) else pure ()) s = .ok () s1 at hStepR
      by_cases hp : fromR > 0
      · simp only [hp, ↓reduceIte] at hStepR
        exact pair_sub_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hStepR
      · simp only [hp, ↓reduceIte, pure_ok_iff] at hStepR; rcases hStepR with ⟨_, hs1⟩; subst s1
        have h0 : fromR.toNat = 0 := by have : ¬ 0 < fromR.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
        exact ⟨memEqOutside_refl _ _, rfl, by omega, by omega⟩
    -- Step 2: fromIns from mData.insurance & dData.totalInsurance to mData.insFronted
    have hS2 : memEqOutside s2.mem s1.mem (fun x =>
        inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (dData + DexOff.totalInsurance) 8 x ∨
        inSpan (mData + MktOff.insFronted) 8 x) ∧
        s2.stackSp = s1.stackSp ∧
        (s2.readU64 (mData + MktOff.insurance)).toNat + fromIns.toNat = (s1.readU64 (mData + MktOff.insurance)).toNat ∧
        (s2.readU64 (dData + DexOff.totalInsurance)).toNat + fromIns.toNat = (s1.readU64 (dData + DexOff.totalInsurance)).toNat ∧
        (s2.readU64 (mData + MktOff.insFronted)).toNat = (s1.readU64 (mData + MktOff.insFronted)).toNat + fromIns.toNat := by
      change (if fromIns > 0 then (Program.subU64At mData MktOff.insurance fromIns >>= fun _ =>
          Program.subU64At dData DexOff.totalInsurance fromIns >>= fun _ =>
          Program.addU64At mData MktOff.insFronted fromIns) else pure ()) s1 = .ok () s2 at hStepI
      by_cases hp : fromIns > 0
      · simp only [hp, ↓reduceIte, bind_ok_iff] at hStepI
        rcases hStepI with ⟨_, sa, hSubMI, _, sb, hSubDI, hAddF'⟩
        have ⟨hMI, hSpI, hRI, hRDI⟩ := pair_sub_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM)
          ((bind_ok_iff _ _ () s1 sb).mpr ⟨(), sa, hSubMI, hSubDI⟩)
        have ⟨hMF, hSpF, hRF⟩ := addU64At_step hm (by decide) hAddF'
        have hReadF : sb.readU64 (mData + MktOff.insFronted) = s1.readU64 (mData + MktOff.insFronted) :=
          readU64_eq_of_memEqRange (hNW_M MktOff.insFronted (by decide)) fun x hx =>
            hMI x (by rintro (h | h)
                      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
        have hReadMI2 : s2.readU64 (mData + MktOff.insurance) = sb.readU64 (mData + MktOff.insurance) :=
          readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx =>
            hMF x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
        have hReadDI2 : s2.readU64 (dData + DexOff.totalInsurance) = sb.readU64 (dData + DexOff.totalInsurance) :=
          readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
            hMF x (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
        rw [hReadF] at hRF
        exact ⟨fun x hx => by rw [hMF x (fun h => hx (Or.inr (Or.inr h))),
                                  hMI x (by rintro (h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)))],
          hSpF.trans hSpI, by rw [hReadMI2]; exact hRI, by rw [hReadDI2]; exact hRDI, hRF⟩
      · simp only [hp, ↓reduceIte, pure_ok_iff] at hStepI; rcases hStepI with ⟨_, hs2⟩; subst s2
        have h0 : fromIns.toNat = 0 := by have : ¬ 0 < fromIns.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
        exact ⟨memEqOutside_refl _ _, rfl, by omega, by omega, by omega⟩
    -- Step 3: add posPnl to fData.capital & dData.totalCapital, sub posPnl from mData.totalPosPnl
    have ⟨hMC, hSpC, hRFC, hRDC⟩ := pair_add_step hf hd (by decide) (by decide) (spansDisjoint_symm hDF)
      ((bind_ok_iff _ _ () s2 s3).mpr ⟨(), s3a, hAddF, hAddC⟩)
    have ⟨hMP, hSpP, hRMP⟩ := subU64At_step hm (by decide) hSubP
    have hMOut : memEqOutside s4.mem s.mem (RealizeFrontedFootprint dData mData fData) := fun x hx => by
      rw [hMP x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
          hMC x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          hS2.1 x (by rintro (h | h | h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inl h); exact hx (Or.inr (Or.inr (Or.inl h)))),
          hS1.1 x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))]
    -- Frame reads across the 4 disjoint stages
    have h1M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
        s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' hdj =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hS1.1 x (by
        rintro (h | h); exact spanValid_field_disj hm hf' (by decide) hdj hx h
        exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
    have h1D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalResidual, size := 8 } = true →
        s1.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' hdj =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hS1.1 x (by
        rintro (h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        exact spanValid_field_disj hd hf' (by decide) hdj hx h)
    have h2M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
        s2.readU64 (mData + o) = s1.readU64 (mData + o) := fun o hf' d1 d2 =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hS2.1 x (by
        rintro (h | h | h); exact spanValid_field_disj hm hf' (by decide) d1 hx h
        exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        exact spanValid_field_disj hm hf' (by decide) d2 hx h)
    have h2D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalInsurance, size := 8 } = true →
        s2.readU64 (dData + o) = s1.readU64 (dData + o) := fun o hf' hdj =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hS2.1 x (by
        rintro (h | h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        exact spanValid_field_disj hd hf' (by decide) hdj hx h
        exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h)
    have h2F : s2.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange hNW_F fun x hx => by
        rw [hS2.1 x (by rintro (h | h | h); exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h; exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h; exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h),
            hS1.1 x (by rintro (h | h); exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h; exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h)]
    have h3M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s3.readU64 (mData + o) = s2.readU64 (mData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMC x (by
        rintro (h | h); exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
        exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
    have h3D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
        s3.readU64 (dData + o) = s2.readU64 (dData + o) := fun o hf' hdj =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMC x (by
        rintro (h | h); exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
        exact spanValid_field_disj hd hf' (by decide) hdj hx h)
    have h4M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
        s4.readU64 (mData + o) = s3.readU64 (mData + o) := fun o hf' hdj =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMP x (spanValid_field_disj hm hf' (by decide) hdj hx)
    have h4D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s4.readU64 (dData + o) = s3.readU64 (dData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMP x (spanValid_disj_other_acct hd hm hf' (by decide) hDM hx)
    have h4F : s4.readU64 (fData + PflOff.capital) = s3.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange hNW_F fun x hx => hMP x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
    have hDefEq : s4.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
      have hInDef : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
        ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      exact hMOut _ (by
        rintro (h | h | h | h | h | h | h | h)
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h
        · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInDef h)
    have hFC4 : (s4.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + posPnl.toNat := by
      rw [h4F, hRFC, h2F]
    have hDC4 : (s4.readU64 (dData + DexOff.totalCapital)).toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat + posPnl.toNat := by
      rw [h4D DexOff.totalCapital (by decide), hRDC, h2D DexOff.totalCapital (by decide) (by decide), h1D DexOff.totalCapital (by decide) (by decide)]
    have hDR4 : (s4.readU64 (dData + DexOff.totalResidual)).toNat + fromR.toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat := by
      rw [h4D DexOff.totalResidual (by decide), h3D DexOff.totalResidual (by decide) (by decide), h2D DexOff.totalResidual (by decide) (by decide)]; exact hS1.2.2.2
    have hDI4 : (s4.readU64 (dData + DexOff.totalInsurance)).toNat + fromIns.toNat = (s.readU64 (dData + DexOff.totalInsurance)).toNat := by
      rw [h4D DexOff.totalInsurance (by decide), h3D DexOff.totalInsurance (by decide) (by decide), hS2.2.2.2.1, h1D DexOff.totalInsurance (by decide) (by decide)]
    have hMR4 : (s4.readU64 (mData + MktOff.realizedPool)).toNat + fromR.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat := by
      rw [h4M MktOff.realizedPool (by decide) (by decide), h3M MktOff.realizedPool (by decide), h2M MktOff.realizedPool (by decide) (by decide) (by decide)]; exact hS1.2.2.1
    have hMI4 : (s4.readU64 (mData + MktOff.insurance)).toNat + fromIns.toNat = (s.readU64 (mData + MktOff.insurance)).toNat := by
      rw [h4M MktOff.insurance (by decide) (by decide), h3M MktOff.insurance (by decide), hS2.2.2.1, h1M MktOff.insurance (by decide) (by decide)]
    have hMF4 : (s4.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat + fromIns.toNat := by
      rw [h4M MktOff.insFronted (by decide) (by decide), h3M MktOff.insFronted (by decide), hS2.2.2.2.2, h1M MktOff.insFronted (by decide) (by decide)]
    have hMP4 : (s4.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat := by
      rw [hRMP, h3M MktOff.totalPosPnl (by decide), h2M MktOff.totalPosPnl (by decide) (by decide) (by decide), h1M MktOff.totalPosPnl (by decide) (by decide)]
    have h0Nat : (0 : UInt64).toNat = 0 := rfl
    dsimp only
    refine ⟨hMOut, by rw [hSpP, hSpC, hS2.2.1, hS1.2.1], Or.inl rfl,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun hne => absurd rfl hne, hDefEq⟩
  · simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok
    rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, rfl, Or.inr rfl, Nat.le_refl _, by omega, by omega, rfl, rfl, rfl, by omega,
      Nat.le_refl _, by omega, fun _ => rfl, rfl⟩

def RealizeWinnerFootprint (dData mData fData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalInsurance) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨
    inSpan (mData + MktOff.deficitMode) 1 x ∨ inSpan (fData + PflOff.capital) 8 x

theorem kernel_realizeWinnerPnl_spec (dData mData fData posPnl curSlot ret : UInt64)
    (forceHaircut : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 8)
    (hok : Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut s = .ok ret s') :
    let dC1 := (s.readU64 (dData + DexOff.totalCapital)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let fC1 := (s.readU64 (fData + PflOff.capital)).toNat
    let fC2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let pay := fC2 - fC1
    let haircut := (posPnl.toNat - ret.toNat) - pay
    memEqOutside s'.mem s.mem (MemStackOr (RealizeWinnerFootprint dData mData fData)) ∧
    StackStep s s' 8 ∧ (ret = 0 ∨ ret = posPnl) ∧
    fC1 ≤ fC2 ∧ dC2 = dC1 + pay ∧ dC2 + dI2 + dR2 = dC1 + dI1 + dR1 ∧
    mI2 + mF2 = mI1 + mF1 ∧ dI2 + mF2 = dI1 + mF1 ∧
    ((s.readU8 (mData + MktOff.deficitMode) ≠ 0 ∨ (forceHaircut = true ∧ mR1 < mP1)) →
      (0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
      ret = posPnl ∧ pay = 0 ∧ AccMemUnchanged s s') ∧
    haircut + mP2 + mR1 + mF2 = mP1 + mR2 + mF1 ∧
    (ret = posPnl → pay = 0 ∧ haircut = 0 ∧ AccMemUnchanged s s') ∧
    (s.readU8 (mData + MktOff.deficitMode) = 0 → s'.readU8 (mData + MktOff.deficitMode) = 0) ∧
    (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s') ∧
    (s.readU16 (mData + MktOff.maxFrontBps) = 0 → SvmMktFrontingInv mData s →
      s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
      s'.readU64 (mData + MktOff.insFronted) = 0 ∧
      s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance)) := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  -- Reusable payout + totalPosPnl debit helper (non-fronted: `I_m`, `insFronted`, `totalInsurance`, `maxFrontBps` untouched!)
  have hPayBlk : ∀ (s1 sMid s2 : SvmState) (pay : UInt64),
      AccMemUnchanged s s1 → StackStep s s1 8 →
      (if pay > 0 then
          (Program.subU64At mData MktOff.realizedPool pay >>= fun _ =>
           Program.subU64At dData DexOff.totalResidual pay >>= fun _ =>
           Program.addU64At fData PflOff.capital pay >>= fun _ =>
           Program.addU64At dData DexOff.totalCapital pay)
        else pure ()) s1 = .ok () sMid →
      Program.subU64At mData MktOff.totalPosPnl posPnl sMid = .ok () s2 →
      memEqOutside s2.mem s.mem (MemStackOr (RealizeWinnerFootprint dData mData fData)) ∧ StackStep s s2 8 ∧
      (s2.readU64 (mData + MktOff.realizedPool)).toNat + pay.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
      (s2.readU64 (dData + DexOff.totalResidual)).toNat + pay.toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (s2.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + pay.toNat ∧
      (s2.readU64 (dData + DexOff.totalCapital)).toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat + pay.toNat ∧
      (s2.readU64 (mData + MktOff.totalPosPnl)).toNat + posPnl.toNat = (s.readU64 (mData + MktOff.totalPosPnl)).toNat ∧
      s2.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) ∧
      s2.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
      s2.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) ∧
      s2.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
      s2.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
    intro s1 sMid s2 pay hAcc1 hSt1 hPay hSubP
    have hEq1M := fun o hf' => hm.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hEq1D := fun o hf' => hd.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hEq1F := hf.memEqOutside_readU64 (R := fun _ => False) (off := PflOff.capital) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hEq1Def := hm.memEqOutside_readU8 (R := fun _ => False) (off := MktOff.deficitMode) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun h => h)
    have hEq1Max := hm.memEqOutside_readU16 (R := fun _ => False) (off := MktOff.maxFrontBps) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hMid : memEqOutside sMid.mem s1.mem (fun x =>
        inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨
        inSpan (fData + PflOff.capital) 8 x ∨ inSpan (dData + DexOff.totalCapital) 8 x) ∧ sMid.stackSp = s1.stackSp ∧
        (sMid.readU64 (mData + MktOff.realizedPool)).toNat + pay.toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
        (sMid.readU64 (dData + DexOff.totalResidual)).toNat + pay.toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat ∧
        (sMid.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + pay.toNat ∧
        (sMid.readU64 (dData + DexOff.totalCapital)).toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat + pay.toNat := by
      by_cases hp : pay > 0
      · simp only [hp, ↓reduceIte] at hPay
        rw [bind_ok_iff] at hPay; rcases hPay with ⟨_, sa, hA, hRest⟩
        rw [bind_ok_iff] at hRest; rcases hRest with ⟨_, sb, hB, hCD⟩
        have hAB : (do Program.subU64At mData MktOff.realizedPool pay; Program.subU64At dData DexOff.totalResidual pay) s1 = .ok () sb :=
          (bind_ok_iff _ _ () s1 sb).mpr ⟨(), sa, hA, hB⟩
        have ⟨hM1, hSp1, hMR1, hDR1⟩ := pair_sub_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hAB
        have ⟨hM2, hSp2, hFC2, hDC2⟩ := pair_add_step hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hCD
        have hF1 : sb.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) := by
          rw [readU64_eq_of_memEqRange hNW_F fun x hx => hM1 x (by rintro (h | h); exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h; exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h), hEq1F]
        have hC1 : sb.readU64 (dData + DexOff.totalCapital) = s.readU64 (dData + DexOff.totalCapital) := by
          rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => hM1 x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h), hEq1D _ (by decide)]
        have hMR' : sMid.readU64 (mData + MktOff.realizedPool) = sb.readU64 (mData + MktOff.realizedPool) :=
          readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx => hM2 x (by rintro (h | h); exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
        have hDR' : sMid.readU64 (dData + DexOff.totalResidual) = sb.readU64 (dData + DexOff.totalResidual) :=
          readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx => hM2 x (by rintro (h | h); exact spanValid_disj_other_acct hd hf (by decide) (by decide) hDF hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
        rw [hEq1M _ (by decide)] at hMR1; rw [hEq1D _ (by decide)] at hDR1; rw [hF1] at hFC2; rw [hC1] at hDC2
        exact ⟨fun x hx => by rw [hM2 x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr h)))), hM1 x (by rintro (h | h); exact hx (Or.inl h); exact hx (Or.inr (Or.inl h)))],
          hSp2.trans hSp1, by rw [hMR']; exact hMR1, by rw [hDR']; exact hDR1, hFC2, hDC2⟩
      · simp only [hp, ↓reduceIte, pure_ok_iff] at hPay; rcases hPay with ⟨_, hsM⟩; subst sMid
        have h0 : pay.toNat = 0 := by have : ¬ 0 < pay.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
        exact ⟨memEqOutside_refl _ _, rfl, by rw [hEq1M _ (by decide)]; omega, by rw [hEq1D _ (by decide)]; omega,
          by rw [hEq1F]; omega, by rw [hEq1D _ (by decide)]; omega⟩
    have ⟨hMP, hSpP, hRP⟩ := subU64At_step hm (by decide) hSubP
    have hMidP : sMid.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) := by
      rw [readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx => hMid.1 x (by
        rintro (h | h | h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
        exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hEq1M _ (by decide)]
    rw [hMidP] at hRP
    have hM2Out : memEqOutside s2.mem s1.mem (fun x =>
        inSpan (mData + MktOff.totalPosPnl) 8 x ∨ inSpan (mData + MktOff.realizedPool) 8 x ∨
        inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (fData + PflOff.capital) 8 x ∨
        inSpan (dData + DexOff.totalCapital) 8 x) := fun x hx => by
      rw [hMP x (fun h => hx (Or.inl h)),
          hMid.1 x (by rintro (h | h | h | h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr h)))))]
    have h2M_unch : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
        s2.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 => by
      rw [readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hM2Out x (by
            rintro (h | h | h | h | h)
            · exact spanValid_field_disj hm hf' (by decide) d1 hx h
            · exact spanValid_field_disj hm hf' (by decide) d2 hx h
            · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h), hEq1M o hf']
    have hInDef : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    refine ⟨fun x hx => ?_, by unfold StackStep at hSt1 ⊢; rw [hSpP, hMid.2.1]; exact hSt1, ?_, ?_, ?_, ?_, hRP, ?_,
      h2M_unch MktOff.insurance (by decide) (by decide) (by decide),
      h2M_unch MktOff.insFronted (by decide) (by decide) (by decide), ?_, ?_⟩
    · rw [hM2Out x (by rintro (h | h | h | h | h)
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
                       · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          hAcc1 x (fun h => hx (Or.inl h))]
    · rw [readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx => hMP x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]; exact hMid.2.2.1
    · rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx => hMP x (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]; exact hMid.2.2.2.1
    · rw [readU64_eq_of_memEqRange hNW_F fun x hx => hMP x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)]; exact hMid.2.2.2.2.1
    · rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => hMP x (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]; exact hMid.2.2.2.2.2
    · unfold SvmState.readU8
      rw [hM2Out _ (by rintro (h | h | h | h | h)
                       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h
                       · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h
                       · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h
                       · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInDef h
                       · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h)]
      exact hEq1Def
    · rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx => hM2Out x (by
            rintro (h | h | h | h | h)
            · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
            · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
            · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
            · exact spanValid_disj_other_acct hd hf (by decide) (by decide) hDF hx h
            · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h), hEq1D _ (by decide)]
    · rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hM2Out (fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hEq1Max]
  unfold Program.realizeWinnerPnl at hok
  by_cases hP0 : posPnl = 0
  · subst hP0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, Or.inl rfl, Nat.le_refl _, by omega, rfl, rfl, rfl,
      fun _ _ => ⟨rfl, by omega, AccMemUnchanged.refl s⟩, by omega,
      fun _ => ⟨by omega, by omega, AccMemUnchanged.refl s⟩, fun h => h, id,
      fronting_zero_preserves_ins rfl rfl rfl id⟩
  · have hP0f : (posPnl == 0) = false := beq_false_of_ne hP0
    simp only [hP0f, Bool.false_eq_true, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU8_ok hok
    by_cases hDef : (s.readU8 (mData + MktOff.deficitMode) != 0 ||
        (forceHaircut && decide (s.readU64 (mData + MktOff.realizedPool) < s.readU64 (mData + MktOff.totalPosPnl)))) = true
    · simp only [hDef, ↓reduceIte] at hok
      have hok := bind_loadU64_ok hok
      have hok := bind_loadU64_ok hok
      by_cases hOpen : (decide (s.readU64 (mData + MktOff.rawBasisLong) > 0) ||
          decide (s.readU64 (mData + MktOff.rawBasisShort) > 0)) = true
      · simp only [hOpen, ↓reduceIte, pure_ok_iff] at hok
        rcases hok with ⟨rfl, hs'⟩; subst s'
        exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, Or.inr rfl, Nat.le_refl _, by omega, rfl, rfl, rfl,
          fun _ _ => ⟨rfl, by omega, AccMemUnchanged.refl s⟩, by omega,
          fun _ => ⟨by omega, by omega, AccMemUnchanged.refl s⟩, fun h => h, id,
          fronting_zero_preserves_ins rfl rfl rfl id⟩
      · have hL0 : ¬ (s.readU64 (mData + MktOff.rawBasisLong) > 0) := fun h => hOpen (by simp [h])
        have hS0 : ¬ (s.readU64 (mData + MktOff.rawBasisShort) > 0) := fun h => hOpen (by simp [h])
        have hNoOpen : ¬ (0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) := by
          rintro (h | h); exact hL0 (UInt64.lt_iff_toNat_lt.mpr h); exact hS0 (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok
        rcases hok with ⟨pay, s1, hHp, hAfter⟩
        have ⟨hPayNat, hAcc1, hSt1⟩ := haircutPayoutU64_spec posPnl _ _ pay s s1 hSp hHp
        rcases do_if4_jp_ok hAfter with ⟨sMid, hP1, hAfter2⟩
        rw [bind_ok_iff] at hAfter2; rcases hAfter2 with ⟨_, s2, hSub, hAfter3⟩
        have hAfter3 := bind_loadU64_ok hAfter3
        rcases do_if_jp_ok hAfter3 with ⟨s3, hClr, hRet0⟩
        rw [pure_ok_iff] at hRet0; rcases hRet0 with ⟨rfl, hs'⟩; subst s'
        have ⟨hM2, hSt2, hMR2, hDR2, hFC2, hDC2, hMP2, hDef2, hMI2, hMF2, hDI2, hMax2⟩ :=
          hPayBlk s1 sMid s2 pay hAcc1 hSt1 hP1 hSub
        have hTail : memEqOutside s3.mem s2.mem (inSpan (mData + MktOff.deficitMode) 1) ∧ s3.stackSp = s2.stackSp ∧
            (s2.readU8 (mData + MktOff.deficitMode) = 0 → s3.readU8 (mData + MktOff.deficitMode) = 0) := by
          by_cases hz : s2.readU64 (mData + MktOff.totalPosPnl) == 0
          · simp only [hz, ↓reduceIte, storeU8_ok_iff] at hClr; subst hClr
            exact ⟨fun x hx => mem_writeU8_outside s2 _ x 0 hx, rfl, fun _ => mem_writeU8_same _ _ 0⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hClr; rcases hClr with ⟨_, hs3⟩; subst s3
            exact ⟨memEqOutside_refl _ _, rfl, fun h => h⟩
        have hPayLeP : pay.toNat ≤ posPnl.toNat := by rw [hPayNat]; exact haircutPayoutNat_le_p _ _ _
        have hEqM := fun o hf' hdj => readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hTail.1 x (spanValid_field_disj hm hf' (by decide) hdj hx)
        have hEqD := fun o hf' => readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hTail.1 x (spanValid_disj_other_acct hd hm hf' (by decide) hDM hx)
        have hEqF := readU64_eq_of_memEqRange hNW_F fun x hx => hTail.1 x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)
        have hMax3 : s3.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
          rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hTail.1
                (fun x hx => spanValid_field_disj hm (by decide) (by decide) (by decide) hx), hMax2]
        have hMI3 : s3.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) :=
          (hEqM MktOff.insurance (by decide) (by decide)).trans hMI2
        have hMF3 : s3.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) :=
          (hEqM MktOff.insFronted (by decide) (by decide)).trans hMF2
        have hDI3 : s3.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) :=
          (hEqD DexOff.totalInsurance (by decide)).trans hDI2
        have hFr3 : SvmMktFrontingInv mData s → SvmMktFrontingInv mData s3 :=
          svmMktFrontingInv_of_fields_eq hMax3 hMI3 hMF3
        dsimp only
        rw [hEqM MktOff.realizedPool (by decide) (by decide), hEqM MktOff.totalPosPnl (by decide) (by decide),
            hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalResidual (by decide), hEqF, hMI3, hMF3, hDI3]
        refine ⟨fun x hx => by rw [hTail.1 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))), hM2 x hx],
          by unfold StackStep at hSt2 ⊢; rw [hTail.2.1]; exact hSt2, Or.inl rfl, by omega, by omega, by omega,
          rfl, rfl, fun _ hO => absurd hO hNoOpen, by have : (0 : UInt64).toNat = 0 := rfl; omega,
          fun h => absurd h.symm hP0, fun h0 => hTail.2.2 (by rw [hDef2]; exact h0), hFr3,
          fun hMax0 hFr => ⟨rfl, svmMktFrontingInv_zero_of_maxFrontZero hFr hMax0, rfl⟩⟩
    · simp only [hDef, Bool.false_eq_true, ↓reduceIte] at hok
      have hNotDef : ¬ (s.readU8 (mData + MktOff.deficitMode) ≠ 0 ∨
          (forceHaircut = true ∧ (s.readU64 (mData + MktOff.realizedPool)).toNat < (s.readU64 (mData + MktOff.totalPosPnl)).toNat)) := by
        rintro (h1 | ⟨rfl, h2⟩)
        · exact hDef (by simp [bne_iff_ne.mpr h1])
        · exact hDef (by simp [UInt64.lt_iff_toNat_lt.mpr h2])
      by_cases hRich : (decide (s.readU64 (mData + MktOff.realizedPool) ≥ s.readU64 (mData + MktOff.totalPosPnl)) &&
          decide (s.readU64 (mData + MktOff.totalPosPnl) > 0)) = true
      · simp only [hRich, ↓reduceIte, bind_ok_iff] at hok
        rcases hok with ⟨pay, s1, hHp, hAfter⟩
        rcases do_if4_jp_ok hAfter with ⟨sMid, hP1, hAfter2⟩
        rw [bind_ok_iff] at hAfter2; rcases hAfter2 with ⟨_, s2, hSub, hRet0⟩
        rw [pure_ok_iff] at hRet0; rcases hRet0 with ⟨rfl, hs'⟩; subst s'
        have ⟨hPayNat, hAcc1, hSt1⟩ := haircutPayoutU64_spec posPnl _ _ pay s s1 hSp hHp
        have ⟨hM2, hSt2, hMR2, hDR2, hFC2, hDC2, hMP2, hDef2, hMI2, hMF2, hDI2, hMax2⟩ :=
          hPayBlk s1 sMid s2 pay hAcc1 hSt1 hP1 hSub
        have hPayLeP : pay.toNat ≤ posPnl.toNat := by rw [hPayNat]; exact haircutPayoutNat_le_p _ _ _
        have hFr2 := svmMktFrontingInv_of_fields_eq hMax2 hMI2 hMF2
        dsimp only
        rw [hMI2, hMF2, hDI2]
        exact ⟨hM2, hSt2, Or.inl rfl, by omega, by omega, by omega, rfl, rfl,
          fun hC _ => absurd hC hNotDef, by have : (0 : UInt64).toNat = 0 := rfl; omega,
          fun h => absurd h.symm hP0, fun h0 => by rw [hDef2]; exact h0, hFr2,
          fun hMax0 hFr => ⟨rfl, svmMktFrontingInv_zero_of_maxFrontZero hFr hMax0, rfl⟩⟩
      · simp only [hRich, Bool.false_eq_true, ↓reduceIte] at hok
        have hok := bind_loadU16_ok hok
        have hok := bind_loadU64_ok hok
        -- Unpack the fronting guard: either we return `posPnl` untouched (`s' = s`), OR we enter `realizeFrontedPnl`!
        have hBranch : (ret = posPnl ∧ s' = s) ∨
            (∃ s1 capIns, AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧
              (capIns.toNat * BPS_DEN.toNat ≤
                ((s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat) *
                  (s.readU16 (mData + MktOff.maxFrontBps)).toNat) ∧
              Program.realizeFrontedPnl dData mData fData posPnl
                (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl))
                (if capIns > s.readU64 (mData + MktOff.insFronted) then
                   let remCap := capIns - s.readU64 (mData + MktOff.insFronted)
                   if remCap < s.readU64 (mData + MktOff.insurance) then remCap else s.readU64 (mData + MktOff.insurance)
                 else 0) s1 = .ok ret s') := by
          have hRunFront :
              (do
                let ins ← loadU64 mData MktOff.insurance
                let fronted ← loadU64 mData MktOff.insFronted
                let nav ← checkedAdd64 ins fronted
                let capIns ←
                  if (s.readU16 (mData + MktOff.maxFrontBps)).toUInt64 == BPS_DEN then pure nav
                  else Math.mulDiv64 nav (s.readU16 (mData + MktOff.maxFrontBps)).toUInt64 BPS_DEN
                let availIns :=
                  if capIns > fronted then
                    let remCap := capIns - fronted
                    if remCap < ins then remCap else ins
                  else 0
                Program.realizeFrontedPnl dData mData fData posPnl
                  (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl)) availIns) s = .ok ret s' →
              ∃ s1 capIns, AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧
                (capIns.toNat * BPS_DEN.toNat ≤
                  ((s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat) *
                    (s.readU16 (mData + MktOff.maxFrontBps)).toNat) ∧
                Program.realizeFrontedPnl dData mData fData posPnl
                  (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl))
                  (if capIns > s.readU64 (mData + MktOff.insFronted) then
                     let remCap := capIns - s.readU64 (mData + MktOff.insFronted)
                     if remCap < s.readU64 (mData + MktOff.insurance) then remCap else s.readU64 (mData + MktOff.insurance)
                   else 0) s1 = .ok ret s' := fun hF => by
            have hF := bind_loadU64_ok (bind_loadU64_ok hF)
            rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hF with ⟨nav, hAddNav, hF⟩
            rw [checkedAdd64_ok_iff] at hAddNav
            have hNavNat : nav.toNat = (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat :=
              hAddNav.2.2.1
            have hMaxU64 : (s.readU16 (mData + MktOff.maxFrontBps)).toUInt64.toNat = (s.readU16 (mData + MktOff.maxFrontBps)).toNat := by
              rw [UInt16.toNat_toUInt64]
            rcases do_if_val_jp_ok hF with ⟨capIns, s1, hCap, hRF⟩
            by_cases hEqDen : ((s.readU16 (mData + MktOff.maxFrontBps)).toUInt64 == BPS_DEN) = true
            · simp only [hEqDen, ↓reduceIte, pure_ok_iff] at hCap
              rcases hCap with ⟨rfl, hs1⟩; subst s1
              have hMaxEqDen : (s.readU16 (mData + MktOff.maxFrontBps)).toNat = BPS_DEN.toNat := by
                rw [← hMaxU64]; exact congrArg UInt64.toNat (beq_iff_eq.mp hEqDen)
              exact ⟨s, capIns, AccMemUnchanged.refl s, StackStep.refl s 8, by rw [hNavNat, hMaxEqDen]; exact Nat.le_refl _, hRF⟩
            · simp only [hEqDen, Bool.false_eq_true, ↓reduceIte] at hCap
              have ⟨_, hCapNat, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec nav _ BPS_DEN capIns s s1 hSp hCap
              have hCapBound : capIns.toNat * BPS_DEN.toNat ≤
                  ((s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat) *
                    (s.readU16 (mData + MktOff.maxFrontBps)).toNat := by
                rw [hCapNat, MathSpecs.floorMulDiv_eq_mulDivNat, hNavNat, hMaxU64]
                exact mulDivNat_mul_le _ _ _
              exact ⟨s1, capIns, hAcc1, hSt1, hCapBound, hRF⟩
          have hok := bind_loadU8_ok hok
          have hok := bind_loadU64_ok hok
          have hok := bind_loadU64_ok hok
          split at hok
          · exact Or.inr (hRunFront hok)
          · rw [pure_ok_iff] at hok; exact Or.inl ⟨hok.1, hok.2⟩
        rcases hBranch with ⟨rfl, hs'⟩ | ⟨s1, capIns, hAcc1, hSt1, hCapBound, hRF⟩
        · subst s'
          exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, Or.inr rfl, Nat.le_refl _, by omega, rfl, rfl, rfl,
            fun hC _ => absurd hC hNotDef, by omega,
            fun _ => ⟨by omega, by omega, AccMemUnchanged.refl s⟩, fun h => h, id,
            fronting_zero_preserves_ins rfl rfl rfl id⟩
        · let availIns :=
            if capIns > s.readU64 (mData + MktOff.insFronted) then
              let remCap := capIns - s.readU64 (mData + MktOff.insFronted)
              if remCap < s.readU64 (mData + MktOff.insurance) then remCap else s.readU64 (mData + MktOff.insurance)
            else 0
          have hRFSpec := kernel_realizeFrontedPnl_spec dData mData fData posPnl
            (s.readU64 (mData + MktOff.realizedPool)) (s.readU64 (mData + MktOff.totalPosPnl)) availIns ret s1 s'
            hd hm hf hDM hDF hMF hRF
          rcases hRFSpec with ⟨hMRF, hSpRF, hRetCases, hFCGe, hPayEq, hDC, h3b, hNav, hDNav, hP4RF, hFGe, hFLe, hRetNe0, hDefRF⟩
          have hEq1M := fun o hf' => hm.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
          have hEq1D := fun o hf' => hd.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
          have hEq1F := hf.memEqOutside_readU64 (R := fun _ => False) (off := PflOff.capital) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
          have hEq1Def := hm.memEqOutside_readU8 (R := fun _ => False) (off := MktOff.deficitMode) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun h => h)
          have hEq1Max := hm.memEqOutside_readU16 (R := fun _ => False) (off := MktOff.maxFrontBps) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
          have hMaxEq : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
            rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMRF (fun x hx hr => by
                  rcases hr with h | h | h | h | h | h | h | h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                  · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
                  · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h), hEq1Max]
          rw [hEq1F] at hFCGe hPayEq hDC
          rw [hEq1D DexOff.totalCapital (by decide)] at hDC h3b
          rw [hEq1D DexOff.totalInsurance (by decide)] at h3b hDNav
          rw [hEq1D DexOff.totalResidual (by decide)] at h3b
          rw [hEq1M MktOff.insurance (by decide)] at hNav
          rw [hEq1M MktOff.insFronted (by decide)] at hNav hDNav hP4RF hFGe hFLe
          rw [hEq1M MktOff.realizedPool (by decide), hEq1M MktOff.totalPosPnl (by decide)] at hP4RF
          rw [hEq1Def] at hDefRF
          have hFrPres : SvmMktFrontingInv mData s → SvmMktFrontingInv mData s' := fun hFr => by
            unfold SvmMktFrontingInv at hFr ⊢
            rw [hMaxEq, hNav]
            refine ⟨hFr.1, ?_⟩
            by_cases hGt : capIns > s.readU64 (mData + MktOff.insFronted)
            · have hAvLe : availIns.toNat ≤ capIns.toNat - (s.readU64 (mData + MktOff.insFronted)).toNat := by
                dsimp only [availIns]; simp only [hGt, ↓reduceIte]
                have hGtN := UInt64.lt_iff_toNat_lt.mp hGt
                have hSub : (capIns - s.readU64 (mData + MktOff.insFronted)).toNat = capIns.toNat - (s.readU64 (mData + MktOff.insFronted)).toNat :=
                  u64_sub_toNat_noWrap (by omega)
                by_cases hLt : capIns - s.readU64 (mData + MktOff.insFronted) < s.readU64 (mData + MktOff.insurance)
                · simp only [hLt, ↓reduceIte, hSub]; exact Nat.le_refl _
                · simp only [hLt, ↓reduceIte]
                  have : ¬ (capIns - s.readU64 (mData + MktOff.insFronted)).toNat < (s.readU64 (mData + MktOff.insurance)).toNat :=
                    fun h => hLt (UInt64.lt_iff_toNat_lt.mpr h)
                  omega
              have hFLeCap : (s'.readU64 (mData + MktOff.insFronted)).toNat ≤ capIns.toNat := by
                have hGtN := UInt64.lt_iff_toNat_lt.mp hGt; omega
              exact Nat.le_trans (Nat.mul_le_mul_right BPS_DEN.toNat hFLeCap) hCapBound
            · have hAv0 : availIns.toNat = 0 := by dsimp only [availIns]; simp only [hGt, ↓reduceIte]; rfl
              have hFEq : (s'.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat := by omega
              rw [hFEq]; exact hFr.2
          have hMOut : memEqOutside s'.mem s.mem (MemStackOr (RealizeWinnerFootprint dData mData fData)) := fun x hx => by
            rw [hMRF x (by rintro (h | h | h | h | h | h | h | h)
                           · exact hx (Or.inr (Or.inl h))
                           · exact hx (Or.inr (Or.inr (Or.inl h)))
                           · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
                           · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                           · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                           · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                           · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
                           · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))),
                hAcc1 x (fun h => hx (Or.inl h))]
          dsimp only
          refine ⟨hMOut, by unfold StackStep at hSt1 ⊢; rw [hSpRF]; exact hSt1, hRetCases,
            hFCGe, hDC, h3b, hNav, hDNav, fun hC _ => absurd hC hNotDef, by omega,
            fun hEqP => ?_, fun h0 => by rw [hDefRF]; exact h0, hFrPres,
            fronting_zero_preserves_ins hNav hDNav hMaxEq hFrPres⟩
          have hs'1 : s' = s1 := hRetNe0 (by rw [hEqP]; exact hP0)
          subst hs'1
          exact ⟨by rw [hEq1F]; omega, by omega, hAcc1⟩

/-! #### Kernel 5: `creditTradeFee` (100% Trade Fees to Rewards + Exact 4-Bucket Conservation) -/

def CreditTradeFeeFootprint (dData mData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.totalRewards) 8 x ∨
    inSpan (mData + MktOff.rewardAccrued) 8 x

theorem kernel_creditTradeFee_spec (dData mData totalFee : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hok : Program.creditTradeFee dData mData totalFee s = .ok () s') :
    memEqOutside s'.mem s.mem (CreditTradeFeeFootprint dData mData) ∧
    s'.stackSp = s.stackSp ∧
    (s'.readU64 (dData + DexOff.totalCapital)).toNat + totalFee.toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
    s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) ∧
    (s'.readU64 (dData + DexOff.totalRewards)).toNat =
      (s.readU64 (dData + DexOff.totalRewards)).toNat + totalFee.toNat ∧
    s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
    (s'.readU64 (mData + MktOff.rewardAccrued)).toNat =
      (s.readU64 (mData + MktOff.rewardAccrued)).toNat + totalFee.toNat ∧
    (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s'.readU64 (dData + DexOff.totalRewards)).toNat =
    (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalRewards)).toNat := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.creditTradeFee at hok
  rcases (DoStep.do_bind_ok_iff ..).mp hok with ⟨_, s1, hSubC, hAddPair⟩
  have ⟨hMC, hSpC, hRC⟩ := subU64At_step hd (by decide) hSubC
  have ⟨hMA, hSpA, hRF, hDF⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hAddPair
  have hMOut : memEqOutside s'.mem s.mem (CreditTradeFeeFootprint dData mData) :=
    memEqOutside_weaken (DoStep.memEqOutside_trans_union hMC hMA) fun _ h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  have hS1mF : s1.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_M MktOff.rewardAccrued (by decide)) hMC fun x hx =>
      spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx
  have hS1dF : s1.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_D DexOff.totalRewards (by decide)) hMC fun x hx =>
      spanValid_field_disj hd (by decide) (by decide) (by decide) hx
  have hFC : s'.readU64 (dData + DexOff.totalCapital) = s1.readU64 (dData + DexOff.totalCapital) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_D DexOff.totalCapital (by decide)) hMA fun x hx hr =>
      hr.elim (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
        (spanValid_field_disj hd (by decide) (by decide) (by decide) hx)
  have hFDI : s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_D DexOff.totalInsurance (by decide)) hMOut fun x hx hr => by
      rcases hr with h | h | h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
  have hFMI : s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_M MktOff.insurance (by decide)) hMOut fun x hx hr => by
      rcases hr with h | h | h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
  rw [hS1mF] at hRF; rw [hS1dF] at hDF
  exact ⟨hMOut, hSpA.trans hSpC, by rw [hFC]; exact hRC, hFDI, hDF, hFMI, hRF, by rw [hFC, hFDI]; omega⟩

/-! #### Kernel 6: `sweepResolvedDust` (S2 Dust, `insFronted` Write-Off & Orphan-Insurance Routing + 4-Bucket) -/

def SweepDustFootprint (dData mData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x ∨ inSpan (dData + DexOff.totalInsurance) 8 x ∨
    inSpan (dData + DexOff.totalRewards) 8 x ∨ inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (mData + MktOff.rewardAccrued) 8 x

theorem kernel_sweepResolvedDust_spec (dData mData : Ptr) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hok : Program.sweepResolvedDust dData mData s = .ok () s') :
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dF1 := (s.readU64 (dData + DexOff.totalRewards)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let dF2 := (s'.readU64 (dData + DexOff.totalRewards)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let dust := mR1 - mR2
    let frontWriteOff := mF1 - mF2
    memEqOutside s'.mem s.mem (SweepDustFootprint dData mData) ∧ s'.stackSp = s.stackSp ∧
    dI2 + dR2 + dF2 = dI1 + dR1 + dF1 ∧
    mR2 + dust = mR1 ∧
    mF2 + frontWriteOff = mF1 ∧
    (s.readU64 (mData + MktOff.totalPosPnl) = 0 → mR2 = 0) ∧
    (s.readU64 (mData + MktOff.totalPosPnl) = 0 → s.readU8 (mData + MktOff.status) = STATUS_RESOLVED →
      mF2 = 0 ∧ frontWriteOff = mF1) ∧
    (s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED → mF2 = mF1 ∧ frontWriteOff = 0) ∧
    (s.readU64 (mData + MktOff.totalPosPnl) ≠ 0 → s' = s) ∧
    (0 < (s.readU64 (mData + MktOff.totalInsShares)).toNat →
      (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat) ∧
    (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s') ∧
    (s.readU16 (mData + MktOff.maxFrontBps) = 0 → SvmMktFrontingInv mData s →
      frontWriteOff = 0 ∧ mF2 = 0) := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_MF := hNW_M MktOff.insFronted (by decide)
  -- Reusable join-point spec for the resolved `insFronted := 0` + orphan-insurance sweep
  have hOrphanJp : ∀ (totSh : UInt64) (s1 : SvmState),
      (do
        if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
          storeU64 mData MktOff.insFronted 0
          if totSh == 0 && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then
            let orphanIns ← loadU64 mData MktOff.insurance
            if orphanIns > 0 then
              storeU64 mData MktOff.insurance 0
              Program.subU64At dData DexOff.totalInsurance orphanIns
              Program.addU64At mData MktOff.rewardAccrued orphanIns
              Program.addU64At dData DexOff.totalRewards orphanIns) s1 = .ok () s' →
      memEqOutside s'.mem s1.mem (SweepDustFootprint dData mData) ∧ s'.stackSp = s1.stackSp ∧
      (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat +
        (s'.readU64 (dData + DexOff.totalRewards)).toNat =
      (s1.readU64 (dData + DexOff.totalInsurance)).toNat + (s1.readU64 (dData + DexOff.totalResidual)).toNat +
        (s1.readU64 (dData + DexOff.totalRewards)).toNat ∧
      s'.readU64 (mData + MktOff.realizedPool) = s1.readU64 (mData + MktOff.realizedPool) ∧
      (0 < totSh.toNat → s'.readU64 (mData + MktOff.insurance) = s1.readU64 (mData + MktOff.insurance)) ∧
      (s1.readU8 (mData + MktOff.status) = STATUS_RESOLVED → s'.readU64 (mData + MktOff.insFronted) = 0) ∧
      (s1.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED → s' = s1) ∧
      s'.readU16 (mData + MktOff.maxFrontBps) = s1.readU16 (mData + MktOff.maxFrontBps) := by
    intro totSh s1 hO
    have hO := bind_loadU8_ok hO
    by_cases hRes : s1.readU8 (mData + MktOff.status) == STATUS_RESOLVED
    · have hResEq : s1.readU8 (mData + MktOff.status) = STATUS_RESOLVED := beq_iff_eq.mp hRes
      simp only [hRes, ↓reduceIte] at hO
      rw [bind_ok_iff] at hO; rcases hO with ⟨_, sF, hStF, hO⟩
      rw [storeU64_ok_iff] at hStF
      have hSF_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sF.readU64 (dData + o) = s1.readU64 (dData + o) := fun o hf' => by
        rw [hStF]
        exact readU64_eq_of_memEqRange (hNW_D o hf') fun x hx =>
          mem_writeU64_outside_span s1 _ x 0 hNW_MF (spanValid_disj_other_acct hd hm hf' (by decide) hDM hx)
      have hSF_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
          sF.readU64 (mData + o) = s1.readU64 (mData + o) := fun o hf' hdj => by
        rw [hStF]
        exact readU64_eq_of_memEqRange (hNW_M o hf') fun x hx =>
          mem_writeU64_outside_span s1 _ x 0 hNW_MF (spanValid_field_disj hm hf' (by decide) hdj hx)
      have hSF_F0 : sF.readU64 (mData + MktOff.insFronted) = 0 := by rw [hStF]; exact SvmState.readU64_writeU64_same s1 _ 0
      have hSF_Max : sF.readU16 (mData + MktOff.maxFrontBps) = s1.readU16 (mData + MktOff.maxFrontBps) := by
        rw [hStF]
        exact DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
          (fun x hx => mem_writeU64_outside_span s1 _ x 0 hNW_MF hx)
          (fun x hx => spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hSF_Out : memEqOutside sF.mem s1.mem (SweepDustFootprint dData mData) := fun x hx => by
        rw [hStF]
        exact mem_writeU64_outside_span s1 _ x 0 hNW_MF (fun h => hx (Or.inl h))
      have hSF_Sp : sF.stackSp = s1.stackSp := by rw [hStF]; rfl
      rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hO with ⟨isZ, _, hO2⟩
      by_cases hCond : (totSh == 0 && !isZ) = true
      · simp only [hCond, ↓reduceIte] at hO2
        have hTot0 : totSh.toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hCond).1)
        have hO2 := bind_loadU64_ok hO2
        by_cases hPos : sF.readU64 (mData + MktOff.insurance) > 0
        · simp only [hPos, ↓reduceIte] at hO2
          rw [bind_ok_iff] at hO2; rcases hO2 with ⟨_, sa, hSt0, hO3⟩
          rw [storeU64_ok_iff] at hSt0; subst sa
          rw [bind_ok_iff] at hO3; rcases hO3 with ⟨_, sb, hSubI, hAddF⟩
          have ⟨hMS, hSpS, hRS⟩ := subU64At_step hd (by decide) hSubI
          have ⟨hMA, hSpA, _, hRA⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hAddF
          have hMI := hNW_M MktOff.insurance (by decide)
          have hM2Out : memEqOutside s'.mem sF.mem (fun x =>
              inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (dData + DexOff.totalInsurance) 8 x ∨
              inSpan (mData + MktOff.rewardAccrued) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x) := fun x hx => by
            rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr h)))),
                hMS x (fun h => hx (Or.inr (Or.inl h))),
                mem_writeU64_outside_span sF _ x _ hMI (fun h => hx (Or.inl h))]
          have hI1 : (sF.writeU64 (mData + MktOff.insurance) 0).readU64 (dData + DexOff.totalInsurance) = sF.readU64 (dData + DexOff.totalInsurance) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
              mem_writeU64_outside_span sF _ x _ hMI (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
          have hF1 : sb.readU64 (dData + DexOff.totalRewards) = sF.readU64 (dData + DexOff.totalRewards) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalRewards (by decide)) fun x hx => by
              rw [hMS x (spanValid_field_disj hd (by decide) (by decide) (by decide) hx),
                  mem_writeU64_outside_span sF _ x _ hMI (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]
          have hI' : s'.readU64 (dData + DexOff.totalInsurance) = sb.readU64 (dData + DexOff.totalInsurance) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
          have hR' : s'.readU64 (dData + DexOff.totalResidual) = sF.readU64 (dData + DexOff.totalResidual) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx => hM2Out x (by
              rintro (h | h | h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
              exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
              exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
              exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
          have hMR' : s'.readU64 (mData + MktOff.realizedPool) = sF.readU64 (mData + MktOff.realizedPool) :=
            readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx => hM2Out x (by
              rintro (h | h | h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
              exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
              exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
              exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
          have hMF' : s'.readU64 (mData + MktOff.insFronted) = 0 := by
            rw [readU64_eq_of_memEqRange hNW_MF fun x hx => hM2Out x (by
              rintro (h | h | h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
              exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
              exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
              exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSF_F0]
          have hMax' : s'.readU16 (mData + MktOff.maxFrontBps) = s1.readU16 (mData + MktOff.maxFrontBps) := by
            rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hM2Out (fun x hx hr => by
              rcases hr with h | h | h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
              exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
              exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
              exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSF_Max]
          rw [hI1] at hRS; rw [hF1] at hRA
          refine ⟨fun x hx => ?_, by rw [hSpA, hSpS]; exact hSF_Sp,
            by rw [hI', hR', hSF_D DexOff.totalInsurance (by decide), hSF_D DexOff.totalResidual (by decide), hSF_D DexOff.totalRewards (by decide)] at *; omega,
            hMR'.trans (hSF_M MktOff.realizedPool (by decide) (by decide)),
            fun hP => by omega, fun _ => hMF', fun hne => absurd hResEq hne, hMax'⟩
          rw [hM2Out x (by rintro (h | h | h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
              hSF_Out x hx]
        · simp only [hPos, ↓reduceIte, pure_ok_iff] at hO2; rcases hO2 with ⟨_, hs'⟩; subst s'
          exact ⟨hSF_Out, hSF_Sp,
            by rw [hSF_D DexOff.totalInsurance (by decide), hSF_D DexOff.totalResidual (by decide), hSF_D DexOff.totalRewards (by decide)],
            hSF_M MktOff.realizedPool (by decide) (by decide),
            fun hP => by omega, fun _ => hSF_F0, fun hne => absurd hResEq hne, hSF_Max⟩
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hO2; rcases hO2 with ⟨_, hs'⟩; subst s'
        exact ⟨hSF_Out, hSF_Sp,
          by rw [hSF_D DexOff.totalInsurance (by decide), hSF_D DexOff.totalResidual (by decide), hSF_D DexOff.totalRewards (by decide)],
          hSF_M MktOff.realizedPool (by decide) (by decide),
          fun _ => hSF_M MktOff.insurance (by decide) (by decide),
          fun _ => hSF_F0, fun hne => absurd hResEq hne, hSF_Max⟩
    · simp only [hRes, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hO; rcases hO with ⟨_, hs'⟩; subst s'
      have hNotRes : s1.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := fun h => hRes (beq_iff_eq.mpr h)
      exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl, fun _ => rfl, fun h => absurd h hNotRes, fun _ => rfl, rfl⟩
  unfold Program.sweepResolvedDust at hok
  have hok := bind_loadU64_ok hok
  by_cases hP0 : s.readU64 (mData + MktOff.totalPosPnl) = 0
  · simp only [hP0, beq_self_eq_true, ↓reduceIte] at hok
    have hok := bind_loadU64_ok (bind_loadU64_ok hok)
    -- Finish helper combining any dust-step `s → s1` with `hOrphanJp`
    have hCombine : ∀ (s1 : SvmState),
        memEqOutside s1.mem s.mem (SweepDustFootprint dData mData) → s1.stackSp = s.stackSp →
        (s1.readU64 (dData + DexOff.totalInsurance)).toNat + (s1.readU64 (dData + DexOff.totalResidual)).toNat +
          (s1.readU64 (dData + DexOff.totalRewards)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat +
          (s.readU64 (dData + DexOff.totalRewards)).toNat →
        s1.readU64 (mData + MktOff.realizedPool) = 0 →
        (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s1.readU64 (mData + MktOff.insurance)).toNat →
        s1.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) →
        s1.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) →
        s1.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) →
        (do
          if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
            storeU64 mData MktOff.insFronted 0
            if (s.readU64 (mData + MktOff.totalInsShares)) == 0 && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then
              let orphanIns ← loadU64 mData MktOff.insurance
              if orphanIns > 0 then
                storeU64 mData MktOff.insurance 0
                Program.subU64At dData DexOff.totalInsurance orphanIns
                Program.addU64At mData MktOff.rewardAccrued orphanIns
                Program.addU64At dData DexOff.totalRewards orphanIns) s1 = .ok () s' →
        memEqOutside s'.mem s.mem (SweepDustFootprint dData mData) ∧ s'.stackSp = s.stackSp ∧
        (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat +
          (s'.readU64 (dData + DexOff.totalRewards)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat +
          (s.readU64 (dData + DexOff.totalRewards)).toNat ∧
        (s'.readU64 (mData + MktOff.realizedPool)).toNat + ((s.readU64 (mData + MktOff.realizedPool)).toNat - (s'.readU64 (mData + MktOff.realizedPool)).toNat) =
          (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
        (s'.readU64 (mData + MktOff.insFronted)).toNat + ((s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat) =
          (s.readU64 (mData + MktOff.insFronted)).toNat ∧
        (s.readU64 (mData + MktOff.totalPosPnl) = 0 → (s'.readU64 (mData + MktOff.realizedPool)).toNat = 0) ∧
        (s.readU64 (mData + MktOff.totalPosPnl) = 0 → s.readU8 (mData + MktOff.status) = STATUS_RESOLVED →
          (s'.readU64 (mData + MktOff.insFronted)).toNat = 0 ∧
          (s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat =
            (s.readU64 (mData + MktOff.insFronted)).toNat) ∧
        (s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED →
          (s'.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat ∧
          (s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat = 0) ∧
        (s.readU64 (mData + MktOff.totalPosPnl) ≠ 0 → s' = s) ∧
        (0 < (s.readU64 (mData + MktOff.totalInsShares)).toNat →
          (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat) ∧
        (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s') ∧
        (s.readU16 (mData + MktOff.maxFrontBps) = 0 → SvmMktFrontingInv mData s →
          (s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat = 0 ∧
          (s'.readU64 (mData + MktOff.insFronted)).toNat = 0) :=
      fun s1 hM1 hSp1 hBal1 hMR1 hIns1 hF1 hSt1 hMax1 hTail => by
      have ⟨hM2, hSp2, hBal2, hMR2, hPos2, hRes2, hNotRes2, hMax2⟩ := hOrphanJp (s.readU64 (mData + MktOff.totalInsShares)) s1 hTail
      have hFLe : (s'.readU64 (mData + MktOff.insFronted)).toNat ≤ (s.readU64 (mData + MktOff.insFronted)).toNat := by
        by_cases hR : s.readU8 (mData + MktOff.status) = STATUS_RESOLVED
        · rw [hRes2 (hSt1.trans hR)]; exact Nat.zero_le _
        · rw [hNotRes2 (by rw [hSt1]; exact hR), hF1]; exact Nat.le_refl _
      refine ⟨memEqOutside_trans hM2 hM1, hSp2.trans hSp1, hBal2.trans hBal1, ?_, by omega, ?_, ?_, ?_,
        fun hne => absurd hP0 hne, ?_, ?_, ?_⟩
      · rw [hMR2, hMR1]; have : (0 : UInt64).toNat = 0 := rfl; omega
      · intro _; rw [hMR2, hMR1]; rfl
      · intro _ hR; rw [hRes2 (hSt1.trans hR)]; have : (0 : UInt64).toNat = 0 := rfl; omega
      · intro hNR; rw [hNotRes2 (by rw [hSt1]; exact hNR), hF1]; omega
      · intro hPos; rw [hPos2 hPos]; exact hIns1
      · intro hFr; unfold SvmMktFrontingInv at hFr ⊢
        rw [hMax2, hMax1]; refine ⟨hFr.1, ?_⟩
        by_cases hR : s.readU8 (mData + MktOff.status) = STATUS_RESOLVED
        · rw [hRes2 (hSt1.trans hR)]; simp
        · rw [hNotRes2 (by rw [hSt1]; exact hR), hF1]
          exact Nat.le_trans hFr.2 (Nat.mul_le_mul_right _ (by omega))
      · intro hMax0 hFr
        have hF0 := svmMktFrontingInv_zero_of_maxFrontZero hFr hMax0
        rw [hF0] at hFLe ⊢; have : (0 : UInt64).toNat = 0 := rfl; omega
    have hok : (if s.readU64 (mData + MktOff.realizedPool) > 0 then
        (do storeU64 mData MktOff.realizedPool 0
            Program.subU64At dData DexOff.totalResidual (s.readU64 (mData + MktOff.realizedPool))
            if s.readU64 (mData + MktOff.totalInsShares) > 0 then do
              Program.addU64At mData MktOff.insurance (s.readU64 (mData + MktOff.realizedPool))
              Program.addU64At dData DexOff.totalInsurance (s.readU64 (mData + MktOff.realizedPool))
              (do if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
                    storeU64 mData MktOff.insFronted 0
                    if s.readU64 (mData + MktOff.totalInsShares) == 0 && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then
                      let orphanIns ← loadU64 mData MktOff.insurance
                      if orphanIns > 0 then
                        storeU64 mData MktOff.insurance 0
                        Program.subU64At dData DexOff.totalInsurance orphanIns
                        Program.addU64At mData MktOff.rewardAccrued orphanIns
                        Program.addU64At dData DexOff.totalRewards orphanIns)
            else if !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then do
              Program.addU64At mData MktOff.rewardAccrued (s.readU64 (mData + MktOff.realizedPool))
              Program.addU64At dData DexOff.totalRewards (s.readU64 (mData + MktOff.realizedPool))
              (do if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
                    storeU64 mData MktOff.insFronted 0
                    if s.readU64 (mData + MktOff.totalInsShares) == 0 && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then
                      let orphanIns ← loadU64 mData MktOff.insurance
                      if orphanIns > 0 then
                        storeU64 mData MktOff.insurance 0
                        Program.subU64At dData DexOff.totalInsurance orphanIns
                        Program.addU64At mData MktOff.rewardAccrued orphanIns
                        Program.addU64At dData DexOff.totalRewards orphanIns)
            else do
              Program.addU64At mData MktOff.insurance (s.readU64 (mData + MktOff.realizedPool))
              Program.addU64At dData DexOff.totalInsurance (s.readU64 (mData + MktOff.realizedPool))
              (do if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
                    storeU64 mData MktOff.insFronted 0
                    if s.readU64 (mData + MktOff.totalInsShares) == 0 && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then
                      let orphanIns ← loadU64 mData MktOff.insurance
                      if orphanIns > 0 then
                        storeU64 mData MktOff.insurance 0
                        Program.subU64At dData DexOff.totalInsurance orphanIns
                        Program.addU64At mData MktOff.rewardAccrued orphanIns
                        Program.addU64At dData DexOff.totalRewards orphanIns))
        else
          (do if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
                storeU64 mData MktOff.insFronted 0
                if s.readU64 (mData + MktOff.totalInsShares) == 0 && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then
                  let orphanIns ← loadU64 mData MktOff.insurance
                  if orphanIns > 0 then
                    storeU64 mData MktOff.insurance 0
                    Program.subU64At dData DexOff.totalInsurance orphanIns
                    Program.addU64At mData MktOff.rewardAccrued orphanIns
                    Program.addU64At dData DexOff.totalRewards orphanIns)) s = .ok () s' := hok
    by_cases hDpos : s.readU64 (mData + MktOff.realizedPool) > 0
    · simp only [hDpos, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hSt0, hok⟩
      rw [storeU64_ok_iff] at hSt0; subst sa
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hSubR, hDest⟩
      have ⟨hMS, hSpS, hRS⟩ := subU64At_step hd (by decide) hSubR
      have hMR := hNW_M MktOff.realizedPool (by decide)
      have hSbOut : memEqOutside sb.mem s.mem (fun x => inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x) :=
        fun x hx => by rw [hMS x (fun h => hx (Or.inr h)), mem_writeU64_outside_span s _ x _ hMR (fun h => hx (Or.inl h))]
      have hR0 : (s.writeU64 (mData + MktOff.realizedPool) 0).readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) :=
        readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx =>
          mem_writeU64_outside_span s _ x _ hMR (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
      rw [hR0] at hRS
      have hSbMR : sb.readU64 (mData + MktOff.realizedPool) = 0 := by
        rw [readU64_eq_of_memEqRange hMR fun x hx => hMS x (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx),
            SvmState.readU64_writeU64_same]
      have hSbD := fun o hf' hdj => readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hSbOut x (by rintro (h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h; exact spanValid_field_disj hd hf' (by decide) hdj hx h)
      have hSbM := fun o hf' hdj => readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hSbOut x (by rintro (h | h); exact spanValid_field_disj hm hf' (by decide) hdj hx h; exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h)
      have hInSt : inSpan (mData + MktOff.status) 1 (mData + MktOff.status) :=
        ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      have hSbSt : sb.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) :=
        hSbOut _ (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h)
      have hSbMax : sb.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
        DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hSbOut fun x hx hr => by
          rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      have hRouteIns : (do Program.addU64At mData MktOff.insurance (s.readU64 (mData + MktOff.realizedPool)); Program.addU64At dData DexOff.totalInsurance (s.readU64 (mData + MktOff.realizedPool)); (do if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then storeU64 mData MktOff.insFronted 0; if (s.readU64 (mData + MktOff.totalInsShares)) == 0 && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then let orphanIns ← loadU64 mData MktOff.insurance; if orphanIns > 0 then storeU64 mData MktOff.insurance 0; Program.subU64At dData DexOff.totalInsurance orphanIns; Program.addU64At mData MktOff.rewardAccrued orphanIns; Program.addU64At dData DexOff.totalRewards orphanIns)) sb = .ok () s' →
          memEqOutside s'.mem s.mem (SweepDustFootprint dData mData) ∧ s'.stackSp = s.stackSp ∧
          (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat +
            (s'.readU64 (dData + DexOff.totalRewards)).toNat =
          (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat +
            (s.readU64 (dData + DexOff.totalRewards)).toNat ∧
          (s'.readU64 (mData + MktOff.realizedPool)).toNat + ((s.readU64 (mData + MktOff.realizedPool)).toNat - (s'.readU64 (mData + MktOff.realizedPool)).toNat) =
            (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
          (s'.readU64 (mData + MktOff.insFronted)).toNat + ((s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat) =
            (s.readU64 (mData + MktOff.insFronted)).toNat ∧
          (s.readU64 (mData + MktOff.totalPosPnl) = 0 → (s'.readU64 (mData + MktOff.realizedPool)).toNat = 0) ∧
          (s.readU64 (mData + MktOff.totalPosPnl) = 0 → s.readU8 (mData + MktOff.status) = STATUS_RESOLVED →
            (s'.readU64 (mData + MktOff.insFronted)).toNat = 0 ∧
            (s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat =
              (s.readU64 (mData + MktOff.insFronted)).toNat) ∧
          (s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED →
            (s'.readU64 (mData + MktOff.insFronted)).toNat = (s.readU64 (mData + MktOff.insFronted)).toNat ∧
            (s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat = 0) ∧
          (s.readU64 (mData + MktOff.totalPosPnl) ≠ 0 → s' = s) ∧
          (0 < (s.readU64 (mData + MktOff.totalInsShares)).toNat →
            (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat) ∧
          (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s') ∧
          (s.readU16 (mData + MktOff.maxFrontBps) = 0 → SvmMktFrontingInv mData s →
            (s.readU64 (mData + MktOff.insFronted)).toNat - (s'.readU64 (mData + MktOff.insFronted)).toNat = 0 ∧
            (s'.readU64 (mData + MktOff.insFronted)).toNat = 0) := fun hRI => by
        rw [bind_ok_iff] at hRI; rcases hRI with ⟨_, sc, h1, hRI2⟩
        rw [bind_ok_iff] at hRI2; rcases hRI2 with ⟨_, s1, h2, hTail⟩
        have ⟨hMA, hSpA, hMI, hDI⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) ((bind_ok_iff _ _ () sb s1).mpr ⟨(), sc, h1, h2⟩)
        rw [hSbM MktOff.insurance (by decide) (by decide)] at hMI
        rw [hSbD DexOff.totalInsurance (by decide) (by decide)] at hDI
        have h1R : s1.readU64 (dData + DexOff.totalResidual) = sb.readU64 (dData + DexOff.totalResidual) :=
          readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
        have h1F : s1.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) := by
          rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalRewards (by decide)) fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h), hSbD _ (by decide) (by decide)]
        have h1MR : s1.readU64 (mData + MktOff.realizedPool) = 0 := by
          rw [readU64_eq_of_memEqRange hMR fun x hx => hMA x (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbMR]
        have h1MF : s1.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) := by
          rw [readU64_eq_of_memEqRange hNW_MF fun x hx => hMA x (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbM MktOff.insFronted (by decide) (by decide)]
        have h1St : s1.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
          rw [show s1.readU8 (mData + MktOff.status) = sb.readU8 (mData + MktOff.status) from
                hMA _ (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h), hSbSt]
        have h1Max : s1.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
          rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMA (fun x hx hr => by
                rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbMax]
        exact hCombine s1 (fun x hx => by rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))); exact hx (Or.inr (Or.inr (Or.inl h)))), hSbOut x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact hx (Or.inr (Or.inl h)))])
          (hSpA.trans hSpS) (by rw [h1R, h1F]; omega) h1MR (by omega) h1MF h1St h1Max hTail
      by_cases hSh : s.readU64 (mData + MktOff.totalInsShares) > 0
      · simp only [hSh, ↓reduceIte] at hDest; exact hRouteIns hDest
      · simp only [hSh, ↓reduceIte] at hDest
        rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hDest with ⟨isZ, _, hDest2⟩
        by_cases hNZ : (!isZ) = true
        · simp only [hNZ, ↓reduceIte] at hDest2
          rw [bind_ok_iff] at hDest2; rcases hDest2 with ⟨_, sc, h1, hDest3⟩
          rw [bind_ok_iff] at hDest3; rcases hDest3 with ⟨_, s1, h2, hTail⟩
          have ⟨hMA, hSpA, _, hDF⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) ((bind_ok_iff _ _ () sb s1).mpr ⟨(), sc, h1, h2⟩)
          rw [hSbD DexOff.totalRewards (by decide) (by decide)] at hDF
          have h1R : s1.readU64 (dData + DexOff.totalResidual) = sb.readU64 (dData + DexOff.totalResidual) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
          have h1I : s1.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance) := by
            rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h), hSbD _ (by decide) (by decide)]
          have h1MI : s1.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) := by
            rw [readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx => hMA x (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbM _ (by decide) (by decide)]
          have h1MR : s1.readU64 (mData + MktOff.realizedPool) = 0 := by
            rw [readU64_eq_of_memEqRange hMR fun x hx => hMA x (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbMR]
          have h1MF : s1.readU64 (mData + MktOff.insFronted) = s.readU64 (mData + MktOff.insFronted) := by
            rw [readU64_eq_of_memEqRange hNW_MF fun x hx => hMA x (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbM MktOff.insFronted (by decide) (by decide)]
          have h1St : s1.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) := by
            rw [show s1.readU8 (mData + MktOff.status) = sb.readU8 (mData + MktOff.status) from
                  hMA _ (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInSt h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInSt h), hSbSt]
          have h1Max : s1.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
            rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMA (fun x hx hr => by
                  rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hSbMax]
          exact hCombine s1 (fun x hx => by rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))), hSbOut x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact hx (Or.inr (Or.inl h)))])
            (hSpA.trans hSpS) (by rw [h1R, h1I]; omega) h1MR (by rw [h1MI]; exact Nat.le_refl _) h1MF h1St h1Max hTail
        · simp only [hNZ, Bool.false_eq_true, ↓reduceIte] at hDest2; exact hRouteIns hDest2
    · simp only [hDpos, ↓reduceIte] at hok
      have hR0 : s.readU64 (mData + MktOff.realizedPool) = 0 := UInt64.toNat_inj.mp (by
        have : ¬ 0 < (s.readU64 (mData + MktOff.realizedPool)).toNat := fun h => hDpos (UInt64.lt_iff_toNat_lt.mpr h)
        have : (0 : UInt64).toNat = 0 := rfl; omega)
      exact hCombine s (memEqOutside_refl _ _) rfl rfl hR0 (Nat.le_refl _) rfl rfl rfl hok
  · have hP0f : (s.readU64 (mData + MktOff.totalPosPnl) == 0) = false := beq_false_of_ne hP0
    simp only [hP0f, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, rfl, rfl, by omega, by omega,
      fun h => absurd h hP0, fun h _ => absurd h hP0, fun _ => ⟨rfl, by omega⟩,
      fun _ => rfl, fun _ => Nat.le_refl _, id,
      fun hMax0 hFr => by rw [svmMktFrontingInv_zero_of_maxFrontZero hFr hMax0]; exact ⟨by omega, rfl⟩⟩

/-! ===========================================================================
    SECTION 3: KERNEL SPECS 7, 8, 9, 11, 12
               (`syncLegMargins`, `freeLegIfEmpty`, `settleAndRefreshLeg`,
                `applyExecSpread`, `validateMatcherLeg`, `checkFundingCfg`,
                `computeBuiltInFunding`, `checkAllLegsFreshLoop`)
    =========================================================================== -/

/-! #### Kernel 7a & 7b: `syncLegMargins` & `freeLegIfEmpty` -/

def SyncLegFootprint (fData slotIdx : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (fData + PflOff.capital) 8 x ∨
    inSpan (fData + PflOff.totalLockedMm) 8 x ∨
    inSpan (fData + PflOff.totalMm) 8 x ∨
    inSpan (fData + PflOff.totalIm) 8 x ∨
    inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x

theorem kernel_syncLegMargins_spec (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (SyncLegFootprint fData slotIdx)) ∧
    StackStep s s' 40 ∧
    -- Exact zero-sum internal rebalance: `freeCapital + totalLockedMm` is BIT-FOR-BIT INVARIANT!
    (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
    (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.syncLegMargins at hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
  have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
  have hSp1 := hSt1.room_after (need := 32) hSp
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newMm, s2, hMm, hok⟩
  have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec eff _ _ _ newMm s1 s2 (hSp1.mono (by omega)) hMm
  have hSp2 := hSt2.room_after (need := 16) hSp1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨newIm, s3, hIm, hok⟩
  have ⟨_, hAcc3, hSt3⟩ := computeMarginWithFloor_spec eff _ _ _ newIm s2 s3 hSp2 hIm
  have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
  have hSt03 : StackStep s s3 40 := (hSt1.trans hSt2).trans hSt3
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newTotMm, _, hok⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨newTotIm, _, hok⟩
  -- 7 fixed stores to header.{totalMm, totalIm} and lp.{cachedMm, cachedIm, lastRefreshSlot, bankruptMark, postOracle}
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hA, hok⟩; rw [storeU64_ok_iff] at hA; subst sa
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hB, hok⟩; rw [storeU64_ok_iff] at hB; subst sb
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sc, hC, hok⟩; rw [storeU64_ok_iff] at hC; subst sc
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sd, hD, hok⟩; rw [storeU64_ok_iff] at hD; subst sd
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, se, hE, hok⟩; rw [storeU64_ok_iff] at hE; subst se
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, sf1, hF, hok⟩; rw [storeU8_ok_iff] at hF; subst sf1
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hG, hok⟩; rw [storeU8_ok_iff] at hG
  have hS4Out : memEqOutside s4.mem s3.mem (fun x =>
      inSpan (fData + PflOff.totalMm) 8 x ∨ inSpan (fData + PflOff.totalIm) 8 x ∨
      inSpan lp PflOff.legStride x) ∧ s4.stackSp = s3.stackSp := by
    subst s4
    refine ⟨fun x hx => ?_, rfl⟩
    have hInL : ∀ off w : UInt64, off.toNat + w.toNat ≤ PflOff.legStride.toNat → ¬ inSpan (lp + off) w x :=
      fun off w hfit hin => hx (Or.inr (Or.inr (hLpV.inSpan_sub hfit hin)))
    rw [mem_writeU8_outside _ _ x _ (hInL LegOff.postOracle 1 (by decide)),
        mem_writeU8_outside _ _ x _ (hInL LegOff.bankruptMark 1 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (hInL LegOff.lastRefreshSlot 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (hInL LegOff.cachedIm 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (hInL LegOff.cachedMm 8 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun h => hx (Or.inr (Or.inl h))),
        mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun h => hx (Or.inl h))]
  have hS4Cap : s4.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) := by
    rw [readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => hS4Out.1 x (by
          rintro (h | h | h)
          · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub (by decide) hx)),
        hf.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc03 (fun _ h => Or.inl h)) (fun _ _ h => h)]
  have hS4Lock : s4.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
    rw [readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => hS4Out.1 x (by
          rintro (h | h | h)
          · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub (by decide) hx)),
        hf.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc03 (fun _ h => Or.inl h)) (fun _ _ h => h)]
  -- Rebalance branch on `oldLock` vs `newMm`
  have hok := bind_loadU64_ok hok
  have hTail : memEqOutside s'.mem s4.mem (fun x =>
      inSpan (fData + PflOff.capital) 8 x ∨ inSpan (fData + PflOff.totalLockedMm) 8 x ∨
      inSpan (lp + LegOff.lockedMm) 8 x) ∧ s'.stackSp = s4.stackSp ∧
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s4.readU64 (fData + PflOff.capital)).toNat + (s4.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    by_cases hGt : s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) > newMm
    · simp only [hGt, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hStL, hok⟩; rw [storeU64_ok_iff] at hStL; subst s4a
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hSubL, hAddC⟩
      have ⟨hML, hSpL, hRL⟩ := subU64At_step hf (by decide) hSubL
      have ⟨hMC, hSpC, hRC⟩ := addU64At_step hf (by decide) hAddC
      have hReadL4a : (s4.writeU64 (lp + LegOff.lockedMm) newMm).readU64 (fData + PflOff.totalLockedMm) = s4.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
          mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
            not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
      have hReadC4b : s4b.readU64 (fData + PflOff.capital) = s4.readU64 (fData + PflOff.capital) :=
        readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => by
          rw [hML x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx),
              mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
                not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)]
      have hReadL' : s'.readU64 (fData + PflOff.totalLockedMm) = s4b.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
          hMC x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)
      rw [hReadL4a] at hRL; rw [hReadC4b] at hRC
      refine ⟨fun x hx => ?_, hSpC.trans hSpL, by rw [hReadL']; omega⟩
      rw [hMC x (fun h => hx (Or.inl h)), hML x (fun h => hx (Or.inr (Or.inl h))),
          mem_writeU64_outside_span s4 _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr h)))]
    · simp only [hGt, ↓reduceIte] at hok
      by_cases hLt : newMm > s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)
      · simp only [hLt, ↓reduceIte] at hok
        have hok := bind_loadU64_ok hok
        let need := newMm - s4.readU64 (lp + LegOff.lockedMm)
        let topUp := if need < s4.readU64 (fData + PflOff.capital) then need else s4.readU64 (fData + PflOff.capital)
        have hTopLe : topUp.toNat ≤ (s4.readU64 (fData + PflOff.capital)).toNat := by
          change (if need < s4.readU64 (fData + PflOff.capital) then need else s4.readU64 (fData + PflOff.capital)).toNat ≤ _
          by_cases h : need < s4.readU64 (fData + PflOff.capital)
          · simp only [h, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp h; omega
          · simp only [h, ↓reduceIte]; exact Nat.le_refl _
        change (if topUp > 0 then (storeU64 fData PflOff.capital (s4.readU64 (fData + PflOff.capital) - topUp) >>= fun _ => Program.addU64At fData PflOff.totalLockedMm topUp >>= fun _ => storeU64 lp LegOff.lockedMm (s4.readU64 (lp + LegOff.lockedMm) + topUp)) else pure ()) s4 = .ok () s' at hok
        by_cases hPos : topUp > 0
        · simp only [hPos, ↓reduceIte] at hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hStC, hok⟩; rw [storeU64_ok_iff] at hStC; subst s4a
          rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL; subst s'
          have ⟨hML, hSpL, hRL⟩ := addU64At_step hf (by decide) hAddL
          have hReadL4a : (s4.writeU64 (fData + PflOff.capital) (s4.readU64 (fData + PflOff.capital) - topUp)).readU64 (fData + PflOff.totalLockedMm) = s4.readU64 (fData + PflOff.totalLockedMm) :=
            readU64_writeU64_field_disj s4 fData PflOff.totalLockedMm PflOff.capital (s4.readU64 (fData + PflOff.capital) - topUp) (by decide)
              (by have := hf.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide); omega)
              (by have := hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide); omega)
          have hReadC' : (s4b.writeU64 (lp + LegOff.lockedMm) (s4.readU64 (lp + LegOff.lockedMm) + topUp)).readU64 (fData + PflOff.capital) = s4.readU64 (fData + PflOff.capital) - topUp := by
            have h1 : (s4b.writeU64 (lp + LegOff.lockedMm) (s4.readU64 (lp + LegOff.lockedMm) + topUp)).readU64 (fData + PflOff.capital) =
                (s4.writeU64 (fData + PflOff.capital) (s4.readU64 (fData + PflOff.capital) - topUp)).readU64 (fData + PflOff.capital) :=
              readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => by
                rw [mem_writeU64_outside_span s4b _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
                      not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx),
                    hML x (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)]
            rw [h1, SvmState.readU64_writeU64_same]
          have hReadL' : (s4b.writeU64 (lp + LegOff.lockedMm) (s4.readU64 (lp + LegOff.lockedMm) + topUp)).readU64 (fData + PflOff.totalLockedMm) = s4b.readU64 (fData + PflOff.totalLockedMm) :=
            readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
              mem_writeU64_outside_span s4b _ x _ (hNW_L LegOff.lockedMm (by decide)) fun hxL =>
                not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
          rw [hReadL4a] at hRL
          refine ⟨fun x hx => ?_, hSpL, by rw [hReadC', hReadL', u64_sub_toNat_noWrap hTopLe]; omega⟩
          rw [mem_writeU64_outside_span s4b _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr h))),
              hML x (fun h => hx (Or.inr (Or.inl h))),
              mem_writeU64_outside_span s4 _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inl h))]
        · simp only [hPos, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
          exact ⟨memEqOutside_refl _ _, rfl, rfl⟩
      · simp only [hLt, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
        exact ⟨memEqOutside_refl _ _, rfl, rfl⟩
  refine ⟨fun x hx => ?_, by unfold StackStep at hSt03 ⊢; rw [hTail.2.1, hS4Out.2]; exact hSt03,
    by rw [hTail.2.2, hS4Cap, hS4Lock]⟩
  rw [hTail.1 x (by rintro (h | h | h); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h))))))),
      hS4Out.1 x (by rintro (h | h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))),
      hAcc03 x (fun h => hx (Or.inl h))]

/-- `Program.syncLegMargins` never mutates `active`, `side`, `marketId`, `rawBasis`, or `entryK`
    on `slotIdx` (it writes only `cachedMm`, `cachedIm`, `lastRefreshSlot`, `bankruptMark`,
    `postOracle`, `lockedMm`, and portfolio header totals). -/
theorem kernel_syncLegMargins_preserves_leg_id (mData fData slotIdx curSlot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
    s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
    s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
    s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  -- Tight write footprint inside `lp`: only `{bankruptMark, postOracle, cachedMm, cachedIm, lastRefreshSlot, lockedMm}`
  let W : UInt64 → Prop := fun x =>
    x.toNat < STACK_MEM_HI.toNat ∨
    inSpan fData PflOff.headerSize x ∨
    inSpan (lp + LegOff.bankruptMark) 1 x ∨
    inSpan (lp + LegOff.postOracle) 1 x ∨
    inSpan (lp + LegOff.cachedMm) 8 x ∨
    inSpan (lp + LegOff.cachedIm) 8 x ∨
    inSpan (lp + LegOff.lastRefreshSlot) 8 x ∨
    inSpan (lp + LegOff.lockedMm) 8 x
  have hOutW : memEqOutside s'.mem s.mem W := by
    unfold Program.syncLegMargins at hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨eff, s1, hEff, hok⟩
    have ⟨hAcc1, hSt1⟩ := legEffectiveQty_spec mData lp eff s s1 (hSp.mono (by omega)) hEff
    have hSp1 := hSt1.room_after (need := 32) hSp
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨newMm, s2, hMm, hok⟩
    have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec _ _ _ _ newMm s1 s2 (hSp1.mono (by omega)) hMm
    have hSp2 := hSt2.room_after (need := 16) hSp1
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨newIm, s3, hIm, hok⟩
    have ⟨_, hAcc3, _⟩ := computeMarginWithFloor_spec _ _ _ _ newIm s2 s3 hSp2 hIm
    have hAcc03 : AccMemUnchanged s s3 := (hAcc1.trans hAcc2).trans hAcc3
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3a, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3d, hW4, hok⟩; rw [storeU64_ok_iff] at hW4
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3e, hW5, hok⟩; rw [storeU64_ok_iff] at hW5
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3f, hW6, hok⟩; rw [storeU8_ok_iff] at hW6
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hW7, hok⟩; rw [storeU8_ok_iff] at hW7
    have hM04 : memEqOutside s4.mem s.mem W := fun x hx => by
      rw [hW7, mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          hW6, mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          hW5, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lastRefreshSlot (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
          hW4, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedIm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
          hW3, mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.cachedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          hW2, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalIm (by decide)) (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
          hW1, mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.totalMm (by decide)) (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
          hAcc03 x (fun h => hx (Or.inl h))]
    have hok := bind_loadU64_ok hok
    have hM4' : memEqOutside s'.mem s4.mem W := by
      by_cases hGt : s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) > newMm
      · simp only [hGt, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStL, hok⟩; rw [storeU64_ok_iff] at hStL; subst sa
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hSubL, hAddC⟩
        have ⟨hML, _, _⟩ := subU64At_step hf (by decide) hSubL
        have ⟨hMC, _, _⟩ := addU64At_step hf (by decide) hAddC
        intro x hx
        rw [hMC x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
            hML x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
            mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))]
      · simp only [hGt, ↓reduceIte] at hok
        by_cases hLt : newMm > s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm)
        · simp only [hLt, ↓reduceIte] at hok
          have hok := bind_loadU64_ok hok
          by_cases hPos : (if newMm - s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) < s4.readU64 (fData + PflOff.capital)
              then newMm - s4.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) else s4.readU64 (fData + PflOff.capital)) > 0
          · simp only [hPos, ↓reduceIte] at hok
            rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hStC, hok⟩; rw [storeU64_ok_iff] at hStC; subst sa
            rw [bind_ok_iff] at hok; rcases hok with ⟨_, sb, hAddL, hStL⟩; rw [storeU64_ok_iff] at hStL; subst s'
            have ⟨hML, _, _⟩ := addU64At_step hf (by decide) hAddL
            intro x hx
            rw [mem_writeU64_outside_span _ _ x _ (hNW_L LegOff.lockedMm (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
                hML x (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h)))),
                mem_writeU64_outside_span _ _ x _ (hNW_F PflOff.capital (by decide)) (fun h => hx (Or.inr (Or.inl (hHdrV.inSpan_sub (by decide) h))))]
          · simp only [hPos, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; exact memEqOutside_refl _ _
        · simp only [hLt, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'; exact memEqOutside_refl _ _
    exact memEqOutside_trans hM4' hM04
  have hNotW : ∀ o w : UInt64, o.toNat + w.toNat ≤ PflOff.legStride.toNat → 0 < w.toNat →
      ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.bankruptMark, size := 1 } = true →
      ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.postOracle, size := 1 } = true →
      ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedMm, size := 8 } = true →
      ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.cachedIm, size := 8 } = true →
      ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lastRefreshSlot, size := 8 } = true →
      ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
      ∀ x, inSpan (lp + o) w x → ¬ W x := fun o w hf' hw d1 d2 d3 d4 d5 d6 x hx => by
    rintro (hSt | hH | h1 | h2 | h3 | h4 | h5 | h6)
    · have := (hLpV.off_noWrap hf' hw).2.2; dsimp only [lp] at hx; unfold inSpan at hx; omega
    · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) hH
    · exact spanValid_field_disj hLpV hf' (by decide) d1 hx h1
    · exact spanValid_field_disj hLpV hf' (by decide) d2 hx h2
    · exact spanValid_field_disj hLpV hf' (by decide) d3 hx h3
    · exact spanValid_field_disj hLpV hf' (by decide) d4 hx h4
    · exact spanValid_field_disj hLpV hf' (by decide) d5 hx h5
    · exact spanValid_field_disj hLpV hf' (by decide) d6 hx h6
  have hIn1 : ∀ o : UInt64, inSpan (lp + o) 1 (lp + o) := fun o =>
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  exact ⟨DoStep.readU8_eq_of_mem_eq_outside hOutW (hNotW LegOff.active 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (hIn1 _)),
    DoStep.readU8_eq_of_mem_eq_outside hOutW (hNotW LegOff.side 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ (hIn1 _)),
    DoStep.readU64_eq_of_mem_eq_outside (hNW_L LegOff.marketId (by decide)) hOutW (hNotW LegOff.marketId 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    DoStep.readU64_eq_of_mem_eq_outside (hNW_L LegOff.rawBasis (by decide)) hOutW (hNotW LegOff.rawBasis 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    DoStep.readU64_eq_of_mem_eq_outside (hNW_L LegOff.entryK (by decide)) hOutW (hNotW LegOff.entryK 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩

def FreeLegFootprint (fData slotIdx : Ptr) : UInt64 → Prop :=
  fun x => inSpan (fData + PflOff.legCount) 1 x ∨ inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x

theorem kernel_freeLegIfEmpty_spec (fData slotIdx : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hok : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    memEqOutside s'.mem s.mem (FreeLegFootprint fData slotIdx) ∧ s'.stackSp = s.stackSp ∧
    s'.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧
    s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hFrame : memEqOutside s'.mem s.mem (FreeLegFootprint fData slotIdx) →
      s'.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) ∧
      s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := fun hM =>
    ⟨readU64_eq_of_memEqRange (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
      hM x (by rintro (h | h); exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h; exact not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub (by decide) hx)),
     readU64_eq_of_memEqRange (hf.off_noWrap (off := PflOff.totalLockedMm) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
      hM x (by rintro (h | h); exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h; exact not_inSpan_of_spansDisjoint hDisjHdrLp h (hHdrV.inSpan_sub (by decide) hx))⟩
  unfold Program.freeLegIfEmpty at hok
  have hok := bind_loadU8_ok hok
  by_cases hAct : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = true
  · simp only [hAct, ↓reduceIte] at hok
    have hok := bind_loadU8_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    by_cases hEmp : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true
    · simp only [hEmp, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hZero, hok⟩
      have hok := bind_loadU8_ok hok; rw [storeU8_ok_iff] at hok; subst s'
      have hNWz : (Program.legPtrAt fData slotIdx + 0).toNat + (PflOff.legStride >>> 3).toNat * 8 ≤ 2 ^ 64 := by
        rw [u64_add_0]; have : (PflOff.legStride >>> 3).toNat = 13 := by decide
        have := hLpV.2; have : PflOff.legStride.toNat = 104 := rfl; omega
      have hWZero := zeroWordsLoop_writesWithin (Program.legPtrAt fData slotIdx) 0 (PflOff.legStride >>> 3) hNWz (by decide) s () s1 hZero
      have hSpZero := zeroWordsLoop_stackSp (Program.legPtrAt fData slotIdx) 0 (PflOff.legStride >>> 3) s s1 hZero
      have hMem : memEqOutside (s1.writeU8 (fData + PflOff.legCount)
          (if s1.readU8 (fData + PflOff.legCount) > 0 then s1.readU8 (fData + PflOff.legCount) - 1 else 0)).mem s.mem (FreeLegFootprint fData slotIdx) := fun x hx => by
        rw [mem_writeU8_outside s1 _ x _ (fun h => hx (Or.inl h)),
            hWZero x (fun hin => hx (Or.inr (by
              unfold inSpanNat at hin; rw [u64_add_0] at hin
              have : (PflOff.legStride >>> 3).toNat = 13 := by decide
              have : PflOff.legStride.toNat = 104 := rfl; unfold inSpan; omega)))]
      exact ⟨hMem, hSpZero, hFrame hMem⟩
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
      exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl⟩
  · simp only [hAct, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl⟩

/-- `Program.freeLegIfEmpty` either leaves `s' = s`, OR zeroes an already-flat (`side = SIDE_FLAT`,
    `rawBasis = 0`) leg slot so `s'.readU8 (lp + LegOff.active) = 0`. -/
theorem kernel_freeLegIfEmpty_state (fData slotIdx : UInt64) (s s' : SvmState)
    (hf : PflPtrValid fData) (hIdx : slotIdx.toNat < 8)
    (hok : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    let lp := Program.legPtrAt fData slotIdx
    s' = s ∨ (s.readU8 (lp + LegOff.side) = SIDE_FLAT ∧
      s.readU64 (lp + LegOff.rawBasis) = 0 ∧
      s'.readU8 (lp + LegOff.active) = 0) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  unfold Program.freeLegIfEmpty at hok
  have hok := bind_loadU8_ok hok
  by_cases hAct : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.active) != 0) = true
  · simp only [hAct, ↓reduceIte] at hok
    have hok := bind_loadU8_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    by_cases hEmp : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_FLAT &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) == 0 &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.posPnl) == 0 &&
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.lockedMm) == 0) = true
    · simp only [hEmp, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hZero, hok⟩
      have hok := bind_loadU8_ok hok; rw [storeU8_ok_iff] at hok; subst s'
      simp only [Bool.and_eq_true, beq_iff_eq] at hEmp
      right; refine ⟨hEmp.1.1.1, hEmp.1.1.2, ?_⟩
      -- `zeroWordsLoop lp 0 13` writes `0` at `lp + 0` (`LegOff.active`), and `storeU8 fData legCount` is disjoint!
      have hDisjCnt : lp + LegOff.active ≠ fData + PflOff.legCount := fun heq => by
        have hInL : inSpan lp PflOff.legStride (lp + LegOff.active) :=
          hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide)
            ⟨Nat.le_refl _, by dsimp only [lp]; have : (1 : UInt64).toNat = 1 := rfl; omega⟩
        have hInH : inSpan fData PflOff.headerSize (fData + PflOff.legCount) :=
          hHdrV.inSpan_sub (off := PflOff.legCount) (w := 1) (by decide)
            ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
        rw [heq] at hInL
        exact not_inSpan_of_spansDisjoint hDisjHdrLp hInL hInH
      have hStep1 : s1.readU8 (lp + LegOff.active) = 0 := by
        unfold Program.zeroWordsLoop at hZero
        split at hZero
        · rename_i h0; exact absurd h0 (by decide)
        · rw [bind_ok_iff] at hZero; rcases hZero with ⟨_, s0, hSt0, hRest⟩
          rw [storeU64_ok_iff] at hSt0; subst s0
          have hNWrest : (lp + (0 + 8)).toNat + ((PflOff.legStride >>> 3) - 1).toNat * 8 ≤ 2 ^ 64 := by
            have h2 : ((PflOff.legStride >>> 3) - 1 : UInt64).toNat = 12 := by decide
            have h3 : (lp + 8).toNat = lp.toNat + 8 := (hLpV.off_noWrap (off := 8) (w := 8) (by decide) (by decide)).1
            have hL2 : lp.toNat + PflOff.legStride.toNat < 2 ^ 64 := hLpV.2
            have : PflOff.legStride.toNat = 104 := rfl; rw [show (0 + 8 : UInt64) = 8 from rfl, h3, h2]; omega
          have hOutRest := zeroWordsLoop_writesWithin lp (0 + 8) ((PflOff.legStride >>> 3) - 1) hNWrest (by decide) _ () s1 hRest
          have hNotIn : ¬ inSpanNat (lp + (0 + 8)) (((PflOff.legStride >>> 3) - 1).toNat * 8) (lp + LegOff.active) := by
            unfold inSpanNat
            have h3 : (lp + 8).toNat = lp.toNat + 8 := (hLpV.off_noWrap (off := 8) (w := 8) (by decide) (by decide)).1
            have hAct0 : lp + LegOff.active = lp := by change lp + 0 = lp; exact u64_add_0 lp
            rw [show (0 + 8 : UInt64) = 8 from rfl, h3, hAct0]; omega
          have hEq1 : s1.readU8 (lp + LegOff.active) = (s.writeU64 (lp + 0) 0).readU8 (lp + LegOff.active) :=
            hOutRest (lp + LegOff.active) hNotIn
          rw [hEq1]
          change (s.writeU64 (lp + 0) 0).mem (lp + 0) = 0
          unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
          simp
      change (s1.writeU8 (fData + PflOff.legCount) _).mem (lp + LegOff.active) = 0
      rw [mem_writeU8_ne s1 _ _ _ hDisjCnt]
      exact hStep1
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
      exact Or.inl rfl
  · simp only [hAct, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact Or.inl rfl

/-! #### Kernel 8: `settleAndRefreshLeg` (Unified P1 + P4 + 4-Bucket + Fronting + Other-7-Legs Frozen) -/

def SettleRefreshFootprint (dData mData fData slotIdx : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalInsurance) 8 x ∨
    inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (mData + MktOff.totalPosPnl) 8 x ∨
    inSpan (mData + MktOff.deficitMode) 1 x ∨
    inSpan (mData + MktOff.lastRampSlot) 8 x ∨
    SyncLegFootprint fData slotIdx x

theorem kernel_settleAndRefreshLeg_spec (dData mData fData slotIdx curSlot sf : UInt64)
    (forceHaircut allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    let posPnl1 := (s.readU64 (lp + LegOff.posPnl)).toNat
    let freeCap1 := (s.readU64 (fData + PflOff.capital)).toNat
    let totLock1 := (s.readU64 (fData + PflOff.totalLockedMm)).toNat
    let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
    let freeCap2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let totLock2 := (s'.readU64 (fData + PflOff.totalLockedMm)).toNat
    let dC1 := (s.readU64 (dData + DexOff.totalCapital)).toNat
    let dI1 := (s.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dI2 := (s'.readU64 (dData + DexOff.totalInsurance)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mI1 := (s.readU64 (mData + MktOff.insurance)).toNat
    let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mI2 := (s'.readU64 (mData + MktOff.insurance)).toNat
    let mF2 := (s'.readU64 (mData + MktOff.insFronted)).toNat
    let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
      then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) POS_SCALE.toNat else 0
    memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) ∧
    StackStep s s' 56 ∧
    -- Exact 4-bucket conservation (`Δ(C + I + R) = 0`) & total-NAV fronting conservation
    dC2 + dI2 + dR2 = dC1 + dI1 + dR1 ∧
    (mI2 + mF2 = mI1 + mF1 ∧ dI2 + mF2 = dI1 + mF1 ∧
      (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s') ∧
      (s.readU16 (mData + MktOff.maxFrontBps) = 0 → SvmMktFrontingInv mData s →
        s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
        s'.readU64 (mData + MktOff.insFronted) = 0 ∧
        s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance))) ∧
    -- P1 firewall bound (`freeCap` disappears from shortfall; other legs' `lockedMm` untouched!)
    sf.toNat ≤ loss - posPnl1 - legLock1 ∧
    (freeCap1 + totLock1) - (freeCap1 + legLock1) ≤ freeCap2 + totLock2 ∧
    -- S1(a) bankruptcy latch & U7 open-OI deficit escrow
    (sf ≠ 0 → allowBankrupt = true ∧ s'.readU8 (mData + MktOff.deficitMode) = 1) ∧
    (allowBankrupt = false → sf = 0) ∧
    (sf = 0 → s.readU8 (mData + MktOff.deficitMode) = 0 → s'.readU8 (mData + MktOff.deficitMode) = 0) ∧
    ((0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
      s.readU8 (mData + MktOff.deficitMode) ≠ 0 → s'.readU8 (mData + MktOff.deficitMode) ≠ 0) ∧
    -- P4 pure-Nat value conservation: ∃ gain haircut, haircut + P⁺₂ + R₁ + F₂ + loss = P⁺₁ + R₂ + F₁ + gain + sf
    (∃ gain haircut : Nat,
      gain ≤ (if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ entryK.toNat < kSide.toNat
        then mulDivSatNat rawB.toNat (kSide.toNat - entryK.toNat) POS_SCALE.toNat else 0) ∧
      haircut + mP2 + mR1 + mF2 + loss = mP1 + mR2 + mF1 + gain + sf.toNat) := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  -- Phase 2 helper (from after the `if side != SIDE_FLAT && rawB > 0` block through `realizeWinnerPnl`, `storeU64 posPnl`, `syncLegMargins`, `return sf`)
  have hPhase2 : ∀ (s1 : SvmState) (posPnl1' sf1 : UInt64) (gain loss1 : Nat),
      StackRoom s1 48 →
      memEqOutside s1.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) →
      StackStep s s1 8 →
      (s1.readU64 (dData + DexOff.totalCapital)).toNat + (s1.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s1.readU64 (dData + DexOff.totalResidual)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat →
      (s1.readU64 (mData + MktOff.insurance)).toNat + (s1.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat →
      (s1.readU64 (dData + DexOff.totalInsurance)).toNat + (s1.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat →
      (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s1) →
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat -
          ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat) ≤
        (s1.readU64 (fData + PflOff.capital)).toNat + (s1.readU64 (fData + PflOff.totalLockedMm)).toNat →
      (s1.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
        (s1.readU64 (mData + MktOff.insFronted)).toNat + loss1 =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s1.readU64 (mData + MktOff.realizedPool)).toNat +
        (s.readU64 (mData + MktOff.insFronted)).toNat + gain + sf1.toNat →
      sf1.toNat ≤ loss1 - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat →
      (sf1 ≠ 0 → allowBankrupt = true ∧ s1.readU8 (mData + MktOff.deficitMode) = 1 ∧ posPnl1' = 0) →
      (allowBankrupt = false → sf1 = 0) →
      (sf1 = 0 → s.readU8 (mData + MktOff.deficitMode) = 0 → s1.readU8 (mData + MktOff.deficitMode) = 0) →
      (s.readU8 (mData + MktOff.deficitMode) ≠ 0 → s1.readU8 (mData + MktOff.deficitMode) ≠ 0) →
      (do
        let posPnl2 ← Program.realizeWinnerPnl dData mData fData posPnl1' curSlot forceHaircut
        storeU64 lp LegOff.posPnl posPnl2
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) s1 = .ok sf s' →
      memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) ∧
      StackStep s s' 56 ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat ∧
      ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
         (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
       (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
         (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
       (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s') ∧
       (s.readU16 (mData + MktOff.maxFrontBps) = 0 → SvmMktFrontingInv mData s →
         s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
         s'.readU64 (mData + MktOff.insFronted) = 0 ∧
         s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance))) ∧
      sf.toNat ≤ loss1 - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat -
          ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat) ≤
        (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (sf ≠ 0 → allowBankrupt = true ∧ s'.readU8 (mData + MktOff.deficitMode) = 1) ∧
      (allowBankrupt = false → sf = 0) ∧
      (sf = 0 → s.readU8 (mData + MktOff.deficitMode) = 0 → s'.readU8 (mData + MktOff.deficitMode) = 0) ∧
      ((0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
        s.readU8 (mData + MktOff.deficitMode) ≠ 0 → s'.readU8 (mData + MktOff.deficitMode) ≠ 0) ∧
      (∃ haircut : Nat,
        haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
          (s'.readU64 (mData + MktOff.insFronted)).toNat + loss1 =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat +
          (s.readU64 (mData + MktOff.insFronted)).toNat + gain + sf.toNat) := by
    intro s1 posPnl1' sf1 gain loss1 hSp1 hM1 hSt1 h4b1 hNav1 hDNav1 hFr1 hFw1 hP4_1 hSf1 hLat1 hAb1 hDef1 hDefNe1 hTail
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨pp2, s2, hReal, hTail⟩
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hStPp, hTail⟩
    rw [storeU64_ok_iff] at hStPp; subst s3
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s4, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    have hR := kernel_realizeWinnerPnl_spec dData mData fData posPnl1' curSlot pp2 forceHaircut s1 s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    rcases hR with ⟨hM2, hSt2, _, hFC2ge, _, h4b2, hNav2, hDNav2, hU7_2, hP4_2, _, hDef2, hFr2, _⟩
    have hSp2 : StackRoom (s2.writeU64 (lp + LegOff.posPnl) pp2) 40 := hSt2.room_after (need := 40) hSp1
    have ⟨hM4, hSt4, hCapSync⟩ := kernel_syncLegMargins_spec mData fData slotIdx curSlot _ s4 hf hIdx hSp2 hSync
    have hEqD4 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s4.readU64 (dData + o) = s2.readU64 (dData + o) := fun o hf' => by
      rw [hd.memEqOutside_readU64 hf' hM4 (fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
            · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
            · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
            · exact spanValid_disj_other_acct hd hf hf' (by decide) hDF hx h
            · exact not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx h) (hd.inSpan_sub hf' hx)),
          readU64_eq_of_memEqRange (hNW_D o hf') fun x hx =>
            mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
              not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hd.inSpan_sub hf' hx)]
    have hEqM4 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s4.readU64 (mData + o) = s2.readU64 (mData + o) := fun o hf' => by
      rw [hm.memEqOutside_readU64 hf' hM4 (fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub hf' hx)),
          readU64_eq_of_memEqRange (hNW_M o hf') fun x hx =>
            mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
              not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub hf' hx)]
    have hEqMax4 : s4.readU16 (mData + MktOff.maxFrontBps) = s2.readU16 (mData + MktOff.maxFrontBps) := by
      rw [hm.memEqOutside_readU16 (by decide) hM4 (fun x hx hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hx)),
          DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
            (fun x hx => mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) hx)
            (fun x hx hxL => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub (by decide) hx))]
    have hEqDef4 : s4.readU8 (mData + MktOff.deficitMode) = s2.readU8 (mData + MktOff.deficitMode) := by
      have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
        ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      rw [hm.memEqOutside_readU8 (by decide) hM4 (fun hr => by
            rcases hr with h | h | h | h | h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInM h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInM h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInM h
            · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInM h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hInM))]
      unfold SvmState.readU8
      exact mem_writeU64_outside_span s2 _ _ _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
        not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hxL)) (hm.inSpan_sub (by decide) hInM)
    have hLock21 : s2.readU64 (fData + PflOff.totalLockedMm) = s1.readU64 (fData + PflOff.totalLockedMm) :=
      hf.memEqOutside_readU64 (by decide) hM2 fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
        · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
    have hCap3 : (s2.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
    have hLock3 : (s2.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.totalLockedMm) = s2.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxL =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxL) (hHdrV.inSpan_sub (by decide) hx)
    rw [hCap3, hLock3, hLock21] at hCapSync
    have hMOut4 : memEqOutside s4.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) := fun x hx => by
      have hNotSync : ¬ SyncLegFootprint fData slotIdx x :=
        fun hr => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr))))))))))
      have hNotPosPnl : ¬ inSpan (lp + LegOff.posPnl) 8 x :=
        fun hin => hNotSync (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hin)))))
      have hNotReal : ¬ MemStackOr (RealizeWinnerFootprint dData mData fData) x := by
        intro h
        rcases h with h | hr
        · exact hx (Or.inl h)
        · rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr
          · exact hx (Or.inr (Or.inl hr))
          · exact hx (Or.inr (Or.inr (Or.inl hr)))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl hr))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))))))
          · exact hNotSync (Or.inl hr)
      rw [hM4 x (fun h => h.elim (fun hs => hx (Or.inl hs)) hNotSync),
          mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide)) hNotPosPnl,
          hM2 x hNotReal, hM1 x hx]
    have hMax40 : s4.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
      hm.memEqOutside_readU16 (by decide) hMOut4 fun x hx hr => by
        rcases hr with h | h | h | h | h | h | h | h | h | h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        · rcases h with h | h | h | h | h
          · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
          · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
          · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub (by decide) hx)
    have hNav4 : (s4.readU64 (mData + MktOff.insurance)).toNat + (s4.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := by
      rw [hEqM4 MktOff.insurance (by decide), hEqM4 MktOff.insFronted (by decide)]; omega
    have hDNav4 : (s4.readU64 (dData + DexOff.totalInsurance)).toNat + (s4.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := by
      rw [hEqD4 DexOff.totalInsurance (by decide), hEqM4 MktOff.insFronted (by decide)]; omega
    have hFr4 : SvmMktFrontingInv mData s → SvmMktFrontingInv mData s4 := fun hFr =>
      svmMktFrontingInv_of_fields_eq hEqMax4 (hEqM4 MktOff.insurance (by decide)) (hEqM4 MktOff.insFronted (by decide)) (hFr2 (hFr1 hFr))
    refine ⟨hMOut4, (hSt1.trans hSt2).trans hSt4,
      by rw [hEqD4 DexOff.totalCapital (by decide), hEqD4 DexOff.totalInsurance (by decide), hEqD4 DexOff.totalResidual (by decide)]; omega,
      ⟨hNav4, hDNav4, hFr4, fronting_zero_preserves_ins hNav4 hDNav4 hMax40 hFr4⟩,
      hSf1, by omega, fun hne => ?_, hAb1,
      fun h0 hD0 => by rw [hEqDef4]; exact hDef2 (hDef1 h0 hD0),
      fun hOpenRaw hDefNe => ?_,
      ⟨(posPnl1'.toNat - pp2.toNat) - ((s2.readU64 (fData + PflOff.capital)).toNat - (s1.readU64 (fData + PflOff.capital)).toNat), ?_⟩⟩
    · have ⟨hAb, hDef1', hPp0⟩ := hLat1 hne
      rw [hPp0] at hReal
      unfold Program.realizeWinnerPnl at hReal
      simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hReal
      rcases hReal with ⟨_, hs2⟩; subst s2
      exact ⟨hAb, by rw [hEqDef4, hDef1']⟩
    · have hEqRaw : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.deficitMode, size := 1 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.lastRampSlot, size := 8 } = true →
          s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' di df d1 d2 d3 d4 =>
        hm.memEqOutside_readU64 hf' hM1 fun x hx hr => by
          rcases hr with h | h | h | h | h | h | h | h | h | h
          · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm hf' (by decide) di hx h
          · exact spanValid_field_disj hm hf' (by decide) df hx h
          · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm hf' (by decide) d1 hx h
          · exact spanValid_field_disj hm hf' (by decide) d2 hx h
          · exact spanValid_field_disj hm hf' (by decide) d3 hx h
          · exact spanValid_field_disj hm hf' (by decide) d4 hx h
          · rcases h with h | h | h | h | h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact spanValid_disj_other_acct hm hf hf' (by decide) hMF hx h
            · exact not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx h) (hm.inSpan_sub hf' hx)
      have hOpen1 : 0 < (s1.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s1.readU64 (mData + MktOff.rawBasisShort)).toNat := by
        rw [hEqRaw MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hEqRaw MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hOpenRaw
      have ⟨_, _, hAcc12⟩ := hU7_2 (Or.inl (hDefNe1 hDefNe)) hOpen1
      have hDef21 : s2.readU8 (mData + MktOff.deficitMode) = s1.readU8 (mData + MktOff.deficitMode) :=
        hm.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc12 (fun _ h => Or.inl h)) (fun h => h)
      rw [hEqDef4, hDef21]; exact hDefNe1 hDefNe
    · rw [hEqM4 MktOff.totalPosPnl (by decide), hEqM4 MktOff.realizedPool (by decide), hEqM4 MktOff.insFronted (by decide)]; omega
  -- Main dispatch on `side != SIDE_FLAT && rawB > 0`
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  -- Abstract the `storeU64 lp entryK kSide >> phase2` continuation
  have hAfterEK : ∀ (kSide : UInt64) (sMid : SvmState) (posPnl1' sf1 : UInt64) (gain loss1 : Nat),
      StackRoom sMid 48 →
      memEqOutside sMid.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) →
      StackStep s sMid 8 →
      (sMid.readU64 (dData + DexOff.totalCapital)).toNat + (sMid.readU64 (dData + DexOff.totalInsurance)).toNat +
        (sMid.readU64 (dData + DexOff.totalResidual)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat →
      (sMid.readU64 (mData + MktOff.insurance)).toNat + (sMid.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat →
      (sMid.readU64 (dData + DexOff.totalInsurance)).toNat + (sMid.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat →
      (SvmMktFrontingInv mData s → SvmMktFrontingInv mData sMid) →
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat -
          ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat) ≤
        (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat →
      (sMid.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
        (sMid.readU64 (mData + MktOff.insFronted)).toNat + loss1 =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (sMid.readU64 (mData + MktOff.realizedPool)).toNat +
        (s.readU64 (mData + MktOff.insFronted)).toNat + gain + sf1.toNat →
      sf1.toNat ≤ loss1 - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat →
      (sf1 ≠ 0 → allowBankrupt = true ∧ sMid.readU8 (mData + MktOff.deficitMode) = 1 ∧ posPnl1' = 0) →
      (allowBankrupt = false → sf1 = 0) →
      (sf1 = 0 → s.readU8 (mData + MktOff.deficitMode) = 0 → sMid.readU8 (mData + MktOff.deficitMode) = 0) →
      (s.readU8 (mData + MktOff.deficitMode) ≠ 0 → sMid.readU8 (mData + MktOff.deficitMode) ≠ 0) →
      (do
        storeU64 lp LegOff.entryK kSide
        let posPnl2 ← Program.realizeWinnerPnl dData mData fData posPnl1' curSlot forceHaircut
        storeU64 lp LegOff.posPnl posPnl2
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) sMid = .ok sf s' →
      memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) ∧
      StackStep s s' 56 ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat ∧
      ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
         (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
       (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
         (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
       (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s') ∧
       (s.readU16 (mData + MktOff.maxFrontBps) = 0 → SvmMktFrontingInv mData s →
         s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
         s'.readU64 (mData + MktOff.insFronted) = 0 ∧
         s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance))) ∧
      sf.toNat ≤ loss1 - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat ∧
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat -
          ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat) ≤
        (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (sf ≠ 0 → allowBankrupt = true ∧ s'.readU8 (mData + MktOff.deficitMode) = 1) ∧
      (allowBankrupt = false → sf = 0) ∧
      (sf = 0 → s.readU8 (mData + MktOff.deficitMode) = 0 → s'.readU8 (mData + MktOff.deficitMode) = 0) ∧
      ((0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
        s.readU8 (mData + MktOff.deficitMode) ≠ 0 → s'.readU8 (mData + MktOff.deficitMode) ≠ 0) ∧
      (∃ haircut : Nat,
        haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
          (s'.readU64 (mData + MktOff.insFronted)).toNat + loss1 =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat +
          (s.readU64 (mData + MktOff.insFronted)).toNat + gain + sf.toNat) := by
    intro kSide sMid posPnl1' sf1 gain loss1 hSpM hMM hStM h4bM hNavM hDNavM hFrM hFwM hP4M hSfM hLatM hAbM hDefM hDefNeM hTail
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sEK, hWek, hTail⟩
    rw [storeU64_ok_iff] at hWek; subst sEK
    have hOutEK : memEqOutside (sMid.writeU64 (lp + LegOff.entryK) kSide).mem sMid.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) :=
      fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hin)))))))))))))))
    have hEqEK_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (dData + o) = sMid.readU64 (dData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hd.inSpan_sub hf' hx)
    have hEqEK_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + o) = sMid.readU64 (mData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub hf' hx)
    have hEqEK_Max : (sMid.writeU64 (lp + LegOff.entryK) kSide).readU16 (mData + MktOff.maxFrontBps) = sMid.readU16 (mData + MktOff.maxFrontBps) :=
      DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1
        (fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) hx)
        (fun x hx hin => not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub (by decide) hx))
    have hEqEK_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.headerSize.toNat → (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (fData + o) = sMid.readU64 (fData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_F o (by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)) fun x hx =>
        mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hin) (hHdrV.inSpan_sub hf' hx)
    have hEqEK_Def : (sMid.writeU64 (lp + LegOff.entryK) kSide).readU8 (mData + MktOff.deficitMode) = sMid.readU8 (mData + MktOff.deficitMode) := by
      have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
        ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      unfold SvmState.readU8
      exact mem_writeU64_outside_span sMid _ _ _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub (by decide) hInM)
    exact hPhase2 (sMid.writeU64 (lp + LegOff.entryK) kSide) posPnl1' sf1 gain loss1
      hSpM (fun x hx => by rw [hOutEK x hx, hMM x hx]) hStM
      (by rw [hEqEK_D DexOff.totalCapital (by decide), hEqEK_D DexOff.totalInsurance (by decide), hEqEK_D DexOff.totalResidual (by decide)]; exact h4bM)
      (by rw [hEqEK_M MktOff.insurance (by decide), hEqEK_M MktOff.insFronted (by decide)]; exact hNavM)
      (by rw [hEqEK_D DexOff.totalInsurance (by decide), hEqEK_M MktOff.insFronted (by decide)]; exact hDNavM)
      (fun hFr => svmMktFrontingInv_of_fields_eq hEqEK_Max (hEqEK_M MktOff.insurance (by decide)) (hEqEK_M MktOff.insFronted (by decide)) (hFrM hFr))
      (by rw [hEqEK_F PflOff.capital (by decide), hEqEK_F PflOff.totalLockedMm (by decide)]; exact hFwM)
      (by rw [hEqEK_M MktOff.totalPosPnl (by decide), hEqEK_M MktOff.realizedPool (by decide), hEqEK_M MktOff.insFronted (by decide)]; exact hP4M)
      hSfM (fun h => by rw [hEqEK_Def]; exact hLatM h) hAbM
      (fun h0 hD0 => by rw [hEqEK_Def]; exact hDefM h0 hD0)
      (fun hNe => by rw [hEqEK_Def]; exact hDefNeM hNe) hTail
  by_cases hOpen : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
      decide (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0)) = true
  · have hOpenP : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hOpen
      exact ⟨hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2⟩
    simp only [hOpen, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    let kSide := s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))
    let entryK := s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
    by_cases hGt : s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)) > s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
    · have hGtN : entryK.toNat < kSide.toNat := UInt64.lt_iff_toNat_lt.mp hGt
      simp only [hGt, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok
      rcases hok with ⟨rawGain, sA, hMul, hCred⟩
      rw [bind_ok_iff] at hCred; rcases hCred with ⟨ppA, sB, hCG, hTail⟩
      have ⟨hGainNat, hAccA, hStA⟩ := mulDiv64Sat_spec (s.readU64 (lp + LegOff.rawBasis)) (kSide - entryK) POS_SCALE rawGain s sA (hSp.mono (by omega)) (by decide) hMul
      have ⟨hGainLe, _, hMPB, hSpB, hMB⟩ := creditSatGain_spec mData (s.readU64 (lp + LegOff.posPnl)) rawGain ppA sA sB hm hCG
      have hDiffNat : (kSide - entryK).toNat = kSide.toNat - entryK.toNat := u64_sub_toNat_noWrap (by omega)
      rw [hDiffNat] at hGainNat
      have hAcc0B : memEqOutside sB.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) := fun x hx => by
        rw [hMB x (fun hin => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hin))))))))), hAccA x (fun hin => hx (Or.inl hin))]
      have hEqD_B : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sB.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' => by
        rw [readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMB x (spanValid_disj_other_acct hd hm hf' (by decide) hDM hx),
            hd.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
      have hEqF_B : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sB.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' => by
        rw [readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hMB x (spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx),
            hf.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
      have hEqM_B : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
          sB.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' hdj => by
        rw [readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMB x (spanValid_field_disj hm hf' (by decide) hdj hx),
            hm.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
      have hEqMax_B : sB.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) := by
        rw [DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMB
              (fun x hx => spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
            hm.memEqOutside_readU16 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
      have hEqMP_A : sA.readU64 (mData + MktOff.totalPosPnl) = s.readU64 (mData + MktOff.totalPosPnl) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
      have hEqDef_B : sB.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
        have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
          ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
        rw [show sB.readU8 (mData + MktOff.deficitMode) = sA.readU8 (mData + MktOff.deficitMode) from
              hMB _ (spanValid_field_disj hm (by decide) (by decide) (by decide) hInM),
            hm.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun h => h)]
      let gainReal := (Program.satAddGain rawGain (s.readU64 (lp + LegOff.posPnl)) (sA.readU64 (mData + MktOff.totalPosPnl))).toNat
      have hSt0B : StackStep s sB 8 := by
        unfold StackStep at hStA ⊢; rw [hSpB]; exact hStA
      have hRes := hAfterEK kSide sB ppA 0 gainReal 0
        (hSt0B.room_after (need := 48) hSp) hAcc0B hSt0B
        (by rw [hEqD_B DexOff.totalCapital (by decide), hEqD_B DexOff.totalInsurance (by decide), hEqD_B DexOff.totalResidual (by decide)])
        (by rw [hEqM_B MktOff.insurance (by decide) (by decide), hEqM_B MktOff.insFronted (by decide) (by decide)])
        (by rw [hEqD_B DexOff.totalInsurance (by decide), hEqM_B MktOff.insFronted (by decide) (by decide)])
        (svmMktFrontingInv_of_fields_eq hEqMax_B (hEqM_B MktOff.insurance (by decide) (by decide)) (hEqM_B MktOff.insFronted (by decide) (by decide)))
        (by rw [hEqF_B PflOff.capital (by decide), hEqF_B PflOff.totalLockedMm (by decide)]; omega)
        (by dsimp only [gainReal]; rw [hEqM_B MktOff.realizedPool (by decide) (by decide), hEqM_B MktOff.insFronted (by decide) (by decide), hMPB, hEqMP_A]; have : (0 : UInt64).toNat = 0 := rfl; omega)
        (by have : (0 : UInt64).toNat = 0 := rfl; omega)
        (fun h => absurd rfl h) (fun _ => rfl)
        (fun _ h0 => by rw [hEqDef_B]; exact h0)
        (fun hNe => by rw [hEqDef_B]; exact hNe) hTail
      rcases hRes with ⟨r1, r2, r3, rFr, r4, r5, r6, r7, r8, r9, hc, hP4⟩
      have hLossZero : ¬ (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
          kSide.toNat < entryK.toNat) := by omega
      have hGainCond : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
          entryK.toNat < kSide.toNat := ⟨hOpenP.1, hOpenP.2, hGtN⟩
      have hGainLe' : gainReal ≤ mulDivSatNat (s.readU64 (lp + LegOff.rawBasis)).toNat (kSide.toNat - entryK.toNat) POS_SCALE.toNat := by
        rw [← hGainNat]; exact hGainLe
      have hEqLoss0 : (if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
          (s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat <
            (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat
          then mulDivCeilSatNat (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat
            ((s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat -
              (s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat)
            POS_SCALE.toNat else 0) = 0 := by
        change (if s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧ kSide.toNat < entryK.toNat then _ else 0) = 0
        simp only [hLossZero, ↓reduceIte]
      have hEqGain : (if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
          (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat <
            (s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat
          then mulDivSatNat (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat
            ((s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat -
              (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat)
            POS_SCALE.toNat else 0) =
          mulDivSatNat (s.readU64 (lp + LegOff.rawBasis)).toNat (kSide.toNat - entryK.toNat) POS_SCALE.toNat := by
        change (if s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧ entryK.toNat < kSide.toNat then _ else 0) = _
        split
        · rfl
        · rename_i hnc; exact absurd hGainCond hnc
      dsimp only
      rw [hEqLoss0, hEqGain]
      exact ⟨r1, r2, r3, rFr, r4, r5, r6, r7, r8, r9, ⟨gainReal, hc, hGainLe', hP4⟩⟩
    · simp only [hGt, ↓reduceIte] at hok
      by_cases hLt : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) > s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))
      · have hLtN : kSide.toNat < entryK.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        simp only [hLt, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok
        rcases hok with ⟨lossU, sA, hMul, hok2⟩
        rw [bind_ok_iff] at hok2; rcases hok2 with ⟨⟨ppA, sfA⟩, sB, hFire, hAfterFire⟩
        have ⟨hLossNat, hAccA, hStA⟩ := mulDiv64CeilSat_spec (s.readU64 (lp + LegOff.rawBasis)) (entryK - kSide) POS_SCALE lossU s sA (hSp.mono (by omega)) (by decide) hMul
        have hDiffNat : (entryK - kSide).toNat = entryK.toNat - kSide.toNat := u64_sub_toNat_noWrap (by omega)
        rw [hDiffNat] at hLossNat
        have hFireSpec := kernel_settleFirewallLoss_spec dData mData fData lp (s.readU64 (lp + LegOff.posPnl)) lossU ppA sfA allowBankrupt sA sB hd hm hf slotIdx hIdx rfl hDM hDF hMF hFire
        rcases hFireSpec with ⟨hMB, hSpB, _, _, h4bB, hNavB, hDNavB, hSfB, _, _, _, hFwB, hP4B, hPpB, hDefB, hLatB, hFrB, _⟩
        have hAbB : allowBankrupt = false → sfA = 0 := fun hF =>
          Classical.byContradiction fun hne => by have := (hLatB hne).1; rw [hF] at this; exact Bool.noConfusion this
        have hEqA_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sA.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
          hd.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sA.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
          hm.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_Max : sA.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
          hm.memEqOutside_readU16 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sA.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' =>
          hf.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_L : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → sA.readU64 (lp + o) = s.readU64 (lp + o) := fun o hf' =>
          hLpV.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_Def : sA.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) :=
          hm.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun h => h)
        rw [hEqA_D DexOff.totalCapital (by decide), hEqA_D DexOff.totalInsurance (by decide), hEqA_D DexOff.totalResidual (by decide)] at h4bB
        rw [hEqA_M MktOff.insurance (by decide), hEqA_M MktOff.insFronted (by decide)] at hNavB
        rw [hEqA_D DexOff.totalInsurance (by decide), hEqA_M MktOff.insFronted (by decide)] at hDNavB
        rw [hEqA_F PflOff.capital (by decide), hEqA_F PflOff.totalLockedMm (by decide), hEqA_L LegOff.lockedMm (by decide)] at hFwB
        rw [hEqA_L LegOff.lockedMm (by decide)] at hSfB
        rw [hEqA_M MktOff.totalPosPnl (by decide), hEqA_M MktOff.realizedPool (by decide), hEqA_M MktOff.insFronted (by decide)] at hP4B
        rw [hEqA_Def] at hDefB
        dsimp only at hAfterFire
        have hRampAndTail : ∃ sC,
            memEqOutside sC.mem sB.mem (inSpan (mData + MktOff.lastRampSlot) 8) ∧ sC.stackSp = sB.stackSp ∧
            (do
              storeU64 lp LegOff.entryK kSide
              let posPnl2 ← Program.realizeWinnerPnl dData mData fData ppA curSlot forceHaircut
              storeU64 lp LegOff.posPnl posPnl2
              Program.syncLegMargins mData fData slotIdx curSlot
              return sfA) sC = .ok sf s' := by
          by_cases hsfp : sfA > 0
          · simp only [hsfp, ↓reduceIte] at hAfterFire
            rw [bind_ok_iff] at hAfterFire
            rcases hAfterFire with ⟨_, sC, hStR, hTail⟩
            rw [storeU64_ok_iff] at hStR; subst sC
            exact ⟨_, fun x hx => mem_writeU64_outside_span sB _ x _ (hNW_M MktOff.lastRampSlot (by decide)) hx, rfl, hTail⟩
          · simp only [hsfp, ↓reduceIte] at hAfterFire
            exact ⟨sB, memEqOutside_refl _ _, rfl, hAfterFire⟩
        rcases hRampAndTail with ⟨sC, hRampM, hRampSp, hTail⟩
        have hEqC_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sC.readU64 (dData + o) = sB.readU64 (dData + o) := fun o hf' =>
          readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hRampM x (spanValid_disj_other_acct hd hm hf' (by decide) hDM hx)
        have hEqC_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sC.readU64 (fData + o) = sB.readU64 (fData + o) := fun o hf' =>
          readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hRampM x (spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx)
        have hEqC_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.lastRampSlot, size := 8 } = true → sC.readU64 (mData + o) = sB.readU64 (mData + o) := fun o hf' hdj =>
          readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hRampM x (spanValid_field_disj hm hf' (by decide) hdj hx)
        have hEqC_Max : sC.readU16 (mData + MktOff.maxFrontBps) = sB.readU16 (mData + MktOff.maxFrontBps) :=
          DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hRampM
            (fun x hx => spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
        have hEqC_Def : sC.readU8 (mData + MktOff.deficitMode) = sB.readU8 (mData + MktOff.deficitMode) := by
          have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
            ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
          exact hRampM _ (spanValid_field_disj hm (by decide) (by decide) (by decide) hInM)
        have hSt0C : StackStep s sC 8 := by
          unfold StackStep at hStA ⊢; rw [hRampSp, hSpB]; exact hStA
        have hM0C : memEqOutside sC.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) := fun x hx => by
          rw [hRampM x (fun hin => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hin))))))))))),
              hMB x (fun hin => hx (Or.inr (by
                rcases hin with h | h | h | h | h | h | h | h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h)))))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
              hAccA x (fun hin => hx (Or.inl hin))]
        have hPosZero : sfA ≠ 0 → ppA = 0 := fun hne => by
          have hSfPos : 0 < sfA.toNat := Nat.pos_of_ne_zero (fun h0 => hne (UInt64.toNat_inj.mp h0))
          exact UInt64.toNat_inj.mp (by have : (0 : UInt64).toNat = 0 := rfl; omega)
        have hRes := hAfterEK kSide sC ppA sfA 0 lossU.toNat
          (hSt0C.room_after (need := 48) hSp) hM0C hSt0C
          (by rw [hEqC_D DexOff.totalCapital (by decide), hEqC_D DexOff.totalInsurance (by decide), hEqC_D DexOff.totalResidual (by decide)]; exact h4bB)
          (by rw [hEqC_M MktOff.insurance (by decide) (by decide), hEqC_M MktOff.insFronted (by decide) (by decide)]; exact hNavB)
          (by rw [hEqC_D DexOff.totalInsurance (by decide), hEqC_M MktOff.insFronted (by decide) (by decide)]; exact hDNavB)
          (fun hFr => svmMktFrontingInv_of_fields_eq hEqC_Max (hEqC_M MktOff.insurance (by decide) (by decide)) (hEqC_M MktOff.insFronted (by decide) (by decide))
            (hFrB (svmMktFrontingInv_of_fields_eq hEqA_Max (hEqA_M MktOff.insurance (by decide)) (hEqA_M MktOff.insFronted (by decide)) hFr)))
          (by rw [hEqC_F PflOff.capital (by decide), hEqC_F PflOff.totalLockedMm (by decide)]; exact hFwB)
          (by rw [hEqC_M MktOff.totalPosPnl (by decide) (by decide), hEqC_M MktOff.realizedPool (by decide) (by decide), hEqC_M MktOff.insFronted (by decide) (by decide)]; omega)
          hSfB
          (fun hne => ⟨(hLatB hne).1, by rw [hEqC_Def]; exact (hLatB hne).2, hPosZero hne⟩)
          hAbB
          (fun h0 hD0 => by rw [hEqC_Def, hDefB h0]; exact hD0)
          (fun hNe => by
            rw [hEqC_Def]
            by_cases hsf0 : sfA = 0
            · rw [hDefB hsf0]; exact hNe
            · rw [(hLatB hsf0).2]; decide) hTail
        rcases hRes with ⟨r1, r2, r3, rFr, r4, r5, r6, r7, r8, r9, hc, hP4⟩
        have hLossCond : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧
            0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧
            kSide.toNat < entryK.toNat := ⟨hOpenP.1, hOpenP.2, hLtN⟩
        have hEqLoss : (if s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT ∧ 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat ∧ kSide.toNat < entryK.toNat
            then mulDivCeilSatNat (s.readU64 (lp + LegOff.rawBasis)).toNat (entryK.toNat - kSide.toNat) POS_SCALE.toNat else 0) = lossU.toNat := by
          split
          · exact hLossNat.symm
          · rename_i hnc; exact absurd hLossCond hnc
        dsimp only
        have hEqLoss' : (if s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
            0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
            (s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat <
              (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat
            then mulDivCeilSatNat (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat
              ((s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat -
                (s.readU64 (mData + if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)).toNat)
              POS_SCALE.toNat else 0) = lossU.toNat := hEqLoss
        rw [hEqLoss']
        exact ⟨r1, r2, r3, rFr, r4, r5, r6, r7, r8, r9, ⟨0, hc, Nat.zero_le _, hP4⟩⟩
      · simp only [hLt, ↓reduceIte] at hok
        have hNotLt : ¬ (kSide.toNat < entryK.toNat) := fun h => hLt (UInt64.lt_iff_toNat_lt.mpr h)
        have hLossZero : ¬ (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
            0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
            (s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))).toNat <
              (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat) := by
          dsimp only [kSide, entryK] at hNotLt; omega
        have hRes := hAfterEK kSide s (s.readU64 (lp + LegOff.posPnl)) 0 0 0
          (hSp.mono (by omega)) (memEqOutside_refl _ _) (StackStep.refl s 8)
          rfl rfl rfl id (by omega) (by have : (0 : UInt64).toNat = 0 := rfl; omega)
          (by have : (0 : UInt64).toNat = 0 := rfl; omega)
          (fun h => absurd rfl h) (fun _ => rfl) (fun _ h0 => h0) (fun h => h) hok
        rcases hRes with ⟨r1, r2, r3, rFr, r4, r5, r6, r7, r8, r9, hc, hP4⟩
        dsimp only; simp only [hLossZero, ↓reduceIte]
        exact ⟨r1, r2, r3, rFr, r4, r5, r6, r7, r8, r9, ⟨0, hc, Nat.zero_le _, hP4⟩⟩
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at hok
    have hNotOpen : ¬ (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
        0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat) := fun ⟨h1, h2⟩ =>
      hOpen (by
        have h2u : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0 :=
          UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < _ from h2)
        simp [h1, h2u])
    have hLossZero : ¬ (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
        0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
        (s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))).toNat <
          (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat) :=
      fun ⟨h1, h2, _⟩ => hNotOpen ⟨h1, h2⟩
    have hRes := hPhase2 s (s.readU64 (lp + LegOff.posPnl)) 0 0 0
      (hSp.mono (by omega)) (memEqOutside_refl _ _) (StackStep.refl s 8)
      rfl rfl rfl id (by omega) (by have : (0 : UInt64).toNat = 0 := rfl; omega)
      (by have : (0 : UInt64).toNat = 0 := rfl; omega)
      (fun h => absurd rfl h) (fun _ => rfl) (fun _ h0 => h0) (fun h => h) hok
    rcases hRes with ⟨r1, r2, r3, rFr, r4, r5, r6, r7, r8, r9, hc, hP4⟩
    dsimp only; simp only [hLossZero, ↓reduceIte]
    exact ⟨r1, r2, r3, rFr, r4, r5, r6, r7, r8, r9, ⟨0, hc, Nat.zero_le _, hP4⟩⟩

/-- **Item 1 & Item 2 Companion for `settleAndRefreshLeg`**:
    Proves:
    1. Exact capital lower bound `freeCap1 + totLock1 ≤ freeCap2 + totLock2 + loss` (zero-sum
       `syncLegMargins`, monotone `realizeWinnerPnl`, and `capDeb ≤ loss` in `settleFirewallLoss`),
    2. Exact post-settlement `entryK` update: whenever `side ≠ SIDE_FLAT ∧ 0 < rawB`,
       `s'.readU64 (lp + LegOff.entryK) = kSide`,
    3. Exact preservation of `lp.{active, side, marketId, rawBasis}`. -/
theorem kernel_settleAndRefreshLeg_cap_and_entryK (dData mData fData slotIdx curSlot sf : UInt64)
    (forceHaircut allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
      then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) POS_SCALE.toNat else 0
    (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat + loss ∧
    (side ≠ SIDE_FLAT → 0 < rawB.toNat → s'.readU64 (lp + LegOff.entryK) = kSide) ∧
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU8 (lp + LegOff.side) = side ∧
    s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
    s'.readU64 (lp + LegOff.rawBasis) = rawB := by
  let lp := Program.legPtrAt fData slotIdx
  have hLpV := legPtrAt_spanValid hf hIdx
  have hHdrV : SpanValid fData PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdrLp := legPtrAt_disj_hdr hf hIdx
  have hDisjDLp : spansDisjoint dData DexOff.size lp PflOff.legStride := by
    have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have hStr : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl
    unfold spansDisjoint at hDF ⊢; rcases hDF with h | h
    · left; omega
    · right; omega
  have hDisjMLp : spansDisjoint mData MktOff.size lp PflOff.legStride := by
    have hLpN : lp.toNat = fData.toNat + 144 + slotIdx.toNat * 104 := legPtrAt_toNat hf hIdx
    have hStr : PflOff.legStride.toNat = 104 := rfl
    have hSz : PflOff.size.toNat = 976 := rfl
    unfold spansDisjoint at hMF ⊢; rcases hMF with h | h
    · left; omega
    · right; omega
  have hNW_F := fun o hf' => (hf.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hLpV.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hIn1 : ∀ o : UInt64, inSpan (lp + o) 1 (lp + o) := fun o =>
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  -- Phase 2 helper: `realizeWinnerPnl` + `storeU64 posPnl` + `syncLegMargins` + `return sf`
  have hP2 : ∀ (st : SvmState) (pp1 sf1 : UInt64), StackRoom st 48 →
      (do
        let posPnl ← Program.realizeWinnerPnl dData mData fData pp1 curSlot forceHaircut
        storeU64 lp LegOff.posPnl posPnl
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) st = .ok sf s' →
      (st.readU64 (fData + PflOff.capital)).toNat + (st.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      s'.readU64 (lp + LegOff.entryK) = st.readU64 (lp + LegOff.entryK) ∧
      s'.readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = st.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = st.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = st.readU64 (lp + LegOff.rawBasis) := fun st pp1 sf1 hSpSt hTail => by
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨pp2, s1, hReal, hTail⟩
    have hR := kernel_realizeWinnerPnl_spec dData mData fData pp1 curSlot pp2 forceHaircut st s1
      hd hm hf hDM hDF hMF (hSpSt.mono (by omega)) hReal
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s2, hStP, hTail⟩; rw [storeU64_ok_iff] at hStP; subst s2
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
    have hSp2 : StackRoom (s1.writeU64 (lp + LegOff.posPnl) pp2) 40 := by
      have h1 := hR.2.1.room_after (need := 40) hSpSt
      unfold StackRoom at h1 ⊢; exact h1
    have hSy := kernel_syncLegMargins_spec mData fData slotIdx curSlot _ s3 hf hIdx hSp2 hSync
    have hSyId := kernel_syncLegMargins_preserves_leg_id mData fData slotIdx curSlot _ s3 hf hIdx hSp2 hSync
    have hRDisjLp : ∀ x, inSpan lp PflOff.legStride x → ¬ RealizeWinnerFootprint dData mData fData x := fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDisjDLp hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDLp hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjDLp hx (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjMLp hx (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDisjHdrLp hx (hHdrV.inSpan_sub (by decide) h)
    have hRDisjLock : ∀ x, inSpan (fData + PflOff.totalLockedMm) 8 x → ¬ RealizeWinnerFootprint dData mData fData x := fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h
      · exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h
    have hLock1 : s1.readU64 (fData + PflOff.totalLockedMm) = st.readU64 (fData + PflOff.totalLockedMm) :=
      hf.memEqOutside_readU64 (by decide) hR.1 hRDisjLock
    have hCap2 : (s1.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.capital) = s1.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span s1 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxP =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxP) (hHdrV.inSpan_sub (by decide) hx)
    have hLock2 : (s1.writeU64 (lp + LegOff.posPnl) pp2).readU64 (fData + PflOff.totalLockedMm) = s1.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span s1 _ x _ (hNW_L LegOff.posPnl (by decide)) fun hxP =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxP) (hHdrV.inSpan_sub (by decide) hx)
    have hLpU64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.posPnl, size := 8 } = true →
        (s1.writeU64 (lp + LegOff.posPnl) pp2).readU64 (lp + o) = st.readU64 (lp + o) := fun o hf' hd' => by
      rw [readU64_eq_of_memEqRange (hNW_L o hf') fun x hx =>
            mem_writeU64_outside_span s1 _ x _ (hNW_L LegOff.posPnl (by decide))
              (spanValid_field_disj hLpV hf' (by decide) hd' hx),
          hLpV.memEqOutside_readU64 hf' hR.1 fun x hx => hRDisjLp x (hLpV.inSpan_sub hf' hx)]
    have hLpU8 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat →
        ({ off := o, size := 1 } : FieldSpan).disjoint { off := LegOff.posPnl, size := 8 } = true →
        (s1.writeU64 (lp + LegOff.posPnl) pp2).readU8 (lp + o) = st.readU8 (lp + o) := fun o hf' hd' => by
      have h1 : (s1.writeU64 (lp + LegOff.posPnl) pp2).readU8 (lp + o) = s1.readU8 (lp + o) :=
        mem_writeU64_outside_span s1 _ _ _ (hNW_L LegOff.posPnl (by decide))
          (spanValid_field_disj hLpV hf' (by decide) hd' (hIn1 o))
      rw [h1, hLpV.memEqOutside_readU8 hf' hR.1 (hRDisjLp _ (hLpV.inSpan_sub (w := 1) hf' (hIn1 o)))]
    exact ⟨by have hF := hR.2.2.2.1; rw [hSy.2.2, hCap2, hLock2, hLock1]; omega,
      hSyId.2.2.2.2.trans (hLpU64 LegOff.entryK (by decide) (by decide)),
      hSyId.1.trans (hLpU8 LegOff.active (by decide) (by decide)),
      hSyId.2.1.trans (hLpU8 LegOff.side (by decide) (by decide)),
      hSyId.2.2.1.trans (hLpU64 LegOff.marketId (by decide) (by decide)),
      hSyId.2.2.2.1.trans (hLpU64 LegOff.rawBasis (by decide) (by decide))⟩
  -- After writing `entryK := kSide`: preserves `capital`, `totalLockedMm`, `active`, `side`, `marketId`, `rawBasis`
  have hAfterEK : ∀ (kVal : UInt64) (st : SvmState) (pp1 sf1 : UInt64), StackRoom st 48 →
      (do
        storeU64 lp LegOff.entryK kVal
        let posPnl ← Program.realizeWinnerPnl dData mData fData pp1 curSlot forceHaircut
        storeU64 lp LegOff.posPnl posPnl
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) st = .ok sf s' →
      (st.readU64 (fData + PflOff.capital)).toNat + (st.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
        (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      s'.readU64 (lp + LegOff.entryK) = kVal ∧
      s'.readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = st.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = st.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = st.readU64 (lp + LegOff.rawBasis) := fun kVal st pp1 sf1 hSpSt hTail => by
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s1, hStE, hTail⟩; rw [storeU64_ok_iff] at hStE; subst s1
    have h2 := hP2 (st.writeU64 (lp + LegOff.entryK) kVal) pp1 sf1 hSpSt hTail
    have hCap : (st.writeU64 (lp + LegOff.entryK) kVal).readU64 (fData + PflOff.capital) = st.readU64 (fData + PflOff.capital) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx =>
        mem_writeU64_outside_span st _ x _ (hNW_L LegOff.entryK (by decide)) fun hxE =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxE) (hHdrV.inSpan_sub (by decide) hx)
    have hLock : (st.writeU64 (lp + LegOff.entryK) kVal).readU64 (fData + PflOff.totalLockedMm) = st.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx =>
        mem_writeU64_outside_span st _ x _ (hNW_L LegOff.entryK (by decide)) fun hxE =>
          not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) hxE) (hHdrV.inSpan_sub (by decide) hx)
    have hAct : (st.writeU64 (lp + LegOff.entryK) kVal).readU8 (lp + LegOff.active) = st.readU8 (lp + LegOff.active) :=
      mem_writeU64_outside_span st _ _ _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
    have hSide : (st.writeU64 (lp + LegOff.entryK) kVal).readU8 (lp + LegOff.side) = st.readU8 (lp + LegOff.side) :=
      mem_writeU64_outside_span st _ _ _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) (hIn1 _))
    have hMid : (st.writeU64 (lp + LegOff.entryK) kVal).readU64 (lp + LegOff.marketId) = st.readU64 (lp + LegOff.marketId) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.marketId (by decide)) fun x hx =>
        mem_writeU64_outside_span st _ x _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
    have hRaw : (st.writeU64 (lp + LegOff.entryK) kVal).readU64 (lp + LegOff.rawBasis) = st.readU64 (lp + LegOff.rawBasis) :=
      readU64_eq_of_memEqRange (hNW_L LegOff.rawBasis (by decide)) fun x hx =>
        mem_writeU64_outside_span st _ x _ (hNW_L LegOff.entryK (by decide)) (spanValid_field_disj hLpV (by decide) (by decide) (by decide) hx)
    rw [hCap, hLock, SvmState.readU64_writeU64_same, hAct, hSide, hMid, hRaw] at h2
    exact h2
  unfold Program.settleAndRefreshLeg at hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  let side := s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side)
  let rawB := s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)
  let entryK := s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
  let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
  by_cases hOpen : (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) != SIDE_FLAT &&
      s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis) > 0) = true
  · simp only [hOpen, ↓reduceIte] at hok
    have hOpenN : side ≠ SIDE_FLAT ∧ 0 < rawB.toNat := by
      rw [Bool.and_eq_true] at hOpen
      exact ⟨bne_iff_ne.mp hOpen.1, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hOpen.2)⟩
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    by_cases hWin : s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort)) >
        s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)
    · simp only [hWin, ↓reduceIte] at hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨rawG, s1, hMd, hok⟩
      have ⟨_, hAcc1, hSt1⟩ := mulDiv64Sat_spec _ _ POS_SCALE rawG s s1 (hSp.mono (by omega)) (by decide) hMd
      rw [bind_ok_iff] at hok; rcases hok with ⟨pp1, s2, hCred, hok⟩
      have hC := creditSatGain_spec mData _ rawG pp1 s1 s2 hm hCred
      have hSp2 : StackRoom s2 48 := by
        have h1 := hSt1.room_after (need := 48) hSp; unfold StackRoom at h1 ⊢; rw [hC.2.2.2.1]; exact h1
      have hRes := hAfterEK kSide s2 pp1 0 hSp2 hok
      have hEqF : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s2.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' =>
        (readU64_eq_of_memEqRange (hNW_F o hf') fun x hx =>
          hC.2.2.2.2 x (spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx)).trans
          (hf.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h))
      have hEqLU64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → s2.readU64 (lp + o) = s.readU64 (lp + o) := fun o hf' =>
        (readU64_eq_of_memEqRange (hNW_L o hf') fun x hx =>
          hC.2.2.2.2 x (spanValid_disj_other_acct hLpV hm hf' (by decide) (spansDisjoint_symm hDisjMLp) hx)).trans
          (hLpV.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h))
      have hEqLU8 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat → s2.readU8 (lp + o) = s.readU8 (lp + o) := fun o hf' =>
        (hC.2.2.2.2 _ (spanValid_disj_other_acct hLpV hm (w1 := 1) hf' (by decide) (spansDisjoint_symm hDisjMLp) (hIn1 o))).trans
          (hLpV.memEqOutside_readU8 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun h => h))
      rw [hEqF PflOff.capital (by decide), hEqF PflOff.totalLockedMm (by decide),
          hEqLU8 LegOff.active (by decide), hEqLU8 LegOff.side (by decide),
          hEqLU64 LegOff.marketId (by decide), hEqLU64 LegOff.rawBasis (by decide)] at hRes
      exact ⟨by omega, fun _ _ => hRes.2.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2⟩
    · simp only [hWin, ↓reduceIte] at hok
      by_cases hLoss : s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK) >
          s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))
      · simp only [hLoss, ↓reduceIte] at hok
        have hLtN : kSide.toNat < entryK.toNat := UInt64.lt_iff_toNat_lt.mp hLoss
        rw [bind_ok_iff] at hok; rcases hok with ⟨lossU, s1, hMd, hok⟩
        have ⟨hLossNat, hAcc1, hSt1⟩ := mulDiv64CeilSat_spec rawB (entryK - kSide) POS_SCALE lossU s s1 (hSp.mono (by omega)) (by decide) hMd
        rw [u64_sub_toNat_noWrap (Nat.le_of_lt hLtN)] at hLossNat
        rw [bind_ok_iff] at hok; rcases hok with ⟨⟨pp1, sf1⟩, s2, hFw, hok⟩
        have hF := kernel_settleFirewallLoss_spec dData mData fData lp _ lossU pp1 sf1 allowBankrupt s1 s2
          hd hm hf slotIdx hIdx rfl hDM hDF hMF hFw
        rcases do_if_jp_ok hok with ⟨s3, hRamp, hok⟩
        have hR3 : memEqOutside s3.mem s2.mem (inSpan (mData + MktOff.lastRampSlot) 8) ∧ s3.stackSp = s2.stackSp := by
          by_cases hSfPos : sf1 > 0
          · simp only [hSfPos, ↓reduceIte] at hRamp
            rw [storeU64_ok_iff] at hRamp; subst s3
            exact ⟨fun x hx => mem_writeU64_outside_span s2 _ x _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1 hx, rfl⟩
          · simp only [hSfPos, ↓reduceIte, pure_ok_iff] at hRamp; rcases hRamp with ⟨_, rfl⟩
            exact ⟨memEqOutside_refl _ _, rfl⟩
        have hSp3 : StackRoom s3 48 := by
          have h1 := hSt1.room_after (need := 48) hSp; unfold StackRoom at h1 ⊢; rw [hR3.2, hF.2.1]; exact h1
        have hRes := hAfterEK kSide s3 pp1 sf1 hSp3 hok
        have hEq3F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s3.readU64 (fData + o) = s2.readU64 (fData + o) := fun o hf' =>
          readU64_eq_of_memEqRange (hNW_F o hf') fun x hx =>
            hR3.1 x (spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx)
        have hEq1F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s1.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' =>
          hf.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)
        have hFwDisjLp : ∀ o w : UInt64, o.toNat + w.toNat ≤ PflOff.legStride.toNat →
            ({ off := o, size := w } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
            ∀ x, inSpan (lp + o) w x → ¬ SettleFirewallFootprint dData mData fData lp x := fun o w hf' hd' x hx hr => by
          rcases hr with h | h | h | h | h | h | h | h | h | h | h
          · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub hf' hx) (hHdrV.inSpan_sub (by decide) h)
          · exact spanValid_field_disj hLpV hf' (by decide) hd' hx h
          · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjDLp (hLpV.inSpan_sub hf' hx) (hd.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
          · exact not_inSpan_of_spansDisjoint hDisjMLp (hLpV.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) h)
        have hEq3LU64 : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
            s3.readU64 (lp + o) = s.readU64 (lp + o) := fun o hf' hd' => by
          rw [readU64_eq_of_memEqRange (hNW_L o hf') fun x hx =>
                hR3.1 x (spanValid_disj_other_acct hLpV hm hf' (by decide) (spansDisjoint_symm hDisjMLp) hx),
              readU64_eq_of_memEqRange (hNW_L o hf') fun x hx => hF.1 x (hFwDisjLp o 8 hf' hd' x hx),
              hLpV.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)]
        have hEq3LU8 : ∀ o : UInt64, o.toNat + 1 ≤ PflOff.legStride.toNat →
            ({ off := o, size := 1 } : FieldSpan).disjoint { off := LegOff.lockedMm, size := 8 } = true →
            s3.readU8 (lp + o) = s.readU8 (lp + o) := fun o hf' hd' => by
          have h1 : s3.readU8 (lp + o) = s2.readU8 (lp + o) :=
            hR3.1 _ (spanValid_disj_other_acct hLpV hm (w1 := 1) hf' (by decide) (spansDisjoint_symm hDisjMLp) (hIn1 o))
          have h2 : s2.readU8 (lp + o) = s1.readU8 (lp + o) :=
            hF.1 _ (hFwDisjLp o 1 hf' hd' _ (hIn1 o))
          rw [h1, h2, hLpV.memEqOutside_readU8 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun h => h)]
        have hCapDebLe := hF.2.2.2.2.2.2.2.2.2.1
        have hCapEq := hF.2.2.2.2.2.2.2.2.2.2.1
        rw [hEq1F PflOff.capital (by decide), hEq1F PflOff.totalLockedMm (by decide)] at hCapEq hCapDebLe
        rw [hEq3F PflOff.capital (by decide), hEq3F PflOff.totalLockedMm (by decide),
            hEq3LU8 LegOff.active (by decide) (by decide), hEq3LU8 LegOff.side (by decide) (by decide),
            hEq3LU64 LegOff.marketId (by decide) (by decide), hEq3LU64 LegOff.rawBasis (by decide) (by decide)] at hRes
        have hLossCond : side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat :=
          ⟨hOpenN.1, hOpenN.2, hLtN⟩
        dsimp only
        have hCapBound : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
            (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat +
              (if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
               then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) POS_SCALE.toNat else 0) := by
          split
          · rw [← hLossNat]; omega
          · rename_i hn; exact absurd hLossCond hn
        exact ⟨hCapBound, fun _ _ => hRes.2.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2⟩
      · simp only [hLoss, ↓reduceIte] at hok
        have hRes := hAfterEK kSide s (s.readU64 (lp + LegOff.posPnl)) 0 (hSp.mono (by omega)) hok
        exact ⟨by omega, fun _ _ => hRes.2.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2⟩
  · simp only [hOpen, Bool.false_eq_true, ↓reduceIte] at hok
    have hNotOpen : ¬ (side ≠ SIDE_FLAT ∧ 0 < rawB.toNat) := fun ⟨h1, h2⟩ =>
      hOpen (by
        have h2u : rawB > 0 := UInt64.lt_iff_toNat_lt.mpr (show (0 : UInt64).toNat < _ from h2)
        have h1b : (side != SIDE_FLAT) = true := bne_iff_ne.mpr h1
        have h2b : decide (rawB > 0) = true := decide_eq_true h2u
        exact Bool.and_eq_true _ _ |>.mpr ⟨h1b, h2b⟩)
    have hRes := hP2 s (s.readU64 (lp + LegOff.posPnl)) 0 (hSp.mono (by omega)) hok
    exact ⟨by omega, fun h1 h2 => absurd ⟨h1, h2⟩ hNotOpen, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2⟩

/-- **Item 1 Byte-Linked `SettleRecord` Constructor from `settleAndRefreshLeg`**:
    Directly packages `kernel_settleAndRefreshLeg_spec` into a `SettleRecord` with `r.valid`,
    exact `r.shortfall = sf.toNat`, exact `r.loss`, and exact pre-state SVM field equalities
    ready for `SettleRecord.linkedToChain` in `HandlerFramesB`! -/
theorem kernel_settleAndRefreshLeg_record_spec
    (pflKey mktKey : Pubkey) (dData mData fData slotIdx curSlot sf : UInt64)
    (forceHaircut allowBankrupt : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 56)
    (hok : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceHaircut allowBankrupt s = .ok sf s') :
    let lp := Program.legPtrAt fData slotIdx
    let side := s.readU8 (lp + LegOff.side)
    let rawB := s.readU64 (lp + LegOff.rawBasis)
    let entryK := s.readU64 (lp + LegOff.entryK)
    let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
    let posPnl1 := (s.readU64 (lp + LegOff.posPnl)).toNat
    let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
    ∃ r : SettleRecord,
      r.pflKey = pflKey ∧ r.mktKey = mktKey ∧ r.slotIdx = slotIdx.toNat ∧
      r.side = side ∧ r.rawB = rawB.toNat ∧ r.entryK = entryK.toNat ∧
      r.kSide = kSide.toNat ∧ r.posPnl = posPnl1 ∧ r.lockedMm = legLock1 ∧
      r.shortfall = sf.toNat ∧ r.valid ∧
      (∃ haircut : Nat,
        haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat +
          (s.readU64 (mData + MktOff.realizedPool)).toNat +
          (s'.readU64 (mData + MktOff.insFronted)).toNat + r.loss =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat +
          (s'.readU64 (mData + MktOff.realizedPool)).toNat +
          (s.readU64 (mData + MktOff.insFronted)).toNat + r.gain + r.shortfall) := by
  have hS := kernel_settleAndRefreshLeg_spec dData mData fData slotIdx curSlot sf forceHaircut allowBankrupt s s'
    hd hm hf hIdx hDM hDF hMF hSp hok
  rcases hS.2.2.2.2.2.2.2.2.2.2 with ⟨gain, haircut, hGainLe, hP4⟩
  let lp := Program.legPtrAt fData slotIdx
  let side := s.readU8 (lp + LegOff.side)
  let rawB := s.readU64 (lp + LegOff.rawBasis)
  let entryK := s.readU64 (lp + LegOff.entryK)
  let kSide := s.readU64 (mData + (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
  let posPnl1 := (s.readU64 (lp + LegOff.posPnl)).toNat
  let legLock1 := (s.readU64 (lp + LegOff.lockedMm)).toNat
  let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
    then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) POS_SCALE.toNat else 0
  refine ⟨⟨pflKey, mktKey, slotIdx.toNat, side, rawB.toNat, entryK.toNat, kSide.toNat,
      posPnl1, legLock1, loss, gain, sf.toNat⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, hGainLe, hS.2.2.2.2.1⟩, ⟨haircut, hP4⟩⟩

/-! #### Kernel 9: `applyExecSpread`, `validateMatcherHeader`, `validateMatcherLeg` (M1–M3) -/

def ApplySpreadFootprint (fLData fSData : Ptr) : UInt64 → Prop :=
  fun x => inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x

theorem kernel_applyExecSpread_spec (mData fLData fSData qty execPrice : UInt64)
    (clampSpread : Bool) (s s' : SvmState)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 16)
    (hok : Program.applyExecSpread mData fLData fSData qty execPrice clampSpread s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (ApplySpreadFootprint fLData fSData)) ∧
    StackStep s s' 16 ∧
    (s'.readU64 (fLData + PflOff.capital)).toNat + (s'.readU64 (fSData + PflOff.capital)).toNat =
      (s.readU64 (fLData + PflOff.capital)).toNat + (s.readU64 (fSData + PflOff.capital)).toNat ∧
    (clampSpread = true → execPrice ≠ 0 →
      natAbsDiff execPrice.toNat (s.readU64 (mData + MktOff.markPrice)).toNat ≤
        mulDivNat (s.readU64 (mData + MktOff.markPrice)).toNat
          (s.readU64 (mData + MktOff.maxMoveBps)).toNat BPS_DEN.toNat) ∧
    (∃ spreadLPaid spreadSPaid : Nat,
      spreadLPaid + spreadSPaid ≤
        (if execPrice.toNat = 0 ∨ execPrice.toNat = (s.readU64 (mData + MktOff.markPrice)).toNat then 0
         else mulDivCeilNat qty.toNat
           (natAbsDiff execPrice.toNat (s.readU64 (mData + MktOff.markPrice)).toNat) POS_SCALE.toNat) ∧
      (s'.readU64 (fLData + PflOff.capital)).toNat + spreadLPaid =
        (s.readU64 (fLData + PflOff.capital)).toNat + spreadSPaid ∧
      (s'.readU64 (fSData + PflOff.capital)).toNat + spreadSPaid =
        (s.readU64 (fSData + PflOff.capital)).toNat + spreadLPaid) := by
  have hNWL := (hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  have hNWS := (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  unfold Program.applyExecSpread at hok
  by_cases hE0 : execPrice = 0
  · simp only [hE0, beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, StackStep.refl s 16, rfl, fun _ hne => absurd hE0 hne,
      ⟨0, 0, Nat.zero_le _, by omega, by omega⟩⟩
  · have hE0f : (execPrice == 0) = false := beq_false_of_ne hE0
    simp only [hE0f, Bool.false_eq_true, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok
    let markP := s.readU64 (mData + MktOff.markPrice)
    by_cases hEqM : execPrice = markP
    · have hEqMt : (execPrice == s.readU64 (mData + MktOff.markPrice)) = true := beq_iff_eq.mpr hEqM
      simp only [hEqMt, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
      exact ⟨memEqOutside_refl _ _, StackStep.refl s 16, rfl, fun _ _ => by
        dsimp only [markP] at hEqM; rw [hEqM]; unfold natAbsDiff; simp,
        ⟨0, 0, Nat.zero_le _, by omega, by omega⟩⟩
    · have hEqMf : (execPrice == s.readU64 (mData + MktOff.markPrice)) = false := beq_false_of_ne hEqM
      simp only [hEqMf, Bool.false_eq_true, ↓reduceIte] at hok
      have hNotZeroOrEq : ¬ (execPrice.toNat = 0 ∨ execPrice.toNat = markP.toNat) := by
        rintro (h0 | heq)
        · exact hE0 (UInt64.toNat_inj.mp h0)
        · exact hEqM (UInt64.toNat_inj.mp heq)
      let diff := if execPrice > markP then execPrice - markP else markP - execPrice
      have hDiffNat : diff.toNat = natAbsDiff execPrice.toNat markP.toNat := by
        dsimp only [diff]; unfold natAbsDiff
        by_cases hgt : execPrice > markP
        · have hlt := UInt64.lt_iff_toNat_lt.mp hgt
          simp only [hgt, ↓reduceIte, u64_sub_toNat_noWrap (Nat.le_of_lt hlt)]
          split <;> omega
        · have hle : execPrice.toNat ≤ markP.toNat := Nat.le_of_not_lt fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
          simp only [hgt, ↓reduceIte, u64_sub_toNat_noWrap hle]
          split <;> omega
      -- Step 1: optional `if clampSpread` check
      have hStep1 : ∃ s1, AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧
          (clampSpread = true →
            natAbsDiff execPrice.toNat markP.toNat ≤
              mulDivNat markP.toNat (s.readU64 (mData + MktOff.maxMoveBps)).toNat BPS_DEN.toNat) ∧
          (do
            let spread ← Math.mulDiv64Ceil qty diff POS_SCALE
            if spread > 0 then
              if execPrice > markP then do
                let cL ← loadU64 fLData PflOff.capital
                SolanaM.require (cL ≥ spread) PErr.insufficientFunds
                storeU64 fLData PflOff.capital (cL - spread)
                Program.addU64At fSData PflOff.capital spread
              else do
                let cS ← loadU64 fSData PflOff.capital
                SolanaM.require (cS ≥ spread) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cS - spread)
                Program.addU64At fLData PflOff.capital spread
            else pure ()) s1 = .ok () s' := by
        cases clampSpread
        · simp only [Bool.false_eq_true, ↓reduceIte] at hok
          exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 8, fun h => Bool.noConfusion h, hok⟩
        · simp only [↓reduceIte] at hok
          have hok := bind_loadU64_ok hok
          rw [bind_ok_iff] at hok; rcases hok with ⟨maxSlip, s1, hMul, hok⟩
          have ⟨hReq, hTail⟩ := bind_require_ok hok
          have ⟨_, hSlipNat, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec markP _ BPS_DEN maxSlip s s1 (hSp.mono (by omega)) hMul
          have hLe : diff.toNat ≤ maxSlip.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReq)
          exact ⟨s1, hAcc1, hSt1, fun _ => by
            rw [← MathSpecs.floorMulDiv_eq_mulDivNat, ← hDiffNat, ← hSlipNat]; exact hLe, hTail⟩
      rcases hStep1 with ⟨s1, hAcc1, hSt1, hClamp, hTail⟩
      have hSp1 : StackRoom s1 8 := hSt1.room_after (need := 8) hSp
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨spread, s2, hCeil, hTail⟩
      have ⟨hPosScale, hSprEq, _, _, _, hSt2, hAcc2, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec qty diff POS_SCALE spread s1 s2 hSp1 hCeil
      have hSprNat : spread.toNat = mulDivCeilNat qty.toNat (natAbsDiff execPrice.toNat markP.toNat) POS_SCALE.toNat := by
        rw [hSprEq, MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hPosScale, hDiffNat]
      have hAcc02 : AccMemUnchanged s s2 := hAcc1.trans hAcc2
      have hSt02 : StackStep s s2 16 := hSt1.trans hSt2
      have hCL2 : s2.readU64 (fLData + PflOff.capital) = s.readU64 (fLData + PflOff.capital) :=
        hfL.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc02 (fun _ h => Or.inl h)) (fun _ _ h => h)
      have hCS2 : s2.readU64 (fSData + PflOff.capital) = s.readU64 (fSData + PflOff.capital) :=
        hfS.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc02 (fun _ h => Or.inl h)) (fun _ _ h => h)
      by_cases hPos : spread > 0
      · simp only [hPos, ↓reduceIte] at hTail
        by_cases hGt : execPrice > markP
        · simp only [hGt, ↓reduceIte] at hTail
          have hTail := bind_loadU64_ok hTail
          have ⟨hGe, hTail⟩ := bind_require_ok hTail
          have hGeN : spread.toNat ≤ (s2.readU64 (fLData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
          rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hStL, hAddS⟩
          rw [storeU64_ok_iff] at hStL; subst s3
          have ⟨hMS, hSpS, hRS⟩ := addU64At_step hfS (by decide) hAddS
          have hCS3 : (s2.writeU64 (fLData + PflOff.capital) (s2.readU64 (fLData + PflOff.capital) - spread)).readU64 (fSData + PflOff.capital) = s2.readU64 (fSData + PflOff.capital) :=
            readU64_eq_of_memEqRange hNWS fun x hx => mem_writeU64_outside_span s2 _ x _ hNWL fun hin =>
              spanValid_disj_other_acct hfL hfS (by decide) (by decide) hLS hin hx
          have hCL' : s'.readU64 (fLData + PflOff.capital) = s2.readU64 (fLData + PflOff.capital) - spread := by
            have h1 : s'.readU64 (fLData + PflOff.capital) = (s2.writeU64 (fLData + PflOff.capital) (s2.readU64 (fLData + PflOff.capital) - spread)).readU64 (fLData + PflOff.capital) :=
              readU64_eq_of_memEqRange hNWL fun x hx => hMS x (spanValid_disj_other_acct hfL hfS (by decide) (by decide) hLS hx)
            rw [h1, SvmState.readU64_writeU64_same]
          rw [hCS3] at hRS
          refine ⟨fun x hx => ?_, by unfold StackStep at hSt02 ⊢; rw [hSpS]; exact hSt02,
            by rw [hCL', u64_sub_toNat_noWrap hGeN, hRS]; rw [hCL2] at hGeN ⊢; rw [hCS2]; omega,
            fun hc _ => hClamp hc,
            ⟨spread.toNat, 0, by dsimp only [markP] at hNotZeroOrEq; simp only [hNotZeroOrEq, ↓reduceIte, Nat.add_zero, hSprNat]; exact Nat.le_refl _,
              by rw [hCL', u64_sub_toNat_noWrap hGeN, hCL2] at *; omega,
              by rw [hRS, hCS2]; omega⟩⟩
          rw [hMS x (fun h => hx (Or.inr (Or.inr h))),
              mem_writeU64_outside_span s2 _ x _ hNWL (fun h => hx (Or.inr (Or.inl h))),
              hAcc02 x (fun h => hx (Or.inl h))]
        · simp only [hGt, ↓reduceIte] at hTail
          have hTail := bind_loadU64_ok hTail
          have ⟨hGe, hTail⟩ := bind_require_ok hTail
          have hGeN : spread.toNat ≤ (s2.readU64 (fSData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
          rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hStS, hAddL⟩
          rw [storeU64_ok_iff] at hStS; subst s3
          have ⟨hML, hSpL, hRL⟩ := addU64At_step hfL (by decide) hAddL
          have hCL3 : (s2.writeU64 (fSData + PflOff.capital) (s2.readU64 (fSData + PflOff.capital) - spread)).readU64 (fLData + PflOff.capital) = s2.readU64 (fLData + PflOff.capital) :=
            readU64_eq_of_memEqRange hNWL fun x hx => mem_writeU64_outside_span s2 _ x _ hNWS fun hin =>
              spanValid_disj_other_acct hfL hfS (by decide) (by decide) hLS hx hin
          have hCS' : s'.readU64 (fSData + PflOff.capital) = s2.readU64 (fSData + PflOff.capital) - spread := by
            have h1 : s'.readU64 (fSData + PflOff.capital) = (s2.writeU64 (fSData + PflOff.capital) (s2.readU64 (fSData + PflOff.capital) - spread)).readU64 (fSData + PflOff.capital) :=
              readU64_eq_of_memEqRange hNWS fun x hx => hML x (spanValid_disj_other_acct hfS hfL (by decide) (by decide) (spansDisjoint_symm hLS) hx)
            rw [h1, SvmState.readU64_writeU64_same]
          rw [hCL3] at hRL
          refine ⟨fun x hx => ?_, by unfold StackStep at hSt02 ⊢; rw [hSpL]; exact hSt02,
            by rw [hCS', u64_sub_toNat_noWrap hGeN, hRL]; rw [hCS2] at hGeN ⊢; rw [hCL2]; omega,
            fun hc _ => hClamp hc,
            ⟨0, spread.toNat, by dsimp only [markP] at hNotZeroOrEq; simp only [hNotZeroOrEq, ↓reduceIte, Nat.zero_add, hSprNat]; exact Nat.le_refl _,
              by rw [hRL, hCL2]; omega,
              by rw [hCS', u64_sub_toNat_noWrap hGeN, hCS2] at *; omega⟩⟩
          rw [hML x (fun h => hx (Or.inr (Or.inl h))),
              mem_writeU64_outside_span s2 _ x _ hNWS (fun h => hx (Or.inr (Or.inr h))),
              hAcc02 x (fun h => hx (Or.inl h))]
      · simp only [hPos, ↓reduceIte, pure_ok_iff] at hTail; rcases hTail with ⟨_, hs'⟩; subst s'
        exact ⟨memEqOutside_weaken hAcc02 (fun _ h => Or.inl h), hSt02, by rw [hCL2, hCS2],
          fun hc _ => hClamp hc, ⟨0, 0, Nat.zero_le _, by rw [hCL2], by rw [hCS2]⟩⟩

theorem kernel_validateMatcherHeader_spec (mcData reqSeq : UInt64) (s s' : SvmState)
    (hok : Program.validateMatcherHeader mcData reqSeq s = .ok () s') :
    s' = s ∧ s.readU32 (mcData + 0) = MAGIC_MRET ∧ s.readU32 (mcData + 4) = 0 ∧ s.readU64 (mcData + 8) = reqSeq := by
  unfold Program.validateMatcherHeader at hok
  have hok := bind_loadU32_ok hok; have hok := bind_loadU32_ok hok; have hok := bind_loadU64_ok hok
  rw [require_ok_iff] at hok; rcases hok with ⟨hc, hs'⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hs', hc.1.1, hc.1.2, hc.2⟩

theorem kernel_validateMatcherLeg_spec (legRetPtr maxQty limitPrice execPrice fillQty : UInt64)
    (takerIsBuying : UInt8) (s s' : SvmState)
    (hok : Program.validateMatcherLeg legRetPtr maxQty limitPrice takerIsBuying s = .ok (execPrice, fillQty) s') :
    s' = s ∧ execPrice = s.readU64 (legRetPtr + 0) ∧ fillQty = s.readU64 (legRetPtr + 8) ∧
    0 < execPrice.toNat ∧ execPrice.toNat ≤ MAX_PRICE.toNat ∧
    0 < fillQty.toNat ∧ fillQty.toNat ≤ maxQty.toNat ∧
    (limitPrice ≠ 0 →
      (takerIsBuying ≠ 0 → execPrice.toNat ≤ limitPrice.toNat) ∧
      (takerIsBuying = 0 → limitPrice.toNat ≤ execPrice.toNat)) := by
  unfold Program.validateMatcherLeg at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hRng, hok⟩ := bind_require_ok hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng
  have hLim : s' = s ∧ execPrice = s.readU64 (legRetPtr + 0) ∧ fillQty = s.readU64 (legRetPtr + 8) ∧
      (limitPrice ≠ 0 →
        (takerIsBuying ≠ 0 → (s.readU64 (legRetPtr + 0)).toNat ≤ limitPrice.toNat) ∧
        (takerIsBuying = 0 → limitPrice.toNat ≤ (s.readU64 (legRetPtr + 0)).toNat)) := by
    by_cases hL0 : limitPrice = 0
    · have hf : (limitPrice != 0) = false := by simp [hL0]
      simp only [hf, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok
      rcases hok with ⟨hP, hs'⟩
      exact ⟨hs', (Prod.mk.inj hP).1, (Prod.mk.inj hP).2, fun h => absurd hL0 h⟩
    · have ht : (limitPrice != 0) = true := bne_iff_ne.mpr hL0
      simp only [ht, ↓reduceIte] at hok
      by_cases hB : takerIsBuying = 0
      · have hbf : (takerIsBuying != 0) = false := by simp [hB]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hok
        have ⟨hGe, hRet⟩ := bind_require_ok hok
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨hP, hs'⟩
        exact ⟨hs', (Prod.mk.inj hP).1, (Prod.mk.inj hP).2,
          fun _ => ⟨fun h => absurd hB h, fun _ => UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)⟩⟩
      · have hbt : (takerIsBuying != 0) = true := bne_iff_ne.mpr hB
        simp only [hbt, ↓reduceIte] at hok
        have ⟨hLe, hRet⟩ := bind_require_ok hok
        rw [pure_ok_iff] at hRet; rcases hRet with ⟨hP, hs'⟩
        exact ⟨hs', (Prod.mk.inj hP).1, (Prod.mk.inj hP).2,
          fun _ => ⟨fun _ => UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLe), fun h => absurd h hB⟩⟩
  rcases hLim with ⟨hs', rfl, rfl, hLim⟩
  exact ⟨hs', rfl, rfl, UInt64.lt_iff_toNat_lt.mp hRng.1.1.1, UInt64.le_iff_toNat_le.mp hRng.1.1.2,
    UInt64.lt_iff_toNat_lt.mp hRng.1.2, UInt64.le_iff_toNat_le.mp hRng.2, hLim⟩

/-! #### Kernel 11: `checkFundingCfg` (S2 Irrecoverable Fee Budget) & `computeBuiltInFunding` -/

private theorem u64_and_ffff_le (x : UInt64) : (x &&& 0xFFFF).toNat ≤ 65535 := by
  have h1 : (x &&& 0xFFFF).toNat = x.toNat &&& (0xFFFF : UInt64).toNat := rfl
  rw [h1]; exact Nat.and_le_right

theorem kernel_checkFundingCfg_spec (fundingCfg tradeFeeBps maxMoveBps : UInt64)
    (s s' : SvmState)
    (hok : Program.checkFundingCfg fundingCfg tradeFeeBps maxMoveBps s = .ok () s') :
    s' = s ∧
    (fundingCfg ≠ 0 →
      let baseIntE6   := (fundingCfg &&& 0xFFFF).toNat
      let deadbandE6  := ((fundingCfg >>> 16) &&& 0xFFFF).toNat
      let maxFundBps  := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
      let decaySlots  := ((fundingCfg >>> 48) &&& 0xFFFF).toNat
      0 < tradeFeeBps.toNat ∧ tradeFeeBps.toNat ≤ 1000 ∧ maxMoveBps.toNat ≤ 1500 ∧
      1 ≤ maxFundBps ∧ maxFundBps ≤ MAX_FUND_8H_BPS.toNat ∧ 1 ≤ decaySlots ∧
      baseIntE6 ≤ maxFundBps * 100 ∧ deadbandE6 ≤ MAX_FUND_DEADBAND_E6.toNat ∧
      maxFundBps * decaySlots ≤ tradeFeeBps.toNat * SLOTS_PER_8H.toNat ∧
      maxMoveBps.toNat * decaySlots ≤ tradeFeeBps.toNat * SLOTS_PER_8H.toNat) := by
  unfold Program.checkFundingCfg at hok
  by_cases h0 : fundingCfg = 0
  · have hf : (fundingCfg != 0) = false := by simp [h0]
    simp only [hf, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩
    exact ⟨hs', fun h => absurd h0 h⟩
  · have ht : (fundingCfg != 0) = true := bne_iff_ne.mpr h0
    simp only [ht, ↓reduceIte, require_ok_iff] at hok
    rcases hok with ⟨hc, hs'⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hTFpos, hTF⟩, hMM⟩, hMF1⟩, hMF2⟩, hDec⟩, hBI⟩, hDB⟩, hB1⟩, hB2⟩
    have hTFp : 0 < tradeFeeBps.toNat := UInt64.lt_iff_toNat_lt.mp hTFpos
    have hTFn : tradeFeeBps.toNat ≤ 1000 := UInt64.le_iff_toNat_le.mp hTF
    have hMMn : maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp hMM
    have hMF1n : 1 ≤ ((fundingCfg >>> 32) &&& 0xFFFF).toNat := UInt64.le_iff_toNat_le.mp hMF1
    have hMF2n : ((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ MAX_FUND_8H_BPS.toNat := UInt64.le_iff_toNat_le.mp hMF2
    have hDecn : 1 ≤ ((fundingCfg >>> 48) &&& 0xFFFF).toNat := UInt64.le_iff_toNat_le.mp hDec
    have hDecMax := u64_and_ffff_le (fundingCfg >>> 48)
    have hDBn : ((fundingCfg >>> 16) &&& 0xFFFF).toNat ≤ MAX_FUND_DEADBAND_E6.toNat := UInt64.le_iff_toNat_le.mp hDB
    have hSl8h : SLOTS_PER_8H.toNat = 72000 := rfl
    have hMfMax : MAX_FUND_8H_BPS.toNat = 1000 := rfl
    have hBudEq : (tradeFeeBps * SLOTS_PER_8H).toNat = tradeFeeBps.toNat * SLOTS_PER_8H.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by rw [hSl8h]; omega)
    have hMf100 : (((fundingCfg >>> 32) &&& (0xFFFF : UInt64)) * 100).toNat = ((fundingCfg >>> 32) &&& (0xFFFF : UInt64)).toNat * 100 := by
      rw [UInt64.toNat_mul]; have : (100 : UInt64).toNat = 100 := rfl; rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hB1L : (((fundingCfg >>> 32) &&& (0xFFFF : UInt64)) * ((fundingCfg >>> 48) &&& (0xFFFF : UInt64))).toNat =
        ((fundingCfg >>> 32) &&& (0xFFFF : UInt64)).toNat * ((fundingCfg >>> 48) &&& (0xFFFF : UInt64)).toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hMF2n hDecMax; omega)
    have hB2L : (maxMoveBps * ((fundingCfg >>> 48) &&& (0xFFFF : UInt64))).toNat =
        maxMoveBps.toNat * ((fundingCfg >>> 48) &&& (0xFFFF : UInt64)).toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hMMn hDecMax; omega)
    have hBIn : (fundingCfg &&& (0xFFFF : UInt64)).toNat ≤ ((fundingCfg >>> 32) &&& (0xFFFF : UInt64)).toNat * 100 := by
      rw [← hMf100]; exact UInt64.le_iff_toNat_le.mp hBI
    have hB1n : ((fundingCfg >>> 32) &&& (0xFFFF : UInt64)).toNat * ((fundingCfg >>> 48) &&& (0xFFFF : UInt64)).toNat ≤
        tradeFeeBps.toNat * SLOTS_PER_8H.toNat := by
      rw [← hB1L, ← hBudEq]; exact UInt64.le_iff_toNat_le.mp hB1
    have hB2n : maxMoveBps.toNat * ((fundingCfg >>> 48) &&& (0xFFFF : UInt64)).toNat ≤
        tradeFeeBps.toNat * SLOTS_PER_8H.toNat := by
      rw [← hB2L, ← hBudEq]; exact UInt64.le_iff_toNat_le.mp hB2
    exact ⟨hs', fun _ => ⟨hTFp, hTFn, hMMn, hMF1n, hMF2n, hDecn, hBIn, hDBn, hB1n, hB2n⟩⟩

private theorem ite_sol_cases {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    {s s' : SvmState} {r : α}
    (h : (if c then a else b) s = .ok r s') :
    a s = .ok r s' ∨ b s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

private theorem fundingRateDt_bound (rawSign : UInt8) (rateMagRaw baseDb maxFundE6 premDt dt : UInt64)
    (hMf100 : maxFundE6.toNat ≤ 100000) (hDtLe : dt.toNat ≤ SLOTS_PER_8H.toNat)
    (hPremDtLe : premDt.toNat ≤ dt.toNat) :
    let rateMagE6 := if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6
    let tailDt := dt - premDt
    let zeroPremRateE6 := if baseDb < maxFundE6 then baseDb else maxFundE6
    let premAcc := rateMagE6 * premDt
    let baseAcc := zeroPremRateE6 * tailDt
    let totalRateDt :=
      if (rawSign == 0) = true then premAcc + baseAcc
      else if premAcc ≥ baseAcc then premAcc - baseAcc
      else baseAcc - premAcc
    totalRateDt.toNat ≤ maxFundE6.toNat * dt.toNat := by
  dsimp only
  have hSl8h : SLOTS_PER_8H.toNat = 72000 := rfl
  have hMinLe : ∀ x : UInt64, (if x < maxFundE6 then x else maxFundE6).toNat ≤ maxFundE6.toNat := fun x => by
    by_cases h : x < maxFundE6
    · simp only [h, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  have hTailDt : (dt - premDt).toNat = dt.toNat - premDt.toNat := u64_sub_toNat_noWrap hPremDtLe
  have hMulLe : ∀ a b : UInt64, a.toNat ≤ maxFundE6.toNat → b.toNat ≤ dt.toNat →
      (a * b).toNat ≤ maxFundE6.toNat * b.toNat := fun a b ha hb => by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by
      have := Nat.mul_le_mul ha hb; have := Nat.mul_le_mul hMf100 hDtLe; omega)]
    exact Nat.mul_le_mul_right _ ha
  have hPABd := hMulLe (if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6) premDt (hMinLe _) hPremDtLe
  have hBABd := hMulLe (if baseDb < maxFundE6 then baseDb else maxFundE6) (dt - premDt) (hMinLe _) (by omega)
  have hSumBd : maxFundE6.toNat * premDt.toNat + maxFundE6.toNat * (dt - premDt).toNat = maxFundE6.toNat * dt.toNat := by
    rw [← Nat.mul_add, hTailDt, Nat.add_sub_of_le hPremDtLe]
  by_cases hS0 : (rawSign == 0) = true
  · simp only [hS0, ↓reduceIte]
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hMf100 hDtLe; omega)]
    omega
  · simp only [hS0, Bool.false_eq_true, ↓reduceIte]
    by_cases hge : (if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6) * premDt ≥
        (if baseDb < maxFundE6 then baseDb else maxFundE6) * (dt - premDt)
    · simp only [hge, ↓reduceIte, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hge)]; omega
    · simp only [hge, ↓reduceIte]
      have hle : ((if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6) * premDt).toNat ≤
          ((if baseDb < maxFundE6 then baseDb else maxFundE6) * (dt - premDt)).toNat :=
        Nat.le_of_not_lt fun h => hge (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h))
      rw [u64_sub_toNat_noWrap hle]; omega

theorem kernel_computeBuiltInFunding_spec
    (fundingCfg premBiased oldPrice remBudget dt : UInt64)
    (fSign : UInt8) (fundE6 nextPrem : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 16)
    (hok : Program.computeBuiltInFunding fundingCfg premBiased oldPrice remBudget dt s =
      .ok (fSign, fundE6, nextPrem) s') :
    AccMemUnchanged s s' ∧ StackStep s s' 16 ∧
    fundE6.toNat ≤ remBudget.toNat ∧
    (((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ MAX_FUND_8H_BPS.toNat →
      dt.toNat ≤ SLOTS_PER_8H.toNat →
      fundE6.toNat ≤ mulDivNat oldPrice.toNat
        (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat)
        (POS_SCALE.toNat * SLOTS_PER_8H.toNat)) := by
  unfold Program.computeBuiltInFunding at hok
  rcases do_if_val_jp_ok hok with ⟨rawFundE6, s1, hRaw, hok⟩
  dsimp only at hok
  have hStep1 : AccMemUnchanged s s1 ∧ StackStep s s1 8 ∧
      (rawFundE6.toNat = 0 ∨
        (((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ MAX_FUND_8H_BPS.toNat → dt.toNat ≤ SLOTS_PER_8H.toNat →
          rawFundE6.toNat ≤ mulDivNat oldPrice.toNat
            (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat)
            (POS_SCALE.toNat * SLOTS_PER_8H.toNat))) := by
    rcases ite_sol_cases hRaw with hZero | hMul
    · rw [pure_ok_iff] at hZero; rcases hZero with ⟨rfl, hs1⟩; subst s1
      exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8, Or.inl rfl⟩
    · have ⟨_, hrn, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec oldPrice _ (POS_SCALE * SLOTS_PER_8H) rawFundE6 s s1 (hSp.mono (by omega)) hMul
      refine ⟨hAcc1, hSt1, Or.inr fun hMfLe hDtLe => ?_⟩
      have hDenEq : (POS_SCALE * SLOTS_PER_8H).toNat = POS_SCALE.toNat * SLOTS_PER_8H.toNat := by decide
      have hMfMax : MAX_FUND_8H_BPS.toNat = 1000 := rfl
      have hMf100 : (((fundingCfg >>> 32) &&& (0xFFFF : UInt64)) * 100).toNat = ((fundingCfg >>> 32) &&& (0xFFFF : UInt64)).toNat * 100 := by
        rw [UInt64.toNat_mul]; have : (100 : UInt64).toNat = 100 := rfl; rw [this]; exact Nat.mod_eq_of_lt (by omega)
      have hPremDtLe : (if ((fundingCfg >>> 48 &&& (0xFFFF : UInt64)) == 0 || decide (dt < (fundingCfg >>> 48 &&& (0xFFFF : UInt64)))) = true then dt else (fundingCfg >>> 48 &&& (0xFFFF : UInt64))).toNat ≤ dt.toNat := by
        by_cases h : ((fundingCfg >>> 48 &&& (0xFFFF : UInt64)) == 0 || decide (dt < (fundingCfg >>> 48 &&& (0xFFFF : UInt64)))) = true
        · simp only [h, ↓reduceIte]; exact Nat.le_refl _
        · simp only [h, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
          exact Nat.le_of_not_lt fun hlt => h.2 (UInt64.lt_iff_toNat_lt.mpr hlt)
      rw [hrn, MathSpecs.floorMulDiv_eq_mulDivNat, hDenEq, ← hMf100]
      unfold mulDivNat
      exact Nat.div_le_div_right (Nat.mul_le_mul_left oldPrice.toNat
        (fundingRateDt_bound _ _ _ _ _ dt (by omega) hDtLe hPremDtLe))
  rcases hStep1 with ⟨hAcc1, hSt1, hRawBd⟩
  have hSp1 : StackRoom s1 8 := hSt1.room_after (need := 8) hSp
  have hStep2 : AccMemUnchanged s1 s' ∧ StackStep s1 s' 8 ∧
      fundE6 = (if rawFundE6 < remBudget then rawFundE6 else remBudget) := by
    rcases ite_sol_cases hok with hDecay | hKeep
    · rw [bind_ok_iff] at hDecay; rcases hDecay with ⟨_, s2, hP1, hP2⟩
      rw [pure_ok_iff] at hP1 hP2; rcases hP1 with ⟨_, hs2⟩; subst s2; rcases hP2 with ⟨hP, hs'⟩; subst s'
      exact ⟨AccMemUnchanged.refl s1, StackStep.refl s1 8, (Prod.mk.inj (Prod.mk.inj hP).2).1⟩
    · rcases ite_sol_cases hKeep with hPos | hNeg
      · rw [bind_ok_iff] at hPos; rcases hPos with ⟨dec, s2a, hMul, hRet2⟩
        rw [bind_ok_iff] at hRet2; rcases hRet2 with ⟨_, s2b, hP1, hP2⟩
        rw [pure_ok_iff] at hP1 hP2; rcases hP1 with ⟨_, hs2b⟩; subst s2b; rcases hP2 with ⟨hP, hs'⟩; subst s'
        have ⟨_, _, _, _, hSt2, hAcc2, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ dec s1 s2a hSp1 hMul
        exact ⟨hAcc2, hSt2, (Prod.mk.inj (Prod.mk.inj hP).2).1⟩
      · rw [bind_ok_iff] at hNeg; rcases hNeg with ⟨dec, s2a, hMul, hRet2⟩
        rw [bind_ok_iff] at hRet2; rcases hRet2 with ⟨_, s2b, hP1, hP2⟩
        rw [pure_ok_iff] at hP1 hP2; rcases hP1 with ⟨_, hs2b⟩; subst s2b; rcases hP2 with ⟨hP, hs'⟩; subst s'
        have ⟨_, _, _, _, hSt2, hAcc2, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ dec s1 s2a hSp1 hMul
        exact ⟨hAcc2, hSt2, (Prod.mk.inj (Prod.mk.inj hP).2).1⟩
  rcases hStep2 with ⟨hAcc2, hSt2, hEqF⟩
  have hFundLeRem : fundE6.toNat ≤ remBudget.toNat := by
    rw [hEqF]; by_cases h : rawFundE6 < remBudget
    · simp only [h, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  have hFundLeRaw : fundE6.toNat ≤ rawFundE6.toNat := by
    rw [hEqF]; by_cases h : rawFundE6 < remBudget
    · simp only [h, ↓reduceIte]; exact Nat.le_refl _
    · simp only [h, ↓reduceIte]; exact Nat.le_of_not_lt fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
  refine ⟨hAcc1.trans hAcc2, hSt1.trans hSt2, hFundLeRem, fun hMfLe hDtLe => ?_⟩
  rcases hRawBd with h0 | hBd
  · omega
  · exact Nat.le_trans hFundLeRaw (hBd hMfLe hDtLe)

/-- Pure helper: `mulDivNat adl d ADL_ONE ≤ d` when `adl ≤ ADL_ONE`, and
    `(if r = 0 then d else mulDivCeilNat oi d r) ≤ d` when `oi ≤ r`. -/
private theorem oracle_dk_le_step {oi r adl d : Nat}
    (hOiLe : oi ≤ r) (hAdlLe : adl ≤ ADL_ONE.toNat) :
    mulDivNat adl d ADL_ONE.toNat ≤ d ∧
    (if r = 0 then d else mulDivCeilNat oi d r) ≤ d := by
  have hOnePos : 0 < ADL_ONE.toNat := by decide
  constructor
  · apply mulDivNat_le_of_mul_le hOnePos
    calc adl * d ≤ ADL_ONE.toNat * d := Nat.mul_le_mul_right d hAdlLe
      _ = d * ADL_ONE.toNat := Nat.mul_comm _ _
  · split
    · exact Nat.le_refl _
    · next hne =>
      have hPos : 0 < r := Nat.pos_of_ne_zero hne
      unfold mulDivCeilNat
      have h1 : oi * d + (r - 1) ≤ r * d + (r - 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right d hOiLe) _
      have h2 : (r * d + (r - 1)) / r = d := by
        rw [Nat.mul_add_div hPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      exact Nat.le_trans (Nat.div_le_div_right h1) (Nat.le_of_eq h2)

/-- **Item 1 Oracle Mark-Price & `k`-Accumulator Clamp Spec (`kernel_updateOracle_tail_clamp_spec`)**:
    For the tail of `Program.handleUpdateOracle` (lines 1025–1052) under pro-rata ADL bounds
    (`oiL ≤ rL`, `oiS ≤ rS`, `adlL ≤ ADL_ONE`, `adlS ≤ ADL_ONE`), proves exact post-state
    `markPrice`, `lastOracleSlot`, and tight `natAbsDiff` bounds:
      `|ΔmarkPrice| = diff`, `|ΔkLong| ≤ diff + effFundE6`, `|ΔkShort| ≤ diff + effFundE6`! -/
theorem kernel_updateOracle_tail_clamp_spec
    (mData oldPrice newPrice diff oiL oiS rL rS curSlot effFundE6 : UInt64) (effFundSign : UInt8)
    (s s' : SvmState)
    (hm : MktPtrValid mData) (hSp : StackRoom s 64)
    (hOiLLe : oiL.toNat ≤ rL.toNat)
    (hOiSLe : oiS.toNat ≤ rS.toNat)
    (hAdlLLe0 : (s.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat)
    (hAdlSLe0 : (s.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat)
    (hok : (do
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let adlL ← loadU64 mData MktOff.adlLong
      let adlS ← loadU64 mData MktOff.adlShort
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
      log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s = .ok () s') :
    s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
    s'.readU64 (mData + MktOff.lastOracleSlot) = curSlot ∧
    natAbsDiff (s'.readU64 (mData + MktOff.kLong)).toNat (s.readU64 (mData + MktOff.kLong)).toNat ≤
      diff.toNat + effFundE6.toNat ∧
    natAbsDiff (s'.readU64 (mData + MktOff.kShort)).toNat (s.readU64 (mData + MktOff.kShort)).toNat ≤
      diff.toNat + effFundE6.toNat := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  -- Helper: compute `dk ← if r == 0 then pure d else mulDiv64Ceil oi d r` gives `dk ≤ d` and `AccMemUnchanged`
  have hDkStep : ∀ (oi r d dk : UInt64) (st st' : SvmState),
      oi.toNat ≤ r.toNat → StackRoom st 8 →
      (if r == 0 then pure d else Math.mulDiv64Ceil oi d r) st = .ok dk st' →
      dk.toNat ≤ d.toNat ∧ AccMemUnchanged st st' ∧ StackStep st st' 8 := fun oi r d dk st st' hLe hSpSt h => by
    by_cases hr0 : r = 0
    · subst hr0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨Nat.le_refl _, AccMemUnchanged.refl _, StackStep.refl _ 8⟩
    · have hrf : (r == 0) = false := beq_false_of_ne hr0
      simp only [hrf, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hRpos, hEq, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec oi d r dk st st' hSpSt h
      have hNe0 : r.toNat ≠ 0 := by omega
      have hBd := (oracle_dk_le_step (d := d.toNat) hLe (Nat.le_refl _)).2
      simp only [hNe0, ↓reduceIte] at hBd
      rw [hEq, MathSpecs.ceilMulDiv_eq_mulDivCeilNat _ _ _ hRpos]
      exact ⟨hBd, hAcc, hSt⟩
  -- Helper: `mulDiv64 adl d ADL_ONE` gives `r ≤ d` when `adl ≤ ADL_ONE`
  have hAdlStep : ∀ (adl d res : UInt64) (st st' : SvmState),
      adl.toNat ≤ ADL_ONE.toNat → StackRoom st 8 →
      Math.mulDiv64 adl d ADL_ONE st = .ok res st' →
      res.toNat ≤ d.toNat ∧ AccMemUnchanged st st' ∧ StackStep st st' 8 := fun adl d res st st' hLe hSpSt h => by
    have ⟨_, hEq, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64_full_spec adl d ADL_ONE res st st' hSpSt h
    rw [hEq, MathSpecs.floorMulDiv_eq_mulDivNat]
    exact ⟨(oracle_dk_le_step (oi := 0) (r := 0) (d := d.toNat) (Nat.le_refl _) hLe).1, hAcc, hSt⟩
  -- Continuation-passing breakdown matching Lean's `do` join-point elaboration (`hFinal`, `hFund`, `hPrice`, `hNot`)
  have hTri : ∀ a b c k1 k2 : Nat, natAbsDiff b a ≤ k1 → natAbsDiff c b ≤ k2 → natAbsDiff c a ≤ k1 + k2 := by
    intro a b c k1 k2 h1 h2; unfold natAbsDiff at h1 h2 ⊢; split at h1 <;> split at h2 <;> split <;> omega
  have hFinal : ∀ (s3 : SvmState),
      (do
        storeU64 mData MktOff.markPrice newPrice
        storeU64 mData MktOff.lastOracleSlot curSlot
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s3 = .ok () s' →
      s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
      s'.readU64 (mData + MktOff.lastOracleSlot) = curSlot ∧
      s'.readU64 (mData + MktOff.kLong) = s3.readU64 (mData + MktOff.kLong) ∧
      s'.readU64 (mData + MktOff.kShort) = s3.readU64 (mData + MktOff.kShort) := fun s3 hTail => by
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s4, hStP, hTail⟩; rw [storeU64_ok_iff] at hStP; subst s4
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s5, hStS, hTail⟩; rw [storeU64_ok_iff] at hStS; subst s5
    have hTail := bind_loadU64_ok hTail
    have hLogMem : s'.mem = ((s3.writeU64 (mData + MktOff.markPrice) newPrice).writeU64 (mData + MktOff.lastOracleSlot) curSlot).mem := by
      unfold log64 sysLog64 at hTail; cases hTail; rfl
    have hRdLog : ∀ p : UInt64, s'.readU64 p = ((s3.writeU64 (mData + MktOff.markPrice) newPrice).writeU64 (mData + MktOff.lastOracleSlot) curSlot).readU64 p := fun p => by
      unfold SvmState.readU64 SvmState.readU32; simp [hLogMem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hRdLog, readU64_eq_of_memEqRange (hNW_M MktOff.markPrice (by decide)) fun x hx =>
            mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.lastOracleSlot (by decide))
              (spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
          SvmState.readU64_writeU64_same]
    · rw [hRdLog, SvmState.readU64_writeU64_same]
    · rw [hRdLog]
      exact readU64_eq_of_memEqRange (hNW_M MktOff.kLong (by decide)) fun x hx => by
        rw [mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.lastOracleSlot (by decide))
              (spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
            mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.markPrice (by decide))
              (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]
    · rw [hRdLog]
      exact readU64_eq_of_memEqRange (hNW_M MktOff.kShort (by decide)) fun x hx => by
        rw [mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.lastOracleSlot (by decide))
              (spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
            mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.markPrice (by decide))
              (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]
  have hSubAdd : ∀ (oSub oAdd oi r adl d : UInt64) (st : SvmState) (k : SolanaM Unit),
      (oSub = MktOff.kLong ∧ oAdd = MktOff.kShort ∨ oSub = MktOff.kShort ∧ oAdd = MktOff.kLong) →
      oi.toNat ≤ r.toNat → adl.toNat ≤ ADL_ONE.toNat → StackRoom st 24 →
      (do
        let dk ← if r == 0 then pure d else Math.mulDiv64Ceil oi d r
        Program.subU64At mData oSub dk
        Program.addU64At mData oAdd (← Math.mulDiv64 adl d ADL_ONE)
        k) st = .ok () s' →
      ∃ st', StackStep st st' 16 ∧
        natAbsDiff (st'.readU64 (mData + MktOff.kLong)).toNat (st.readU64 (mData + MktOff.kLong)).toNat ≤ d.toNat ∧
        natAbsDiff (st'.readU64 (mData + MktOff.kShort)).toNat (st.readU64 (mData + MktOff.kShort)).toNat ≤ d.toNat ∧
        k st' = .ok () s' := fun oSub oAdd oi r adl d st k hOrds hOiLe hAdlLe hSpSt h => by
    rcases do_if_val_jp_ok h with ⟨dk, sa, hDk, h⟩
    have ⟨hdkLe, hAccA, hStA⟩ := hDkStep oi r d dk st sa hOiLe (hSpSt.mono (by omega)) hDk
    rw [bind_ok_iff] at h; rcases h with ⟨_, sb, hSub, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨vAdd, sc, hMul, h⟩
    rw [bind_ok_iff] at h; rcases h with ⟨_, st', hAdd, hK⟩
    have hKLA : sa.readU64 (mData + MktOff.kLong) = st.readU64 (mData + MktOff.kLong) :=
      hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccA.to_memStackOr (fun _ _ h => h)
    have hKSA : sa.readU64 (mData + MktOff.kShort) = st.readU64 (mData + MktOff.kShort) :=
      hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccA.to_memStackOr (fun _ _ h => h)
    rcases hOrds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ⟨hMB, hSpB, hRB⟩ := subU64At_step hm (by decide) hSub
      have hSpB_r : StackRoom sb 16 := by
        have h1 := hStA.room_after (need := 16) hSpSt; unfold StackRoom at h1 ⊢; rw [hSpB]; exact h1
      have ⟨hvAdd, hAccC, hStC⟩ := hAdlStep adl d vAdd sb sc hAdlLe (hSpB_r.mono (by omega)) hMul
      have ⟨hM2, hSp2, hR2⟩ := addU64At_step hm (by decide) hAdd
      have hKSB : sb.readU64 (mData + MktOff.kShort) = sa.readU64 (mData + MktOff.kShort) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.kShort (by decide)) fun x hx => hMB x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hKLC : sc.readU64 (mData + MktOff.kLong) = sb.readU64 (mData + MktOff.kLong) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccC.to_memStackOr (fun _ _ h => h)
      have hKSC : sc.readU64 (mData + MktOff.kShort) = sb.readU64 (mData + MktOff.kShort) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccC.to_memStackOr (fun _ _ h => h)
      have hKL2 : st'.readU64 (mData + MktOff.kLong) = sc.readU64 (mData + MktOff.kLong) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.kLong (by decide)) fun x hx => hM2 x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hSt02 : StackStep st st' 16 :=
        (show StackStep st sb 8 by unfold StackStep at hStA ⊢; rw [hSpB]; exact hStA).trans
        (show StackStep sb st' 8 by unfold StackStep at hStC ⊢; rw [hSp2]; exact hStC)
      refine ⟨st', hSt02, ?_, ?_, hK⟩
      · rw [hKL2, hKLC, hKLA] at *; exact natAbsDiff_le_of_le (by omega) (by omega)
      · rw [hKSC, hKSB, hKSA] at hR2; exact natAbsDiff_le_of_le (by omega) (by omega)
    · have ⟨hMB, hSpB, hRB⟩ := subU64At_step hm (by decide) hSub
      have hSpB_r : StackRoom sb 16 := by
        have h1 := hStA.room_after (need := 16) hSpSt; unfold StackRoom at h1 ⊢; rw [hSpB]; exact h1
      have ⟨hvAdd, hAccC, hStC⟩ := hAdlStep adl d vAdd sb sc hAdlLe (hSpB_r.mono (by omega)) hMul
      have ⟨hM2, hSp2, hR2⟩ := addU64At_step hm (by decide) hAdd
      have hKLB : sb.readU64 (mData + MktOff.kLong) = sa.readU64 (mData + MktOff.kLong) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.kLong (by decide)) fun x hx => hMB x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hKLC : sc.readU64 (mData + MktOff.kLong) = sb.readU64 (mData + MktOff.kLong) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccC.to_memStackOr (fun _ _ h => h)
      have hKSC : sc.readU64 (mData + MktOff.kShort) = sb.readU64 (mData + MktOff.kShort) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccC.to_memStackOr (fun _ _ h => h)
      have hKS2 : st'.readU64 (mData + MktOff.kShort) = sc.readU64 (mData + MktOff.kShort) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.kShort (by decide)) fun x hx => hM2 x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hSt02 : StackStep st st' 16 :=
        (show StackStep st sb 8 by unfold StackStep at hStA ⊢; rw [hSpB]; exact hStA).trans
        (show StackStep sb st' 8 by unfold StackStep at hStC ⊢; rw [hSp2]; exact hStC)
      refine ⟨st', hSt02, ?_, ?_, hK⟩
      · rw [hKLC, hKLB, hKLA] at hR2; exact natAbsDiff_le_of_le (by omega) (by omega)
      · rw [hKS2, hKSC, hKSA] at *; exact natAbsDiff_le_of_le (by omega) (by omega)
  have hFund : ∀ (adlL adlS : UInt64) (s2 : SvmState),
      adlL.toNat ≤ ADL_ONE.toNat → adlS.toNat ≤ ADL_ONE.toNat → StackRoom s2 40 →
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
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s2 = .ok () s' →
      s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
      s'.readU64 (mData + MktOff.lastOracleSlot) = curSlot ∧
      natAbsDiff (s'.readU64 (mData + MktOff.kLong)).toNat (s2.readU64 (mData + MktOff.kLong)).toNat ≤ effFundE6.toNat ∧
      natAbsDiff (s'.readU64 (mData + MktOff.kShort)).toNat (s2.readU64 (mData + MktOff.kShort)).toNat ≤ effFundE6.toNat := by
    intro adlL adlS s2 hAL hAS hSp2 hF
    by_cases hPos : effFundE6 > 0
    · simp only [hPos, ↓reduceIte] at hF
      by_cases hS0 : (effFundSign == 0) = true
      · simp only [hS0, ↓reduceIte] at hF
        obtain ⟨s3, _, hKL, hKS, hTail⟩ := hSubAdd MktOff.kLong MktOff.kShort oiL rL adlS effFundE6 s2 _ (Or.inl ⟨rfl, rfl⟩) hOiLLe hAS (hSp2.mono (by omega)) hF
        have ⟨hM, hSl, hKL', hKS'⟩ := hFinal s3 hTail
        exact ⟨hM, hSl, by rw [hKL']; exact hKL, by rw [hKS']; exact hKS⟩
      · simp only [hS0, Bool.false_eq_true, ↓reduceIte] at hF
        obtain ⟨s3, _, hKL, hKS, hTail⟩ := hSubAdd MktOff.kShort MktOff.kLong oiS rS adlL effFundE6 s2 _ (Or.inr ⟨rfl, rfl⟩) hOiSLe hAL (hSp2.mono (by omega)) hF
        have ⟨hM, hSl, hKL', hKS'⟩ := hFinal s3 hTail
        exact ⟨hM, hSl, by rw [hKL']; exact hKL, by rw [hKS']; exact hKS⟩
    · simp only [hPos, ↓reduceIte] at hF
      have ⟨hM, hSl, hKL', hKS'⟩ := hFinal s2 hF
      exact ⟨hM, hSl, by rw [hKL', natAbsDiff_self]; exact Nat.zero_le _, by rw [hKS', natAbsDiff_self]; exact Nat.zero_le _⟩
  have hAfterNot : ∀ (s1 : SvmState), AccMemUnchanged s s1 → StackRoom s1 56 →
      (do
        let adlL ← loadU64 mData MktOff.adlLong
        let adlS ← loadU64 mData MktOff.adlShort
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
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s1 = .ok () s' →
      s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
      s'.readU64 (mData + MktOff.lastOracleSlot) = curSlot ∧
      natAbsDiff (s'.readU64 (mData + MktOff.kLong)).toNat (s.readU64 (mData + MktOff.kLong)).toNat ≤
        diff.toNat + effFundE6.toNat ∧
      natAbsDiff (s'.readU64 (mData + MktOff.kShort)).toNat (s.readU64 (mData + MktOff.kShort)).toNat ≤
        diff.toNat + effFundE6.toNat := fun s1 hAcc1 hSp1 hP => by
    have hEq1 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
      hm.memEqOutside_readU64 (R := fun _ => False) hf' hAcc1.to_memStackOr (fun _ _ h => h)
    have hP := bind_loadU64_ok hP
    have hP := bind_loadU64_ok hP
    let adlL := s1.readU64 (mData + MktOff.adlLong)
    let adlS := s1.readU64 (mData + MktOff.adlShort)
    have hAL : adlL.toNat ≤ ADL_ONE.toNat := by dsimp only [adlL]; rw [hEq1 MktOff.adlLong (by decide)]; exact hAdlLLe0
    have hAS : adlS.toNat ≤ ADL_ONE.toNat := by dsimp only [adlS]; rw [hEq1 MktOff.adlShort (by decide)]; exact hAdlSLe0
    by_cases hGt : newPrice > oldPrice
    · simp only [hGt, ↓reduceIte] at hP
      rw [bind_ok_iff] at hP; rcases hP with ⟨vL, sa, hMul, hP⟩
      have ⟨hvL, hAccA, hStA⟩ := hAdlStep adlL diff vL s1 sa hAL (hSp1.mono (by omega)) hMul
      rw [bind_ok_iff] at hP; rcases hP with ⟨_, sb, hAddL, hP⟩
      have ⟨hMB, hSpB, hRB⟩ := addU64At_step hm (by decide) hAddL
      rcases do_if_val_jp_ok hP with ⟨dkS, sc, hDk, hP⟩
      have hSpB_r : StackRoom sb 48 := by
        have h1 := hStA.room_after (need := 48) hSp1; unfold StackRoom at h1 ⊢; rw [hSpB]; exact h1
      have ⟨hdkS, hAccC, hStC⟩ := hDkStep oiS rS diff dkS sb sc hOiSLe (hSpB_r.mono (by omega)) hDk
      rw [bind_ok_iff] at hP; rcases hP with ⟨_, s2, hSubS, hTail⟩
      have ⟨hM2, hSp2, hR2⟩ := subU64At_step hm (by decide) hSubS
      have hKLA : sa.readU64 (mData + MktOff.kLong) = s1.readU64 (mData + MktOff.kLong) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccA.to_memStackOr (fun _ _ h => h)
      have hKSA : sa.readU64 (mData + MktOff.kShort) = s1.readU64 (mData + MktOff.kShort) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccA.to_memStackOr (fun _ _ h => h)
      have hKSB : sb.readU64 (mData + MktOff.kShort) = sa.readU64 (mData + MktOff.kShort) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.kShort (by decide)) fun x hx => hMB x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hKLC : sc.readU64 (mData + MktOff.kLong) = sb.readU64 (mData + MktOff.kLong) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccC.to_memStackOr (fun _ _ h => h)
      have hKSC : sc.readU64 (mData + MktOff.kShort) = sb.readU64 (mData + MktOff.kShort) :=
        hm.memEqOutside_readU64 (R := fun _ => False) (by decide) hAccC.to_memStackOr (fun _ _ h => h)
      have hKL2 : s2.readU64 (mData + MktOff.kLong) = sc.readU64 (mData + MktOff.kLong) :=
        readU64_eq_of_memEqRange (hNW_M MktOff.kLong (by decide)) fun x hx => hM2 x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
      have hSp2 : StackRoom s2 40 := by
        have h1 := hStC.room_after (need := 40) hSpB_r; unfold StackRoom at h1 ⊢; rw [hSp2]; exact h1
      have ⟨hM, hSl, hDklF, hDksF⟩ := hFund adlL adlS s2 hAL hAS hSp2 hTail
      have hDkl12 : natAbsDiff (s2.readU64 (mData + MktOff.kLong)).toNat (s1.readU64 (mData + MktOff.kLong)).toNat ≤ diff.toNat := by
        rw [hKL2, hKLC]; rw [hKLA] at hRB; exact natAbsDiff_le_of_le (by omega) (by omega)
      have hDks12 : natAbsDiff (s2.readU64 (mData + MktOff.kShort)).toNat (s1.readU64 (mData + MktOff.kShort)).toNat ≤ diff.toNat := by
        rw [hKSC, hKSB, hKSA] at hR2; exact natAbsDiff_le_of_le (by omega) (by omega)
      exact ⟨hM, hSl,
        by rw [← hEq1 MktOff.kLong (by decide)]; exact hTri _ _ _ _ _ hDkl12 hDklF,
        by rw [← hEq1 MktOff.kShort (by decide)]; exact hTri _ _ _ _ _ hDks12 hDksF⟩
    · simp only [hGt, ↓reduceIte] at hP
      by_cases hLt : oldPrice > newPrice
      · simp only [hLt, ↓reduceIte] at hP
        obtain ⟨s2, hSt12, hDkl12, hDks12, hTail⟩ := hSubAdd MktOff.kLong MktOff.kShort oiL rL adlS diff s1 _ (Or.inl ⟨rfl, rfl⟩) hOiLLe hAS (hSp1.mono (by omega)) hP
        have ⟨hM, hSl, hDklF, hDksF⟩ := hFund adlL adlS s2 hAL hAS (hSt12.room_after (need := 40) hSp1) hTail
        exact ⟨hM, hSl,
          by rw [← hEq1 MktOff.kLong (by decide)]; exact hTri _ _ _ _ _ hDkl12 hDklF,
          by rw [← hEq1 MktOff.kShort (by decide)]; exact hTri _ _ _ _ _ hDks12 hDksF⟩
      · simp only [hLt, ↓reduceIte] at hP
        have ⟨hM, hSl, hDklF, hDksF⟩ := hFund adlL adlS s1 hAL hAS (hSp1.mono (by omega)) hP
        exact ⟨hM, hSl,
          by rw [← hEq1 MktOff.kLong (by decide)]; omega,
          by rw [← hEq1 MktOff.kShort (by decide)]; omega⟩
  -- Step 1: optional notional check (`AccMemUnchanged`, `StackStep 8`)
  dsimp only at hok
  by_cases hMaxPos : (if oiL > oiS then oiL else oiS) > 0
  · simp only [hMaxPos, ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨curNot, sa, hCeil, hok⟩
    have ⟨_, _, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ newPrice POS_SCALE curNot s sa (hSp.mono (by omega)) hCeil
    have ⟨_, hok⟩ := bind_require_ok hok
    exact hAfterNot sa hAcc (hSt.room_after (need := 56) hSp) hok
  · simp only [hMaxPos, ↓reduceIte] at hok
    exact hAfterNot s (AccMemUnchanged.refl s) (hSp.mono (by omega)) hok

/-! #### Kernel 12: `checkAllLegsFreshLoop` (+ U9 Idle Fast Path) & `requirePortfolioIm` -/

theorem verifyLegFreshAgainstMkt_spec (pflData lp mkt progId curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : Program.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  unfold Program.verifyLegFreshAgainstMkt at hok
  rcases bind_pureM_ok (PureM.requireKeyEq _ _ _) hok with ⟨_, _, hok⟩
  rcases bind_pureM_ok (PureM.dataLen _) hok with ⟨_, _, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU32_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok
  have hok := bind_loadU8_ok hok
  by_cases hNorm : (s.readU8 (lp + LegOff.bankruptMark) == 0 || requireLocked) = true
  · simp only [hNorm, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU8_ok hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨effRaw, s1, hMul, hok⟩
    have ⟨_, _, _, _, hSt1, hAcc1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ ADL_ONE effRaw s s1 (hSp.mono (by omega)) hMul
    rw [bind_ok_iff] at hok; rcases hok with ⟨expMm, s2, hMm, hok⟩
    have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec effRaw _ _ _ expMm s1 s2 (hSt1.room_after (need := 16) hSp) hMm
    have hok := bind_loadU64_ok hok
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_trans hAcc2 hAcc1, hSt1.trans hSt2⟩
  · simp only [hNorm, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hok⟩ := bind_require_ok hok
    have hok := bind_loadU64_ok hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨loss, s1, hCeil, hok⟩
    have ⟨_, hAcc1, hSt1⟩ := mulDiv64CeilSat_spec _ _ POS_SCALE loss s s1 (hSp.mono (by omega)) (by decide) hCeil
    have hok := bind_loadU64_ok hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨_, _, hok⟩
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨hAcc1, stackStep_mono hSt1 (by omega)⟩

theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (Program.findMktInArrLoop mktArr lpKey i count) := by
  intro s r s' hok
  unfold Program.findMktInArrLoop at hok
  by_cases hlt : i < count
  · simp only [hlt, ↓reduceDIte] at hok
    have hok := bind_loadU64_ok hok
    rcases bind_pureM_ok (PureM.pubkeyEq _ _) hok with ⟨eqB, _, hok⟩
    cases eqB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok
      exact findMktInArrLoop_pure mktArr lpKey (i + 1) count s r s' hok
    · simp only [↓reduceIte, pure_ok_iff] at hok; exact hok.2
  · simp only [hlt, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
termination_by (count.toNat - i.toNat)
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hltN : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

theorem findMktInTrailLoop_pure (cur lpKey rem : UInt64) :
    PureM (Program.findMktInTrailLoop cur lpKey rem) := by
  intro s r s' hok
  unfold Program.findMktInTrailLoop at hok
  by_cases hpos : rem > 0
  · simp only [hpos, ↓reduceDIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨tag, s1, hTag, hok⟩
    rw [rawLoadU8_ok_iff] at hTag; rcases hTag with ⟨_, hs1⟩; subst s1
    by_cases hnd : (tag == ABI.nonDupMarker) = true
    · simp only [hnd, ↓reduceIte] at hok
      rcases bind_pureM_ok (PureM.pubkeyEq _ _) hok with ⟨eqB, _, hok⟩
      cases eqB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hok
        rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨nxt, _, hok⟩
        exact findMktInTrailLoop_pure nxt lpKey (rem - 1) s r s' hok
      · simp only [↓reduceIte, pure_ok_iff] at hok; exact hok.2
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hok
      rcases bind_pureM_ok (PureM.nextCursor _) hok with ⟨nxt, _, hok⟩
      exact findMktInTrailLoop_pure nxt lpKey (rem - 1) s r s' hok
  · simp only [hpos, ↓reduceDIte, pure_ok_iff] at hok; exact hok.2
termination_by rem.toNat
decreasing_by
  all_goals
    have hposN : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hpos
    have h1 : (1 : UInt64).toNat = 1 := rfl
    change (rem - 1).toNat < rem.toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

theorem verifyLegMktFresh_spec (pflData lp freshCtx curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s 24)
    (hok : Program.verifyLegMktFresh pflData lp freshCtx curSlot requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 24 := by
  unfold Program.verifyLegMktFresh at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rcases do_if_val_jp_ok hok with ⟨m1, s1, hM1, hok⟩
  have hs1 : s1 = s := by
    by_cases hna : s.readU64 (freshCtx + 16) > 0
    · simp only [hna, ↓reduceIte] at hM1; exact findMktInArrLoop_pure _ _ _ _ s m1 s1 hM1
    · simp only [hna, ↓reduceIte, pure_ok_iff] at hM1; exact hM1.2
  subst s1
  dsimp only at hok
  have hTail : ∃ mFound,
      (do
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot requireLocked) s = .ok () s' := by
    by_cases hm1 : (m1 != 0) = true
    · simp only [hm1, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hP, hT⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact ⟨mF, hT⟩
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases htc : s.readU64 (freshCtx + 32) > 0
      · simp only [htc, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hTr, hT⟩
        have hs2 : s2 = s := findMktInTrailLoop_pure _ _ _ s mF s2 hTr; subst s2; exact ⟨mF, hT⟩
      · simp only [htc, ↓reduceIte] at hok; rw [bind_ok_iff] at hok; rcases hok with ⟨mF, s2, hP, hT⟩
        rw [pure_ok_iff] at hP; rcases hP with ⟨_, rfl⟩; exact ⟨mF, hT⟩
  rcases hTail with ⟨mFound, hok⟩
  have ⟨_, hok⟩ := bind_require_ok hok
  exact verifyLegFreshAgainstMkt_spec pflData lp mFound _ curSlot requireLocked s s' hSp hok

theorem kernel_checkAllLegsFreshLoop_spec (pflData freshCtx curSlot idx : UInt64)
    (requireLocked : Bool) (s s' : SvmState)
    (hSp : StackRoom s ((MAX_LEGS - idx).toNat * 24))
    (hok : Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx requireLocked s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' ((MAX_LEGS - idx).toNat * 24) := by
  unfold Program.checkAllLegsFreshLoop at hok
  by_cases hge : idx ≥ MAX_LEGS
  · simp only [hge, ↓reduceDIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨AccMemUnchanged.refl s, StackStep.refl s _⟩
  · simp only [hge, ↓reduceDIte] at hok
    have hltN : idx.toNat < 8 := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
    have hSub : (MAX_LEGS - idx).toNat = 8 - idx.toNat := by
      have : MAX_LEGS.toNat = 8 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), this]
    have hAdd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl; rw [this]; exact Nat.mod_eq_of_lt (by omega)
    have hSubNxt : (MAX_LEGS - (idx + 1)).toNat = 8 - (idx.toNat + 1) := by
      have : MAX_LEGS.toNat = 8 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), this, hAdd]
    have hok := bind_loadU8_ok hok
    -- Dispatch single leg check into `∃ s1, AccMemUnchanged s s1 ∧ StackStep s s1 24 ∧ checkAllLegsFreshLoop ... (idx+1) ... s1 = .ok () s'`
    have hOne : ∃ s1, AccMemUnchanged s s1 ∧ StackStep s s1 24 ∧
        Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) requireLocked s1 = .ok () s' := by
      by_cases hAct : (s.readU8 (Program.legPtrAt pflData idx + LegOff.active) != 0) = true
      · simp only [hAct, ↓reduceIte] at hok
        have hok := bind_loadU8_ok hok
        by_cases hSide : (s.readU8 (Program.legPtrAt pflData idx + LegOff.side) != SIDE_FLAT) = true
        · simp only [hSide, ↓reduceIte] at hok
          have hok := bind_loadU64_ok hok
          have ⟨_, hok⟩ := bind_require_ok hok
          have hAfterLock : (do
              if (freshCtx != 0) = true then
                Program.verifyLegMktFresh pflData (Program.legPtrAt pflData idx) freshCtx curSlot requireLocked
              else pure ()
              Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) requireLocked) s = .ok () s' := by
            cases requireLocked
            · simp only [Bool.false_eq_true, ↓reduceIte] at hok; exact hok
            · simp only [↓reduceIte] at hok
              have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
              have ⟨_, hTail⟩ := bind_require_ok hok; exact hTail
          by_cases hFC : (freshCtx != 0) = true
          · simp only [hFC, ↓reduceIte] at hAfterLock
            rw [bind_ok_iff] at hAfterLock; rcases hAfterLock with ⟨_, s1, hVer, hRec⟩
            have ⟨hA1, hS1⟩ := verifyLegMktFresh_spec pflData _ freshCtx curSlot requireLocked s s1 (hSp.mono (by omega)) hVer
            exact ⟨s1, hA1, hS1, hRec⟩
          · simp only [hFC, Bool.false_eq_true, ↓reduceIte] at hAfterLock
            exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 24, hAfterLock⟩
        · simp only [hSide, Bool.false_eq_true, ↓reduceIte] at hok
          exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 24, hok⟩
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at hok
        exact ⟨s, AccMemUnchanged.refl s, StackStep.refl s 24, hok⟩
    rcases hOne with ⟨s1, hA1, hS1, hRec⟩
    have hSp1 : StackRoom s1 ((MAX_LEGS - (idx + 1)).toNat * 24) :=
      (hS1.room_after (need := (MAX_LEGS - (idx + 1)).toNat * 24) (hSp.mono (by omega)))
    have ⟨hA2, hS2⟩ := kernel_checkAllLegsFreshLoop_spec pflData freshCtx curSlot (idx + 1) requireLocked s1 s' hSp1 hRec
    exact ⟨hA1.trans hA2, stackStep_mono (hS1.trans hS2) (by omega)⟩
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have _ : idx.toNat < 8 := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]; omega

/-- U9 Zero-Market-Read Idle Fast Path: when all legs `j ∈ [idx, 8)` are inactive (`active = 0`),
    `checkAllLegsFreshLoop` succeeds with ZERO market reads and `s' = s`! -/
theorem kernel_checkAllLegsFreshLoop_idle_pure (pflData freshCtx curSlot idx : UInt64)
    (requireLocked : Bool) (s : SvmState)
    (hIdle : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      s.readU8 (Program.legPtrAt pflData j + LegOff.active) = 0) :
    Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx requireLocked s = .ok () s := by
  unfold Program.checkAllLegsFreshLoop
  by_cases hge : idx ≥ MAX_LEGS
  · simp only [hge, ↓reduceDIte]; rfl
  · simp only [hge, ↓reduceDIte]
    have hltN : idx.toNat < 8 := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
    have hAct0 : s.readU8 (Program.legPtrAt pflData idx + LegOff.active) = 0 := hIdle idx (Nat.le_refl _) hltN
    have hAdd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl; rw [this]; exact Nat.mod_eq_of_lt (by omega)
    rw [bind_ok_iff]; refine ⟨0, s, ?_, ?_⟩
    · rw [loadU8_ok_iff]; exact ⟨hAct0.symm, rfl⟩
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact kernel_checkAllLegsFreshLoop_idle_pure pflData freshCtx curSlot (idx + 1) requireLocked s
        (fun j hj1 hj2 => hIdle j (by omega) hj2)
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have _ : idx.toNat < 8 := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]; omega

theorem kernel_requirePortfolioIm_spec (pflData freshCtx curSlot : UInt64) (s s' : SvmState)
    (hf : PflPtrValid pflData) (hSp : StackRoom s 192)
    (hok : Program.requirePortfolioIm pflData freshCtx curSlot s = .ok () s') :
    AccMemUnchanged s s' ∧ StackStep s s' 192 ∧
    (s.readU64 (pflData + PflOff.totalIm)).toNat ≤
      (s.readU64 (pflData + PflOff.capital)).toNat + (s.readU64 (pflData + PflOff.totalLockedMm)).toNat := by
  unfold Program.requirePortfolioIm at hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hLoop, hok⟩
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have ⟨hAcc, hSt⟩ := kernel_checkAllLegsFreshLoop_spec pflData freshCtx curSlot 0 true s s1 (by rw [h192]; exact hSp) hLoop
  rw [h192] at hSt
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨totCap, hAdd, hok⟩
  have hok := bind_loadU64_ok hok
  rw [require_ok_iff] at hok; rcases hok with ⟨hGe, hs'⟩; subst s'
  have hEqF : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → s1.readU64 (pflData + o) = s.readU64 (pflData + o) := fun o hf' =>
    hf.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h)
  rw [checkedAdd64_ok_iff] at hAdd
  have hGeN := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
  rw [hAdd.2.2.1, hEqF PflOff.capital (by decide), hEqF PflOff.totalLockedMm (by decide), hEqF PflOff.totalIm (by decide)] at hGeN
  exact ⟨hAcc, hSt, hGeN⟩

/-! ===========================================================================
    SECTION 4: KERNEL SPEC 10
               (`updatePremiumEwma`, `legCloseCapU64`, `tradeCore`, `tradeNettedCore`)
    =========================================================================== -/

theorem log64_spec (a b c d e : UInt64) (s s' : SvmState)
    (hok : log64 a b c d e s = .ok () s') :
    s'.mem = s.mem ∧ s'.stackSp = s.stackSp := by
  unfold log64 sysLog64 at hok; cases hok; exact ⟨rfl, rfl⟩

theorem getClockSlot_step (slotOut : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 41)
    (hok : Program.getClockSlot s = .ok slotOut s') :
    slotOut = s.slot ∧ AccMemUnchanged s s' ∧ StackStep s s' 40 := by
  have ⟨hSl, _, hSp', hAcc, _⟩ :=
    DoStep.do_getSlot_ok (by have := hSp.1; omega) hSp.2 ((prog_getClockSlot_ok_iff_leanSVM ..).mp hok)
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [u64_sub_toNat_noWrap (by have := hSp.1; omega), h40]
  exact ⟨hSl, hAcc, by rw [hSp', hSubNat]; omega, by rw [hSp', hSubNat]; omega⟩

theorem kernel_updatePremiumEwma_spec (mData qty execPrice markP oiRef fee : UInt64)
    (s s' : SvmState) (hm : MktPtrValid mData) (hSp : StackRoom s 24)
    (hok : Program.updatePremiumEwma mData qty execPrice markP oiRef fee s = .ok () s') :
    memEqOutside s'.mem s.mem (MemStackOr (inSpan (mData + MktOff.premiumEwma) 8)) ∧
    StackStep s s' 24 := by
  have hNWP := (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).2.1
  unfold Program.updatePremiumEwma at hok
  rcases ite_sol_cases hok with hRet0 | hok
  · rw [pure_ok_iff] at hRet0; rcases hRet0 with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, StackStep.refl s 24⟩
  · have hok := bind_loadU64_ok hok
    rcases ite_sol_cases hok with hCfg0 | hok
    · rw [pure_ok_iff] at hCfg0; rcases hCfg0 with ⟨_, hs'⟩; subst s'
      exact ⟨memEqOutside_refl _ _, StackStep.refl s 24⟩
    · rw [bind_ok_iff] at hok; rcases hok with ⟨rawSample, s1, hM1, hok⟩
      have ⟨_, _, _, _, hS1, hA1, _, _⟩ := MathSpecs.mulDiv64_full_spec _ POS_SCALE markP rawSample s s1 (hSp.mono (by omega)) hM1
      have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨rawW, s2, hM2, hok⟩
      have hSp1r := hS1.room_after (need := 16) hSp
      have ⟨_, _, _, _, hS2, hA2, _, _⟩ := MathSpecs.mulDiv64_full_spec qty POS_SCALE oiRef rawW s1 s2 (hSp1r.mono (by omega)) hM2
      have hA02 : AccMemUnchanged s s2 := memEqOutside_trans hA2 hA1
      have hS02 := hS1.trans hS2
      rcases ite_sol_cases hok with hW0 | hok
      · rw [pure_ok_iff] at hW0; rcases hW0 with ⟨_, hs'⟩; subst s'
        exact ⟨DoStep.memEqOutside_union_left hA02, stackStep_mono hS02 (by omega)⟩
      · have hok := bind_loadU64_ok hok
        have hSp2r := hS02.room_after (need := 8) hSp
        have hStep3 : ∃ s3 nextB, AccMemUnchanged s2 s3 ∧ StackStep s2 s3 8 ∧
            storeU64 mData MktOff.premiumEwma nextB s3 = .ok () s' := by
          rcases ite_sol_cases hok with hUp | hDn
          · rw [bind_ok_iff] at hUp; rcases hUp with ⟨st, s3, hM3, hUp⟩
            rw [bind_ok_iff] at hUp; rcases hUp with ⟨nb, s3b, hP, hSt⟩
            rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs3b⟩; subst s3b
            have ⟨_, _, _, _, hS3, hA3, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ POS_SCALE st s2 s3 hSp2r hM3
            exact ⟨s3, nb, hA3, hS3, hSt⟩
          · rw [bind_ok_iff] at hDn; rcases hDn with ⟨st, s3, hM3, hDn⟩
            rw [bind_ok_iff] at hDn; rcases hDn with ⟨nb, s3b, hP, hSt⟩
            rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs3b⟩; subst s3b
            have ⟨_, _, _, _, hS3, hA3, _, _⟩ := MathSpecs.mulDiv64_full_spec _ _ POS_SCALE st s2 s3 hSp2r hM3
            exact ⟨s3, nb, hA3, hS3, hSt⟩
        rcases hStep3 with ⟨s3, nextB, hA3, hS3, hSt⟩
        rw [storeU64_ok_iff] at hSt; subst s'
        have hA03 := hA02.trans hA3; have hS03 := hS02.trans hS3
        refine ⟨fun x hx => ?_, hS03⟩
        rw [mem_writeU64_outside_span s3 _ x nextB hNWP (fun h => hx (Or.inr h)),
            hA03 x (fun h => hx (Or.inl h))]

theorem kernel_legCloseCapU64_spec (mData pflData mid : UInt64) (targetSide : UInt8)
    (cap : UInt64) (s s' : SvmState) (hSp : StackRoom s 8)
    (hok : Program.legCloseCapU64 mData pflData mid targetSide s = .ok cap s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 := by
  unfold Program.legCloseCapU64 at hok
  rcases bind_pureM_ok (findLegLoop_pure pflData mid 0) hok with ⟨slot, _, hok⟩
  rcases ite_sol_cases hok with hR | hok
  · rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
  · have hok := bind_loadU8_ok hok
    rcases ite_sol_cases hok with hR | hok
    · rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
    · have hok := bind_loadU64_ok hok
      rcases ite_sol_cases hok with hR | hok
      · rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
      · have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
        rcases ite_sol_cases hok with hR | hok
        · rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
        · rcases ite_sol_cases hok with hR | hok
          · rw [pure_ok_iff] at hR; rcases hR with ⟨_, hs'⟩; subst s'; exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8⟩
          · rw [bind_ok_iff] at hok; rcases hok with ⟨q, s1, hCeil, hRet⟩
            rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
            have ⟨_, _, _, _, _, hSt, hAcc, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ _ q s s1 hSp hCeil
            exact ⟨hAcc, hSt⟩

/-! #### Shared `TradeCore` Footprint, Svm Market Invariants & Composition Algebra -/

/-- Mutable bytes of a `Portfolio`: strictly excludes `magic@0`, `portfolioId@8`, `dex@24..56`,
    `owner@56..88`, and `matcherCtx@112..144`! -/
def PflMutableFootprint (fData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (fData + PflOff.legCount) 1 x ∨
    inSpan (fData + PflOff.totalLockedMm) 8 x ∨
    inSpan (fData + PflOff.capital) 8 x ∨
    inSpan (fData + PflOff.totalMm) 8 x ∨
    inSpan (fData + PflOff.totalIm) 8 x ∨
    inSpan (fData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x

theorem PflMutableFootprint.subset_pfl {fData x : UInt64} (hf : PflPtrValid fData)
    (h : PflMutableFootprint fData x) : inSpan fData PflOff.size x := by
  rcases h with h | h | h | h | h | h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h
  · exact hf.inSpan_sub (by decide) h

theorem legPtrAt_inSpan_legs {fData slotIdx x : UInt64} (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8) (hx : inSpan (Program.legPtrAt fData slotIdx) PflOff.legStride x) :
    inSpan (fData + PflOff.headerSize) (PflOff.size - PflOff.headerSize) x := by
  have hBase := legPtrAt_toNat hf hIdx
  have hHdr : PflOff.headerSize.toNat = 144 := rfl
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hSz : PflOff.size.toNat = 976 := rfl
  have hRem : (PflOff.size - PflOff.headerSize).toNat = 832 := by decide
  have hAdd : (fData + PflOff.headerSize).toNat = fData.toNat + 144 := by
    have := hf.2; rw [u64_add_toNat_noWrap (by omega), hHdr]
  unfold inSpan at hx ⊢; rw [hAdd, hRem]; rw [hBase, hStr] at hx; omega

theorem syncLegFootprint_sub_pflMut {fData slotIdx x : UInt64} (hf : PflPtrValid fData)
    (hIdx : slotIdx.toNat < 8) (h : SyncLegFootprint fData slotIdx x) :
    PflMutableFootprint fData x := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hf hIdx h)))))

/-- Exact write footprint of `tradeCore` / `tradeNettedCore`:
    excludes ALL `DexBirthFrozenOff`, `Dex.vaultBalance`, `Dex.next*Id`,
    ALL `MktBirthFrozenOff`, `Mkt.markPrice`, `Mkt.lastOracleSlot`, `Mkt.kLong/kShort`,
    `Mkt.totalInsShares`, `Mkt.status`, `Mkt.windDownSlot`, `Mkt.resolvedNum/Den`,
    AND both portfolios' `magic`, `portfolioId`, `dex`, `owner`, `matcherCtx`! -/
def TradeCoreFootprint (dData mData fLData fSData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalInsurance) 8 x ∨
    inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.insFronted) 8 x ∨
    inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x ∨
    inSpan (dData + DexOff.totalRewards) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (mData + MktOff.totalPosPnl) 8 x ∨
    inSpan (mData + MktOff.oiLong) 8 x ∨
    inSpan (mData + MktOff.oiShort) 8 x ∨
    inSpan (mData + MktOff.rawBasisLong) 8 x ∨
    inSpan (mData + MktOff.rawBasisShort) 8 x ∨
    inSpan (mData + MktOff.adlLong) 8 x ∨
    inSpan (mData + MktOff.adlShort) 8 x ∨
    inSpan (mData + MktOff.activeLegs) 8 x ∨
    inSpan (mData + MktOff.rewardAccrued) 8 x ∨
    inSpan (mData + MktOff.deficitMode) 1 x ∨
    inSpan (mData + MktOff.lastRampSlot) 8 x ∨
    inSpan (mData + MktOff.premiumEwma) 8 x ∨
    PflMutableFootprint fLData x ∨
    PflMutableFootprint fSData x

theorem TradeCoreFootprint.symm_pfl {dData mData fLData fSData x : UInt64}
    (h : TradeCoreFootprint dData mData fSData fLData x) :
    TradeCoreFootprint dData mData fLData fSData x := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))

/-- Svm-level S1(a) invariant: when `deficitMode == 0`, OI equals rawBasis and ADL = ADL_ONE. -/
def SvmMktNoBankruptcyNoAdl (mData : Ptr) (s : SvmState) : Prop :=
  s.readU8 (mData + MktOff.deficitMode) = 0 →
    s.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧
    s.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
    s.readU64 (mData + MktOff.adlLong) = ADL_ONE ∧
    s.readU64 (mData + MktOff.adlShort) = ADL_ONE

/-- Svm-level ADL pro-rata invariant: `oi ≤ rawBasis`, `adl ≤ ADL_ONE`, and exact 1-ULP upper + lower
    derived-ADL bracket on both Long and Short sides. -/
def SvmMktAdlProRataInv (mData : Ptr) (s : SvmState) : Prop :=
  (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
  (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
  (s.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧
  (s.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat ∧
  (s.readU64 (mData + MktOff.adlLong)).toNat * (s.readU64 (mData + MktOff.rawBasisLong)).toNat ≤
    ADL_ONE.toNat * (s.readU64 (mData + MktOff.oiLong)).toNat ∧
  (s.readU64 (mData + MktOff.adlShort)).toNat * (s.readU64 (mData + MktOff.rawBasisShort)).toNat ≤
    ADL_ONE.toNat * (s.readU64 (mData + MktOff.oiShort)).toNat ∧
  (0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat →
    ADL_ONE.toNat * (s.readU64 (mData + MktOff.oiLong)).toNat <
      ((s.readU64 (mData + MktOff.adlLong)).toNat + 1) * (s.readU64 (mData + MktOff.rawBasisLong)).toNat) ∧
  (0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat →
    ADL_ONE.toNat * (s.readU64 (mData + MktOff.oiShort)).toNat <
      ((s.readU64 (mData + MktOff.adlShort)).toNat + 1) * (s.readU64 (mData + MktOff.rawBasisShort)).toNat)

/-- Composable summary postcondition for `tradeCore` / `tradeNettedCore` sub-steps:
    exact 4-bucket conservation, exact total-NAV fronting conservation (`I + F`, `dI + F`,
    `SvmMktFrontingInv`, and `maxFrontBps = 0 → I' = I ∧ F' = 0 ∧ dI' = dI`), monotone
    `rewardAccrued`/`totalRewards`, S1(a), ADL pro-rata, and P4 value conservation. -/
def TradeCoreCorePost (dData mData fLData fSData : Ptr) (nStack : Nat) (s s' : SvmState) : Prop :=
  memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) ∧
  StackStep s s' nStack ∧
  (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
    (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat =
  (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
    (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat ∧
  ((s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
     (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
   (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
     (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat ∧
   s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) ∧
   (SvmMktFrontingInv mData s → SvmMktFrontingInv mData s') ∧
   (s.readU16 (mData + MktOff.maxFrontBps) = 0 → SvmMktFrontingInv mData s →
     s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
     s'.readU64 (mData + MktOff.insFronted) = 0 ∧
     s'.readU64 (dData + DexOff.totalInsurance) = s.readU64 (dData + DexOff.totalInsurance)) ∧
   (s.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (s'.readU64 (mData + MktOff.rewardAccrued)).toNat ∧
   (s.readU64 (dData + DexOff.totalRewards)).toNat ≤ (s'.readU64 (dData + DexOff.totalRewards)).toNat) ∧
  (s.readU8 (mData + MktOff.deficitMode) = 0 → s'.readU8 (mData + MktOff.deficitMode) = 0) ∧
  SvmMktNoBankruptcyNoAdl mData s' ∧
  SvmMktAdlProRataInv mData s' ∧
  (∃ gain loss haircut : Nat,
    haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat +
      (s'.readU64 (mData + MktOff.insFronted)).toNat + loss =
    (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat +
      (s.readU64 (mData + MktOff.insFronted)).toNat + gain)

theorem TradeCoreCorePost.mono {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s' : SvmState}
    (h : TradeCoreCorePost dData mData fLData fSData n1 s s') (hle : n1 ≤ n2) :
    TradeCoreCorePost dData mData fLData fSData n2 s s' :=
  ⟨h.1, stackStep_mono h.2.1 hle, h.2.2⟩

theorem TradeCoreCorePost.symm_pfl {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (h : TradeCoreCorePost dData mData fSData fLData n s s') :
    TradeCoreCorePost dData mData fLData fSData n s s' :=
  ⟨memEqOutside_weaken h.1 (fun _ hx => hx.elim Or.inl (fun hf => Or.inr hf.symm_pfl)), h.2⟩

theorem TradeCoreCorePost.trans {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s1 s2 : SvmState}
    (h1 : TradeCoreCorePost dData mData fLData fSData n1 s s1)
    (h2 : TradeCoreCorePost dData mData fLData fSData n2 s1 s2) :
    TradeCoreCorePost dData mData fLData fSData (n1 + n2) s s2 := by
  rcases h1 with ⟨m1, st1, b1, ⟨nav1, dnav1, max1, fr1, _, mf1, df1⟩, d01, _, _, g1, l1, hc1, p41⟩
  rcases h2 with ⟨m2, st2, b2, ⟨nav2, dnav2, max2, fr2, _, mf2, df2⟩, d02, nb2, adl2, g2, l2, hc2, p42⟩
  have hNav : (s2.readU64 (mData + MktOff.insurance)).toNat + (s2.readU64 (mData + MktOff.insFronted)).toNat =
      (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := nav2.trans nav1
  have hDNav : (s2.readU64 (dData + DexOff.totalInsurance)).toNat + (s2.readU64 (mData + MktOff.insFronted)).toNat =
      (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := dnav2.trans dnav1
  have hMax := max2.trans max1
  have hFr : SvmMktFrontingInv mData s → SvmMktFrontingInv mData s2 := fun h => fr2 (fr1 h)
  exact ⟨fun x hx => by rw [m2 x hx, m1 x hx], st1.trans st2, by omega,
    ⟨hNav, hDNav, hMax, hFr, fronting_zero_preserves_ins hNav hDNav hMax hFr,
     Nat.le_trans mf1 mf2, Nat.le_trans df1 df2⟩,
    fun h0 => d02 (d01 h0), nb2, adl2, ⟨g1 + g2, l1 + l2, hc1 + hc2, by omega⟩⟩

theorem TradeCoreCorePost.refl {dData mData fLData fSData : Ptr} (n : Nat) (s : SvmState)
    (hNb : SvmMktNoBankruptcyNoAdl mData s) (hAdl : SvmMktAdlProRataInv mData s) :
    TradeCoreCorePost dData mData fLData fSData n s s :=
  ⟨memEqOutside_refl _ _, StackStep.refl s n, rfl,
    ⟨rfl, rfl, rfl, id, fronting_zero_preserves_ins rfl rfl rfl id, Nat.le_refl _, Nat.le_refl _⟩,
    fun h => h, hNb, hAdl, ⟨0, 0, 0, by omega⟩⟩

theorem TradeCoreCorePost.of_pflOnly {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hNb : SvmMktNoBankruptcyNoAdl mData s) (hAdl : SvmMktAdlProRataInv mData s)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (fun x => PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x)))
    (hSt : StackStep s s' n) :
    TradeCoreCorePost dData mData fLData fSData n s s' := by
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 (off := o) hf' hMem fun x hx hr => by
      rcases hr with h | h
      · exact not_inSpan_of_spansDisjoint hDFL (h.subset_pfl hfL) (hd.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hDFS (h.subset_pfl hfS) (hd.inSpan_sub hf' hx)
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 (off := o) hf' hMem fun x hx hr => by
      rcases hr with h | h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub hf' hx)
  have hEqMax : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    hm.memEqOutside_readU16 (by decide) hMem fun x hx hr => by
      rcases hr with h | h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hx)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hx)
  have hEqDef : s'.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
    have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hm.memEqOutside_readU8 (by decide) hMem fun hr => by
      rcases hr with h | h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hInM)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hInM)
  have hMktPres : SvmMktNoBankruptcyNoAdl mData s' ∧ SvmMktAdlProRataInv mData s' := by
    unfold SvmMktNoBankruptcyNoAdl at hNb ⊢
    unfold SvmMktAdlProRataInv at hAdl ⊢
    rw [hEqDef, hEqM MktOff.oiLong (by decide), hEqM MktOff.oiShort (by decide),
        hEqM MktOff.rawBasisLong (by decide), hEqM MktOff.rawBasisShort (by decide),
        hEqM MktOff.adlLong (by decide), hEqM MktOff.adlShort (by decide)]
    exact ⟨hNb, hAdl⟩
  have hNav : (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
      (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := by
    rw [hEqM MktOff.insurance (by decide), hEqM MktOff.insFronted (by decide)]
  have hDNav : (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
      (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := by
    rw [hEqD DexOff.totalInsurance (by decide), hEqM MktOff.insFronted (by decide)]
  have hFr := svmMktFrontingInv_of_fields_eq hEqMax (hEqM MktOff.insurance (by decide)) (hEqM MktOff.insFronted (by decide))
  refine ⟨memEqOutside_weaken hMem (fun _ h => h.elim Or.inl fun h => Or.inr (Or.inr (Or.inr (Or.inr (h.elim
      (fun hl => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))))))))))))
      (fun hs => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs)))))))))))))))))))))),
    hSt, by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide), hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
    ⟨hNav, hDNav, hEqMax, hFr, fronting_zero_preserves_ins hNav hDNav hEqMax hFr,
     by rw [hEqM MktOff.rewardAccrued (by decide)]; exact Nat.le_refl _,
     by rw [hEqD DexOff.totalRewards (by decide)]; exact Nat.le_refl _⟩,
    fun h0 => by rw [hEqDef]; exact h0,
    hMktPres.1, hMktPres.2, ⟨0, 0, 0, by rw [hEqM MktOff.totalPosPnl (by decide), hEqM MktOff.realizedPool (by decide), hEqM MktOff.insFronted (by decide)]; omega⟩⟩

theorem TradeCoreCorePost.of_accMem {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hNb : SvmMktNoBankruptcyNoAdl mData s) (hAdl : SvmMktAdlProRataInv mData s)
    (hAcc : AccMemUnchanged s s') (hSt : StackStep s s' n) :
    TradeCoreCorePost dData mData fLData fSData n s s' :=
  TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hNb hAdl
    (DoStep.memEqOutside_union_left hAcc) hSt

theorem TradeCoreFootprint.preserves_mkt_readU64 {dData mData fLData fSData o : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hFit : o.toNat + 8 ≤ MktOff.size.toNat)
    (hDisj :
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.deficitMode, size := 1 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.lastRampSlot, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.premiumEwma, size := 8 } = true)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData))) :
    s'.readU64 (mData + o) = s.readU64 (mData + o) := by
  rcases hDisj with ⟨di, df, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13⟩
  exact hm.memEqOutside_readU64 (off := o) hFit hMem fun x hx hr => by
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact spanValid_disj_other_acct hm hd hFit (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hm hFit (by decide) di hx h
    · exact spanValid_field_disj hm hFit (by decide) df hx h
    · exact spanValid_disj_other_acct hm hd hFit (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_disj_other_acct hm hd hFit (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_disj_other_acct hm hd hFit (by decide) (spansDisjoint_symm hDM) hx h
    · exact spanValid_field_disj hm hFit (by decide) d1 hx h
    · exact spanValid_field_disj hm hFit (by decide) d2 hx h
    · exact spanValid_field_disj hm hFit (by decide) d3 hx h
    · exact spanValid_field_disj hm hFit (by decide) d4 hx h
    · exact spanValid_field_disj hm hFit (by decide) d5 hx h
    · exact spanValid_field_disj hm hFit (by decide) d6 hx h
    · exact spanValid_field_disj hm hFit (by decide) d7 hx h
    · exact spanValid_field_disj hm hFit (by decide) d8 hx h
    · exact spanValid_field_disj hm hFit (by decide) d9 hx h
    · exact spanValid_field_disj hm hFit (by decide) d10 hx h
    · exact spanValid_field_disj hm hFit (by decide) d11 hx h
    · exact spanValid_field_disj hm hFit (by decide) d12 hx h
    · exact spanValid_field_disj hm hFit (by decide) d13 hx h
    · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub hFit hx)
    · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub hFit hx)

/-- Lift `settleAndRefreshLeg` (with `allowBankrupt = false`) on `fLData` directly into `TradeCoreCorePost`! -/
private theorem tradeCorePost_of_settleL (dData mData fLData fSData slotIdx curSlot sf : UInt64)
    (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData)
    (hIdx : slotIdx.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hSp : StackRoom s 56)
    (hNb : SvmMktNoBankruptcyNoAdl mData s) (hAdl : SvmMktAdlProRataInv mData s)
    (hDefSafe : s.readU8 (mData + MktOff.deficitMode) = 0 ∨
      0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
      0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat)
    (hok : Program.settleAndRefreshLeg dData mData fLData slotIdx curSlot false false s = .ok sf s') :
    TradeCoreCorePost dData mData fLData fSData 56 s s' ∧
    s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) ∧
    s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) ∧
    s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧
    s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
    s'.readU64 (mData + MktOff.adlLong) = s.readU64 (mData + MktOff.adlLong) ∧
    s'.readU64 (mData + MktOff.adlShort) = s.readU64 (mData + MktOff.adlShort) ∧
    (s.readU8 (mData + MktOff.deficitMode) ≠ 0 →
      (0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
      s'.readU8 (mData + MktOff.deficitMode) ≠ 0) := by
  have hS := kernel_settleAndRefreshLeg_spec dData mData fLData slotIdx curSlot sf false false s s'
    hd hm hfL hIdx hDM hDFL hMFL hSp hok
  rcases hS with ⟨hM, hSt, h4b, ⟨hNav, hDNav, hFr, hMax0⟩, _, _, _, hAb, hDef0, hDefNe, gain, hc, _, hP4⟩
  have hSf0 : sf = 0 := hAb rfl
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalInsurance, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalResidual, size := 8 } = true →
      s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' di d1 d2 =>
    hd.memEqOutside_readU64 (off := o) hf' hM fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | h
      · exact spanValid_field_disj hd hf' (by decide) di hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_field_disj hd hf' (by decide) d1 hx h
      · exact spanValid_field_disj hd hf' (by decide) d2 hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact not_inSpan_of_spansDisjoint hDFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hd.inSpan_sub hf' hx)
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.deficitMode, size := 1 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.lastRampSlot, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' di df d1 d2 d3 d4 =>
    hm.memEqOutside_readU64 (off := o) hf' hM fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) di hx h
      · exact spanValid_field_disj hm hf' (by decide) df hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hm.inSpan_sub hf' hx)
  have hEqMax : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    hm.memEqOutside_readU16 (by decide) hM fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hm.inSpan_sub (by decide) hx)
  have hOiL := hEqM MktOff.oiLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hOiS := hEqM MktOff.oiShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRawL := hEqM MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRawS := hEqM MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAdlL := hEqM MktOff.adlLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAdlS := hEqM MktOff.adlShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRew := hEqM MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hDF := hEqD DexOff.totalRewards (by decide) (by decide) (by decide) (by decide)
  have hNb' : SvmMktNoBankruptcyNoAdl mData s' := fun hD0' => by
    have hD0 : s.readU8 (mData + MktOff.deficitMode) = 0 := by
      rcases hDefSafe with h0 | hOpen
      · exact h0
      · exact Classical.byContradiction fun hne => hDefNe hOpen hne hD0'
    rw [hOiL, hOiS, hRawL, hRawS, hAdlL, hAdlS]; exact hNb hD0
  have hAdl' : SvmMktAdlProRataInv mData s' := by
    unfold SvmMktAdlProRataInv at hAdl ⊢
    rw [hOiL, hOiS, hRawL, hRawS, hAdlL, hAdlS]; exact hAdl
  have hMemTC : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) :=
    memEqOutside_weaken hM fun _ hx => hx.elim Or.inl fun hr => Or.inr (by
      rcases hr with h | h | h | h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdx h)))))))))))))))))))))
  refine ⟨⟨hMemTC, hSt, by rw [hDF]; omega,
    ⟨hNav, hDNav, hEqMax, hFr, hMax0, by rw [hRew]; exact Nat.le_refl _, by rw [hDF]; exact Nat.le_refl _⟩, hDef0 hSf0, hNb', hAdl',
    ⟨gain, _, hc, by rw [hSf0] at hP4; rw [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hP4; exact hP4⟩⟩,
    hOiL, hOiS, hRawL, hRawS, hAdlL, hAdlS, fun hne ho => hDefNe ho hne⟩

/-- Helper: fee debit (`cL/cS` optional) + `creditTradeFee` (100% to rewards) + `updatePremiumEwma`
    preserves `TradeCoreCorePost` (untouched `insurance`/`totalInsurance`, monotone rewards)! -/
private theorem tradeCorePost_of_feeBlock (dData mData fLData fSData qty execPrice markP oiRef fee : UInt64)
    (debitBoth : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hSp : StackRoom s 32)
    (hNb : SvmMktNoBankruptcyNoAdl mData s) (hAdl : SvmMktAdlProRataInv mData s)
    (hok : (if debitBoth then do
        let cL ← loadU64 fLData PflOff.capital
        let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (cL ≥ fee && cS ≥ fee) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee)
        storeU64 fSData PflOff.capital (cS - fee)
        Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
        Program.updatePremiumEwma mData qty execPrice markP oiRef fee
      else do
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (cBuy ≥ fee) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
        Program.updatePremiumEwma mData qty execPrice markP oiRef fee) s = .ok () s') :
    TradeCoreCorePost dData mData fLData fSData 32 s s' := by
  have hSplit : ∃ s1 totalFee,
      memEqOutside s1.mem s.mem (MemStackOr (fun x => PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x)) ∧
      s1.stackSp = s.stackSp ∧
      (Program.creditTradeFee dData mData totalFee >>= fun _ =>
        Program.updatePremiumEwma mData qty execPrice markP oiRef fee) s1 = .ok () s' := by
    have hNWL := (hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
    have hNWS := (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
    cases debitBoth
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok
      have hok := bind_loadU64_ok hok; have ⟨_, hok⟩ := bind_require_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hSt, hTail⟩; rw [storeU64_ok_iff] at hSt; subst s1
      exact ⟨_, fee, fun x hx => mem_writeU64_outside_span s _ x _ hNWS (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))), rfl, hTail⟩
    · simp only [↓reduceIte] at hok
      have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
      have ⟨_, hok⟩ := bind_require_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, sa, hSt1, hok⟩; rw [storeU64_ok_iff] at hSt1; subst sa
      rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hSt2, hok⟩; rw [storeU64_ok_iff] at hSt2; subst s1
      rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hok with ⟨totF, _, hTail⟩
      refine ⟨(s.writeU64 (fLData + PflOff.capital) (s.readU64 (fLData + PflOff.capital) - fee)).writeU64
          (fSData + PflOff.capital) (s.readU64 (fSData + PflOff.capital) - fee), totF, fun x hx => ?_, rfl, hTail⟩
      rw [mem_writeU64_outside_span _ _ x _ hNWS (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          mem_writeU64_outside_span s _ x _ hNWL (fun h => hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))))]
  rcases hSplit with ⟨s1, totalFee, hM01, hSp01, hTail⟩
  have hP01 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hNb hAdl hM01
    (by unfold StackStep; rw [hSp01]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s s1 0)
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s2, hCred, hEwma⟩
  have ⟨hM12, hSp12, _, hDI12, hDF12, hMI12, hMF12, h3b⟩ :=
    kernel_creditTradeFee_spec dData mData totalFee s1 s2 hd hm hDM hCred
  have hSp2 : StackRoom s2 24 := by
    have h1 : StackRoom s1 24 := by unfold StackRoom at hSp ⊢; rw [hSp01]; exact ⟨by omega, hSp.2⟩
    unfold StackRoom at h1 ⊢; rw [hSp12]; exact h1
  have ⟨hM23, hSt23⟩ := kernel_updatePremiumEwma_spec mData qty execPrice markP oiRef fee s2 s' hm hSp2 hEwma
  have hSt13 : StackStep s1 s' 32 := by
    have hSt12 : StackStep s1 s2 8 := by unfold StackStep; rw [hSp12]; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
    exact hSt12.trans hSt23
  have hEqR12 : s2.readU64 (dData + DexOff.totalResidual) = s1.readU64 (dData + DexOff.totalResidual) :=
    DoStep.readU64_eq_of_mem_eq_outside (hd.off_noWrap (off := DexOff.totalResidual) (w := 8) (by decide) (by decide)).2.1 hM12 fun x hx hr => by
      rcases hr with h | h | h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
  have hEqD23 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s'.readU64 (dData + o) = s2.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 (off := o) hf' hM23 fun x hx hr => spanValid_disj_other_acct hd hm hf' (by decide) hDM hx hr
  have hEqM12 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      s2.readU64 (mData + o) = s1.readU64 (mData + o) := fun o hf' d1 =>
    DoStep.readU64_eq_of_mem_eq_outside (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 hM12 fun x hx hr => by
      rcases hr with h | h | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
  have hEqM23 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.premiumEwma, size := 8 } = true →
      s'.readU64 (mData + o) = s2.readU64 (mData + o) := fun o hf' d1 =>
    hm.memEqOutside_readU64 (off := o) hf' hM23 fun x hx hr => spanValid_field_disj hm hf' (by decide) d1 hx hr
  have hEqDef13 : s'.readU8 (mData + MktOff.deficitMode) = s1.readU8 (mData + MktOff.deficitMode) := by
    have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    rw [hm.memEqOutside_readU8 (by decide) hM23 (fun hr => spanValid_field_disj hm (by decide) (by decide) (by decide) hInM hr),
        DoStep.readU8_eq_of_mem_eq_outside hM12 fun hr => by
          rcases hr with h | h | h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInM h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInM h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h]
  have hM13 : memEqOutside s'.mem s1.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx => by
    rw [hM23 x (fun h => hx (h.elim Or.inl (fun hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))))))))))),
        hM12 x (fun hr => hx (Or.inr (Or.inr (Or.inr (Or.inr (by
          rcases hr with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))) ))))))]
  have hEqMax13 : s'.readU16 (mData + MktOff.maxFrontBps) = s1.readU16 (mData + MktOff.maxFrontBps) := by
    rw [hm.memEqOutside_readU16 (by decide) hM23 (fun x hx hr => spanValid_field_disj hm (by decide) (by decide) (by decide) hx hr),
        DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hM12 fun x hx hr => by
          rcases hr with h | h | h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h]
  have hP13 : TradeCoreCorePost dData mData fLData fSData 32 s1 s' := by
    have hNb1 := hP01.2.2.2.2.2.1; have hAdl1 := hP01.2.2.2.2.2.2.1
    have hMI13 : s'.readU64 (mData + MktOff.insurance) = s1.readU64 (mData + MktOff.insurance) :=
      (hEqM23 MktOff.insurance (by decide) (by decide)).trans hMI12
    have hMF13 : s'.readU64 (mData + MktOff.insFronted) = s1.readU64 (mData + MktOff.insFronted) :=
      (hEqM23 MktOff.insFronted (by decide) (by decide)).trans (hEqM12 MktOff.insFronted (by decide) (by decide))
    have hDI13 : s'.readU64 (dData + DexOff.totalInsurance) = s1.readU64 (dData + DexOff.totalInsurance) :=
      (hEqD23 DexOff.totalInsurance (by decide)).trans hDI12
    have hNav13 : (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
        (s1.readU64 (mData + MktOff.insurance)).toNat + (s1.readU64 (mData + MktOff.insFronted)).toNat := by
      rw [hMI13, hMF13]
    have hDNav13 : (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
        (s1.readU64 (dData + DexOff.totalInsurance)).toNat + (s1.readU64 (mData + MktOff.insFronted)).toNat := by
      rw [hDI13, hMF13]
    have hFr13 := svmMktFrontingInv_of_fields_eq hEqMax13 hMI13 hMF13
    refine ⟨hM13, hSt13,
      by rw [hEqD23 DexOff.totalCapital (by decide), hEqD23 DexOff.totalInsurance (by decide),
             hEqD23 DexOff.totalResidual (by decide), hEqD23 DexOff.totalRewards (by decide), hEqR12]; omega,
      ⟨hNav13, hDNav13, hEqMax13, hFr13, fronting_zero_preserves_ins hNav13 hDNav13 hEqMax13 hFr13,
       by rw [hEqM23 MktOff.rewardAccrued (by decide) (by decide), hMF12]; omega,
       by rw [hEqD23 DexOff.totalRewards (by decide), hDF12]; omega⟩,
      fun h0 => by rw [hEqDef13]; exact h0,
      fun h0 => by
        rw [hEqDef13] at h0
        rw [hEqM23 MktOff.oiLong (by decide) (by decide), hEqM12 MktOff.oiLong (by decide) (by decide),
            hEqM23 MktOff.oiShort (by decide) (by decide), hEqM12 MktOff.oiShort (by decide) (by decide),
            hEqM23 MktOff.rawBasisLong (by decide) (by decide), hEqM12 MktOff.rawBasisLong (by decide) (by decide),
            hEqM23 MktOff.rawBasisShort (by decide) (by decide), hEqM12 MktOff.rawBasisShort (by decide) (by decide),
            hEqM23 MktOff.adlLong (by decide) (by decide), hEqM12 MktOff.adlLong (by decide) (by decide),
            hEqM23 MktOff.adlShort (by decide) (by decide), hEqM12 MktOff.adlShort (by decide) (by decide)]
        exact hNb1 h0,
      by unfold SvmMktAdlProRataInv at hAdl1 ⊢
         rw [hEqM23 MktOff.oiLong (by decide) (by decide), hEqM12 MktOff.oiLong (by decide) (by decide),
             hEqM23 MktOff.oiShort (by decide) (by decide), hEqM12 MktOff.oiShort (by decide) (by decide),
             hEqM23 MktOff.rawBasisLong (by decide) (by decide), hEqM12 MktOff.rawBasisLong (by decide) (by decide),
             hEqM23 MktOff.rawBasisShort (by decide) (by decide), hEqM12 MktOff.rawBasisShort (by decide) (by decide),
             hEqM23 MktOff.adlLong (by decide) (by decide), hEqM12 MktOff.adlLong (by decide) (by decide),
             hEqM23 MktOff.adlShort (by decide) (by decide), hEqM12 MktOff.adlShort (by decide) (by decide)]
         exact hAdl1,
      ⟨0, 0, 0, by
        rw [hEqM23 MktOff.totalPosPnl (by decide) (by decide), hEqM12 MktOff.totalPosPnl (by decide) (by decide),
            hEqM23 MktOff.realizedPool (by decide) (by decide), hEqM12 MktOff.realizedPool (by decide) (by decide), hMF13]; omega⟩⟩
  exact (hP01.trans hP13).mono (by omega)

/-- Helper: storing `(oiL', oiS', rL', rS', adlL', adlS')` (plus optional `activeLegs` & leg fields)
    establishes `TradeCoreCorePost` whenever `oiL' ≤ rL'`, `oiS' ≤ rS'`, `adlL' = deriveAdl oiL' rL'`,
    `adlS' = deriveAdl oiS' rS'`, and `(deficitMode = 0 → oiL' = rL' ∧ oiS' = rS')`! -/
private theorem tradeCorePost_of_oiAdlStores
    (dData mData fLData fSData oiL' oiS' rL' rS' adlL' adlS' : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hSpEq : s'.stackSp = s.stackSp)
    (hMem : memEqOutside s'.mem s.mem (fun x =>
      inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
      inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
      inSpan (mData + MktOff.activeLegs) 8 x ∨
      PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x))
    (hR_oiL : s'.readU64 (mData + MktOff.oiLong) = oiL')
    (hR_oiS : s'.readU64 (mData + MktOff.oiShort) = oiS')
    (hR_rL  : s'.readU64 (mData + MktOff.rawBasisLong) = rL')
    (hR_rS  : s'.readU64 (mData + MktOff.rawBasisShort) = rS')
    (hR_aL  : s'.readU64 (mData + MktOff.adlLong) = adlL')
    (hR_aS  : s'.readU64 (mData + MktOff.adlShort) = adlS')
    (hLeL : oiL'.toNat ≤ rL'.toNat) (hLeS : oiS'.toNat ≤ rS'.toNat)
    (hDerL : adlL'.toNat = deriveAdlNat oiL'.toNat rL'.toNat)
    (hDerS : adlS'.toNat = deriveAdlNat oiS'.toNat rS'.toNat)
    (hDefEq : s.readU8 (mData + MktOff.deficitMode) = 0 → oiL' = rL' ∧ oiS' = rS') :
    TradeCoreCorePost dData mData fLData fSData 0 s s' := by
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
    readU64_eq_of_memEqRange (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 fun x hx =>
      hMem x (by
        rintro (h | h | h | h | h | h | h | h | h)
        · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        · exact not_inSpan_of_spansDisjoint hDFL (h.subset_pfl hfL) (hd.inSpan_sub hf' hx)
        · exact not_inSpan_of_spansDisjoint hDFS (h.subset_pfl hfS) (hd.inSpan_sub hf' hx))
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 d7 =>
    readU64_eq_of_memEqRange (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 fun x hx =>
      hMem x (by
        rintro (h | h | h | h | h | h | h | h | h)
        · exact spanValid_field_disj hm hf' (by decide) d1 hx h
        · exact spanValid_field_disj hm hf' (by decide) d2 hx h
        · exact spanValid_field_disj hm hf' (by decide) d3 hx h
        · exact spanValid_field_disj hm hf' (by decide) d4 hx h
        · exact spanValid_field_disj hm hf' (by decide) d5 hx h
        · exact spanValid_field_disj hm hf' (by decide) d6 hx h
        · exact spanValid_field_disj hm hf' (by decide) d7 hx h
        · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub hf' hx)
        · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub hf' hx))
  have hEqDef : s'.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
    have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    exact hMem _ (by
      rintro (h | h | h | h | h | h | h | h | h)
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hInM)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hInM))
  have hEqMax : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) :=
    DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMem fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hx)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hx)
  have hMI := hEqM MktOff.insurance (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMF := hEqM MktOff.insFronted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hDI := hEqD DexOff.totalInsurance (by decide)
  have hNav : (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
      (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := by rw [hMI, hMF]
  have hDNav : (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
      (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := by rw [hDI, hMF]
  have hFr := svmMktFrontingInv_of_fields_eq hEqMax hMI hMF
  have hMemTC : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) :=
    memEqOutside_weaken hMem fun _ hr => Or.inr (Or.inr (Or.inr (Or.inr (by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))))))))
  refine ⟨hMemTC, by unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
           hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
    ⟨hNav, hDNav, hEqMax, hFr, fronting_zero_preserves_ins hNav hDNav hEqMax hFr,
     by rw [hEqM MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact Nat.le_refl _,
     by rw [hEqD DexOff.totalRewards (by decide)]; exact Nat.le_refl _⟩,
    fun h0 => by rw [hEqDef]; exact h0,
    fun h0 => by
      rw [hEqDef] at h0
      have ⟨hEL, hES⟩ := hDefEq h0
      have hAL1 : adlL' = ADL_ONE := UInt64.toNat_inj.mp (by rw [hDerL, hEL]; unfold deriveAdlNat; simp)
      have hAS1 : adlS' = ADL_ONE := UInt64.toNat_inj.mp (by rw [hDerS, hES]; unfold deriveAdlNat; simp)
      rw [hR_oiL, hR_oiS, hR_rL, hR_rS, hR_aL, hR_aS]; exact ⟨hEL, hES, hAL1, hAS1⟩,
    by unfold SvmMktAdlProRataInv
       rw [hR_oiL, hR_oiS, hR_rL, hR_rS, hR_aL, hR_aS, hDerL, hDerS]
       exact ⟨hLeL, hLeS, deriveAdlNat_le_adlOne _ _, deriveAdlNat_le_adlOne _ _,
              deriveAdlNat_mul_le _ _ hLeL, deriveAdlNat_mul_le _ _ hLeS,
              fun hPos => deriveAdlNat_lt_succ hPos hLeL,
              fun hPos => deriveAdlNat_lt_succ hPos hLeS⟩,
    ⟨0, 0, 0, by
      rw [hEqM MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hEqM MktOff.realizedPool (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMF]; omega⟩⟩

private theorem writeU64_stackSp (s : SvmState) (p v : UInt64) : (s.writeU64 p v).stackSp = s.stackSp := rfl
private theorem writeU8_stackSp (s : SvmState) (p : UInt64) (v : UInt8) : (s.writeU8 p v).stackSp = s.stackSp := rfl

theorem kernel_tradeCore_core_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 720)
    (hNb : SvmMktNoBankruptcyNoAdl mData s)
    (hAdl : SvmMktAdlProRataInv mData s)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCoreCorePost dData mData fLData fSData 720 s s' := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s sClk (hSp.mono (by omega)) hClk
  have hPClk := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hNb hAdl hAccClk hStClk
  have hSpClk : StackRoom sClk 680 := hStClk.room_after (need := 680) hSp
  have hok := bind_loadU64_ok hok
  -- Abstract trailing `log64` (preserves `mem` and `stackSp` identically!)
  have hTailLog : ∀ (sBody : SvmState),
      TradeCoreCorePost dData mData fLData fSData 680 sClk sBody →
      (do
        let __do_lift ← loadU64 mData MktOff.markPrice
        log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
          (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) sBody = .ok () s' →
      TradeCoreCorePost dData mData fLData fSData 720 s s' := fun sBody hPB hLog => by
    have hLog := bind_loadU64_ok hLog
    have ⟨hMemL, hSpL⟩ := log64_spec _ _ _ _ _ sBody s' hLog
    have hPL : TradeCoreCorePost dData mData fLData fSData 0 sBody s' :=
      TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hPB.2.2.2.2.2.1 hPB.2.2.2.2.2.2.1
        (fun x _ => by rw [hMemL]) (by unfold StackStep; rw [hSpL]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
    exact ((hPClk.trans hPB).trans hPL).mono (by omega)
  let mktKeyPtr := s.readU64 (argsPtr + 0)
  let mode := s.readU8 (argsPtr + 8)
  let allowWideClose := s.readU8 (argsPtr + 9)
  let qty := s.readU64 (argsPtr + 16)
  let execPrice := s.readU64 (argsPtr + 24)
  let freshCtx := s.readU64 (argsPtr + 32)
  let mid := sClk.readU64 (mData + MktOff.marketId)
  -- Mode 0 / Mode 1 / Mode 2-3 dispatch via `ite_sol_cases`
  rcases ite_sol_cases hok with hMode0 | hNot0
  · -- ===== MODE 0: Open / Increase bilateral trade =====
    have ⟨_, hMode0⟩ := bind_require_ok hMode0
    have hMode0 := bind_loadU8_ok hMode0
    have ⟨hDef0B, hMode0⟩ := bind_require_ok hMode0
    have hDef0 : sClk.readU8 (mData + MktOff.deficitMode) = 0 := beq_iff_eq.mp hDef0B
    rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hMode0 with ⟨_, _, hMode0⟩
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotL, s1, hFL, hMode0⟩
    have ⟨hIdxL, hSp1, hM1⟩ := findOrAllocLegSlot_spec fLData mktKeyPtr mid slotL sClk s1 hfL hFL
    have hP1 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hPClk.2.2.2.2.2.1 hPClk.2.2.2.2.2.2.1
      (memEqOutside_weaken hM1 fun _ hr => Or.inr (Or.inl (hr.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxL h)))))))))
      (by unfold StackStep; rw [hSp1]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep sClk s1 0)
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotS, s2, hFS, hMode0⟩
    have ⟨hIdxS, hSp2, hM2⟩ := findOrAllocLegSlot_spec fSData mktKeyPtr mid slotS s1 s2 hfS hFS
    have hP2 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP1.2.2.2.2.2.1 hP1.2.2.2.2.2.2.1
      (memEqOutside_weaken hM2 fun _ hr => Or.inr (Or.inr (hr.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxS h)))))))))
      (by unfold StackStep; rw [hSp2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s1 s2 0)
    have hP02 := hP1.trans hP2
    have hMode0 := bind_loadU8_ok hMode0; have hMode0 := bind_loadU8_ok hMode0
    have ⟨_, hMode0⟩ := bind_require_ok hMode0; have ⟨_, hMode0⟩ := bind_require_ok hMode0
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨sfL, s3, hSetL, hMode0⟩
    have hSp2r : StackRoom s2 680 := hP02.2.1.room_after (need := 680) hSpClk
    have hDef2 : s2.readU8 (mData + MktOff.deficitMode) = 0 := hP02.2.2.2.2.1 hDef0
    have hSL := tradeCorePost_of_settleL dData mData fLData fSData slotL curSlot sfL s2 s3
      hd hm hfL hIdxL hDM hDFL hMFL (hSp2r.mono (by omega)) hP02.2.2.2.2.2.1 hP02.2.2.2.2.2.2.1 (Or.inl hDef2) hSetL
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨sfS, s4, hSetS, hMode0⟩
    have hSp3r : StackRoom s3 624 := hSL.1.2.1.room_after (need := 624) hSp2r
    have hDef3 : s3.readU8 (mData + MktOff.deficitMode) = 0 := hSL.1.2.2.2.2.1 hDef2
    have hSS := tradeCorePost_of_settleL dData mData fSData fLData slotS curSlot sfS s3 s4
      hd hm hfS hIdxS hDM hDFS hMFS (hSp3r.mono (by omega)) hSL.1.2.2.2.2.2.1 hSL.1.2.2.2.2.2.2.1 (Or.inl hDef3) hSetS
    have hP04 := (hP02.trans hSL.1).trans hSS.1.symm_pfl
    have hSp4r : StackRoom s4 568 := hSS.1.2.1.room_after (need := 568) hSp3r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s5, hSpr, hMode0⟩
    have ⟨hMSpr, hStSpr, _, _⟩ := kernel_applyExecSpread_spec mData fLData fSData qty execPrice true s4 s5 hfL hfS hLS (hSp4r.mono (by omega)) hSpr
    have hP45 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP04.2.2.2.2.2.1 hP04.2.2.2.2.2.2.1
      (memEqOutside_weaken hMSpr fun _ h => h.elim Or.inl (fun hp => Or.inr (hp.elim
        (fun hl => Or.inl (Or.inr (Or.inr (Or.inl hl)))) (fun hs => Or.inr (Or.inr (Or.inr (Or.inl hs))))))) hStSpr
    have hP05 := hP04.trans hP45
    have hSp5r : StackRoom s5 552 := hStSpr.room_after (need := 552) hSp4r
    have hDef5 : s5.readU8 (mData + MktOff.deficitMode) = 0 := hP05.2.2.2.2.1 hDef0
    have hNb5 := hP05.2.2.2.2.2.1 hDef5
    have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
    have hMode0 := bind_loadU64_ok hMode0; have hMode0 := bind_loadU64_ok hMode0
    have hMode0 := bind_loadU64_ok hMode0
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiL', hAddOiL, hMode0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨oiS', hAddOiS, hMode0⟩
    have ⟨_, hMode0⟩ := bind_require_ok hMode0
    have hMode0 := bind_loadU64_ok hMode0
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨openNot, s6, hON, hMode0⟩
    have ⟨_, _, hSp6, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ POS_SCALE openNot s5 s6 (hSp5r.mono (by omega)).1 hON
    have hP56 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP05.2.2.2.2.2.1 hP05.2.2.2.2.2.2.1
      (WritesWithin.mulDiv64Ceil_stack_frame _ _ POS_SCALE openNot s5 s6 (hSp5r.mono (by omega)).1 hSp5r.2 hON)
      (StackStep.of_mulDiv (hSp5r.mono (by omega)) hSp6)
    have ⟨_, hMode0⟩ := bind_require_ok hMode0
    have hSp6r : StackRoom s6 544 := hP56.2.1.room_after (need := 544) hSp5r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddL, s7, hRAL, hMode0⟩
    have ⟨hA7, hSt7, hRALEq, _⟩ := postAdlRawAddU64_spec qty _ _ rawAddL s6 s7 (hSp6r.mono (by omega)) hRAL
    have hP67 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP56.2.2.2.2.2.1 hP56.2.2.2.2.2.2.1 hA7 hSt7
    have hSp7r : StackRoom s7 536 := hSt7.room_after (need := 536) hSp6r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddS, s8, hRAS, hMode0⟩
    have ⟨hA8, hSt8, hRASEq, _⟩ := postAdlRawAddU64_spec qty _ _ rawAddS s7 s8 (hSp7r.mono (by omega)) hRAS
    have hP78 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP67.2.2.2.2.2.1 hP67.2.2.2.2.2.2.1 hA8 hSt8
    have hSp8r : StackRoom s8 528 := hSt8.room_after (need := 528) hSp7r
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rL', hAddRL, hMode0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hMode0 with ⟨rS', hAddRS, hMode0⟩
    have ⟨hRawReq, hMode0⟩ := bind_require_ok hMode0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hRawReq
    have hOiLeRL : oiL'.toNat ≤ rL'.toNat := UInt64.le_iff_toNat_le.mp hRawReq.1.2
    have hOiLeRS : oiS'.toNat ≤ rS'.toNat := UInt64.le_iff_toNat_le.mp hRawReq.2
    have hEqOiRL : oiL' = rL' := by
      have hrl := hRALEq hNb5.1; subst hrl
      rw [checkedAdd64_ok_iff] at hAddOiL hAddRL
      rw [hAddOiL.2.1, hAddRL.2.1, hNb5.1]
    have hEqOiRS : oiS' = rS' := by
      have hrs := hRASEq hNb5.2.1; subst hrs
      rw [checkedAdd64_ok_iff] at hAddOiS hAddRS
      rw [hAddOiS.2.1, hAddRS.2.1, hNb5.2.1]
    have hMode0 := bind_loadU64_ok hMode0
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨fee, s9, hFee, hMode0⟩
    have ⟨_, hA9, hSt9⟩ := computeMarginReq_spec qty _ _ fee s8 s9 (hSp8r.mono (by omega)) hFee
    have hP89 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP78.2.2.2.2.2.1 hP78.2.2.2.2.2.2.1 hA9 hSt9
    have hP09 := (((hP05.trans hP56).trans hP67).trans hP78).trans hP89
    have hSp9r : StackRoom s9 512 := hSt9.room_after (need := 512) hSp8r
    -- Optional fee block
    have hAfterFee : ∃ s10, TradeCoreCorePost dData mData fLData fSData 32 s9 s10 ∧
        (do
          if (s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) == SIDE_FLAT) = true then do
            storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_LONG
            let __do_lift ← loadU64 mData MktOff.kLong
            storeU64 (Program.legPtrAt fLData slotL) LegOff.entryK __do_lift
            Program.addU64At mData MktOff.activeLegs 1
          else pure ()
          if (s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) == SIDE_FLAT) = true then do
            storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT
            let __do_lift ← loadU64 mData MktOff.kShort
            storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK __do_lift
            Program.addU64At mData MktOff.activeLegs 1
          else pure ()
          Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL
          Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
          storeU64 mData MktOff.oiLong oiL'
          storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'
          storeU64 mData MktOff.rawBasisShort rS'
          let __do_lift ← Program.deriveAdlU64 oiL' rL'
          storeU64 mData MktOff.adlLong __do_lift
          let __do_lift ← Program.deriveAdlU64 oiS' rS'
          storeU64 mData MktOff.adlShort __do_lift
          Program.syncLegMargins mData fLData slotL curSlot
          Program.syncLegMargins mData fSData slotS curSlot
          Program.requirePortfolioIm fLData freshCtx curSlot
          Program.requirePortfolioIm fSData freshCtx curSlot
          let __do_lift ← loadU64 mData MktOff.markPrice
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) s10 = .ok () s' := by
      rcases ite_sol_cases hMode0 with hFeePos | hFeeZero
      · rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨cL, sa0, hL1, hFeePos⟩; rw [loadU64_ok_iff] at hL1; rcases hL1 with ⟨rfl, hsa0⟩; subst sa0
        rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨cS, sa1, hL2, hFeePos⟩; rw [loadU64_ok_iff] at hL2; rcases hL2 with ⟨rfl, hsa1⟩; subst sa1
        have ⟨hReqF, hFeePos⟩ := bind_require_ok hFeePos
        rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨_, sa, hStL, hFeePos⟩; rw [storeU64_ok_iff] at hStL
        rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨_, sb, hStS, hFeePos⟩; rw [storeU64_ok_iff] at hStS
        rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hFeePos with ⟨totF, hAddF, hFeePos⟩
        rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨_, sc, hCred, hFeePos⟩
        rw [bind_ok_iff] at hFeePos; rcases hFeePos with ⟨_, s10, hEwma, hTail⟩
        have hBlkOk : (if true then do
            let cL ← loadU64 fLData PflOff.capital
            let cS ← loadU64 fSData PflOff.capital
            SolanaM.require (cL ≥ fee && cS ≥ fee) PErr.insufficientFunds
            storeU64 fLData PflOff.capital (cL - fee)
            storeU64 fSData PflOff.capital (cS - fee)
            Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
            Program.updatePremiumEwma mData qty execPrice (s5.readU64 (mData + MktOff.markPrice)) (if oiL' > oiS' then oiL' else oiS') fee
          else do
            let cBuy ← loadU64 fSData PflOff.capital
            SolanaM.require (cBuy ≥ fee) PErr.insufficientFunds
            storeU64 fSData PflOff.capital (cBuy - fee)
            Program.creditTradeFee dData mData fee
            Program.updatePremiumEwma mData qty execPrice (s5.readU64 (mData + MktOff.markPrice)) (if oiL' > oiS' then oiL' else oiS') fee) s9 = .ok () s10 := by
          simp only [↓reduceIte, bind_ok_iff, loadU64_ok_iff, require_ok_iff, storeU64_ok_iff]
          exact ⟨_, s9, ⟨rfl, rfl⟩, _, s9, ⟨rfl, rfl⟩, (), s9, ⟨hReqF, rfl⟩, (), sa, hStL, (), sb, hStS, totF, sb, hAddF, (), sc, hCred, hEwma⟩
        have hPF := tradeCorePost_of_feeBlock dData mData fLData fSData qty execPrice _ _ fee true s9 s10
          hd hm hfL hfS hDM hDFL hDFS hMFL hMFS (hSp9r.mono (by omega)) hP09.2.2.2.2.2.1 hP09.2.2.2.2.2.2.1 hBlkOk
        exact ⟨s10, hPF, hTail⟩
      · exact ⟨s9, TradeCoreCorePost.refl 32 s9 hP09.2.2.2.2.2.1 hP09.2.2.2.2.2.2.1, hFeeZero⟩
    rcases hAfterFee with ⟨s10, hP9_10, hMode0⟩
    have hP0_10 := hP09.trans hP9_10
    have hSp10r : StackRoom s10 480 := hP9_10.2.1.room_after (need := 480) hSp9r
    -- Flat-leg init + rawBasis + OI/raw/ADL stores -> `s11`
    have hOptInit : ∀ (fX : Ptr) (slotX : UInt64) (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8)
        (sideV kOff : UInt64) (cond : Bool) (st st' : SvmState) (hRest : SolanaM Unit),
        (if cond = true then do
          storeU8 (Program.legPtrAt fX slotX) LegOff.side sideV.toUInt8
          let __do_lift ← loadU64 mData kOff
          storeU64 (Program.legPtrAt fX slotX) LegOff.entryK __do_lift
          Program.addU64At mData MktOff.activeLegs 1
          hRest
        else hRest) st = .ok () st' →
        ∃ st1, memEqOutside st1.mem st.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ PflMutableFootprint fX x) ∧
          st1.stackSp = st.stackSp ∧ hRest st1 = .ok () st' := by
      intro fX slotX hfX hIdxX sideV kOff cond st st' hRest hStep
      rcases ite_sol_cases hStep with hT | hF
      · rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, hW1, hT⟩; rw [storeU8_ok_iff] at hW1; subst sa
        have hT := bind_loadU64_ok hT
        rw [bind_ok_iff] at hT; rcases hT with ⟨_, sb, hW2, hT⟩; rw [storeU64_ok_iff] at hW2; subst sb
        rw [bind_ok_iff] at hT; rcases hT with ⟨_, sc, hAddA, hT⟩
        have ⟨hMA, hSpA, _⟩ := addU64At_step hm (by decide) hAddA
        have hLpX := legPtrAt_spanValid hfX hIdxX
        have hNWX := (hLpX.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
        refine ⟨sc, fun x hx => ?_, hSpA, hT⟩
        rw [hMA x (fun h => hx (Or.inl h)),
            mem_writeU64_outside_span _ _ x _ hNWX (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfX hIdxX (hLpX.inSpan_sub (by decide) h))))))))),
            mem_writeU8_outside st _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfX hIdxX (hLpX.inSpan_sub (by decide) h)))))))))]
      · exact ⟨st, memEqOutside_refl _ _, rfl, hF⟩
    rcases hOptInit fLData slotL hfL hIdxL SIDE_LONG.toUInt64 MktOff.kLong _ s10 s' _ hMode0 with ⟨s10a, hM10a, hSp10a, hMode0⟩
    rcases hOptInit fSData slotS hfS hIdxS SIDE_SHORT.toUInt64 MktOff.kShort _ s10a s' _ hMode0 with ⟨s10b, hM10b, hSp10b, hMode0⟩
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s10c, hAddRLeg, hMode0⟩
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s10d, hAddSLeg, hMode0⟩
    have hLpL := legPtrAt_spanValid hfL hIdxL; have hLpS := legPtrAt_spanValid hfS hIdxS
    have ⟨hMRLeg, hSpRLeg, _⟩ := addU64At_step hLpL (by decide) hAddRLeg
    have ⟨hMSLeg, hSpSLeg, _⟩ := addU64At_step hLpS (by decide) hAddSLeg
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s11a, hW1, hMode0⟩; rw [storeU64_ok_iff] at hW1; subst s11a
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s11b, hW2, hMode0⟩; rw [storeU64_ok_iff] at hW2; subst s11b
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s11c, hW3, hMode0⟩; rw [storeU64_ok_iff] at hW3; subst s11c
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s11d, hW4, hMode0⟩; rw [storeU64_ok_iff] at hW4; subst s11d
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨adlL', s11e, hDerL, hMode0⟩
    have hSp10d : StackRoom ((((s10d.writeU64 (mData + MktOff.oiLong) oiL').writeU64 (mData + MktOff.oiShort) oiS').writeU64 (mData + MktOff.rawBasisLong) rL').writeU64 (mData + MktOff.rawBasisShort) rS') 480 := by
      unfold StackRoom at hSp10r ⊢; change 480 ≤ s10d.stackSp.toNat ∧ s10d.stackSp.toNat ≤ STACK_MEM_HI.toNat
      rw [hSpSLeg, hSpRLeg, hSp10b, hSp10a]; exact hSp10r
    have ⟨hDerLNat, hAL, hStAL⟩ := deriveAdlU64_spec oiL' rL' adlL' _ s11e (hSp10d.mono (by omega)) hDerL
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s11f, hW5, hMode0⟩; rw [storeU64_ok_iff] at hW5; subst s11f
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨adlS', s11g, hDerS, hMode0⟩
    have hSp11e : StackRoom (s11e.writeU64 (mData + MktOff.adlLong) adlL') 472 := hStAL.room_after (need := 472) hSp10d
    have ⟨hDerSNat, hAS, hStAS⟩ := deriveAdlU64_spec oiS' rS' adlS' _ s11g (hSp11e.mono (by omega)) hDerS
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s11, hW6, hMode0⟩; rw [storeU64_ok_iff] at hW6; subst s11
    -- Combine `s10 -> s11` via `TradeCoreCorePost` (stack writes absorbed into `MemStackOr`!)
    have hM10_11 : memEqOutside (s11g.writeU64 (mData + MktOff.adlShort) adlS').mem s10.mem (MemStackOr (fun x =>
        inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
        inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
        inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
        inSpan (mData + MktOff.activeLegs) 8 x ∨
        PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x)) := fun x hx => by
      rw [mem_writeU64_outside_span s11g _ x _ (hNW_M MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
          hAS x (fun h => hx (Or.inl h)),
          mem_writeU64_outside_span s11e _ x _ (hNW_M MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
          hAL x (fun h => hx (Or.inl h)),
          mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiLong (by decide)) (fun h => hx (Or.inr (Or.inl h))),
          hMSLeg x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxS (hLpS.inSpan_sub (by decide) h))))))))))))))))),
          hMRLeg x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxL (hLpL.inSpan_sub (by decide) h))))))))))))))))),
          hM10b x (fun h => hx (Or.inr (h.elim (fun ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))) (fun hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))),
          hM10a x (fun h => hx (Or.inr (h.elim (fun ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))) (fun hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))]
    -- Read back the 6 stored fields in `s11`
    have hR11 : ∀ (o : UInt64) (v : UInt64),
        (o = MktOff.oiLong ∧ v = oiL' ∨ o = MktOff.oiShort ∧ v = oiS' ∨
         o = MktOff.rawBasisLong ∧ v = rL' ∨ o = MktOff.rawBasisShort ∧ v = rS' ∨
         o = MktOff.adlLong ∧ v = adlL' ∨ o = MktOff.adlShort ∧ v = adlS') →
        (s11g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + o) = v := by
      intro o v hCase
      have hFrame := fun {st1 st2 : SvmState} {o1 : UInt64} (hf1 : o1.toNat + 8 ≤ MktOff.size.toNat)
          (hAcc : AccMemUnchanged st1 st2) =>
        hm.memEqOutside_readU64 (R := fun _ => False) (off := o1) hf1 (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h)
      have hWDisj := fun {st : SvmState} {o1 o2 v2 : UInt64} (hf1 : o1.toNat + 8 ≤ MktOff.size.toNat)
          (hf2 : o2.toNat + 8 ≤ MktOff.size.toNat) (hdj : ({ off := o1, size := 8 } : FieldSpan).disjoint { off := o2, size := 8 } = true) =>
        readU64_eq_of_memEqRange (hNW_M o1 hf1) fun x hx =>
          mem_writeU64_outside_span st _ x v2 (hNW_M o2 hf2) (spanValid_field_disj hm hf1 hf2 hdj hx)
      rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAS,
            hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAL,
            hWDisj (by decide) (by decide) (by decide), hWDisj (by decide) (by decide) (by decide),
            hWDisj (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
      · rw [hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAS,
            hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAL,
            hWDisj (by decide) (by decide) (by decide), hWDisj (by decide) (by decide) (by decide),
            SvmState.readU64_writeU64_same]
      · rw [hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAS,
            hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAL,
            hWDisj (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
      · rw [hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAS,
            hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAL,
            SvmState.readU64_writeU64_same]
      · rw [hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAS,
            SvmState.readU64_writeU64_same]
      · exact SvmState.readU64_writeU64_same _ _ _
    have hP10_11 : TradeCoreCorePost dData mData fLData fSData 16 s10 (s11g.writeU64 (mData + MktOff.adlShort) adlS') := by
      have hSt10_11 : StackStep s10 (s11g.writeU64 (mData + MktOff.adlShort) adlS') 16 := by
        have h1 := hStAL.trans hStAS
        unfold StackStep at h1 ⊢
        exact ⟨by change s10.stackSp.toNat - 16 ≤ s11g.stackSp.toNat; rw [← hSp10a, ← hSp10b, ← hSpRLeg, ← hSpSLeg]; exact h1.1,
               by change s11g.stackSp.toNat ≤ s10.stackSp.toNat; rw [← hSp10a, ← hSp10b, ← hSpRLeg, ← hSpSLeg]; exact h1.2⟩
      have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → (s11g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (dData + o) = s10.readU64 (dData + o) := fun o hf' =>
        hd.memEqOutside_readU64 (off := o) hf' hM10_11 fun x hx hr => by
          rcases hr with h | h | h | h | h | h | h | h | h
          · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
          · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
          · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
          · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
          · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
          · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
          · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
          · exact not_inSpan_of_spansDisjoint hDFL (h.subset_pfl hfL) (hd.inSpan_sub hf' hx)
          · exact not_inSpan_of_spansDisjoint hDFS (h.subset_pfl hfS) (hd.inSpan_sub hf' hx)
      have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
          (s11g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + o) = s10.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 d7 =>
        hm.memEqOutside_readU64 (off := o) hf' hM10_11 fun x hx hr => by
          rcases hr with h | h | h | h | h | h | h | h | h
          · exact spanValid_field_disj hm hf' (by decide) d1 hx h
          · exact spanValid_field_disj hm hf' (by decide) d2 hx h
          · exact spanValid_field_disj hm hf' (by decide) d3 hx h
          · exact spanValid_field_disj hm hf' (by decide) d4 hx h
          · exact spanValid_field_disj hm hf' (by decide) d5 hx h
          · exact spanValid_field_disj hm hf' (by decide) d6 hx h
          · exact spanValid_field_disj hm hf' (by decide) d7 hx h
          · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub hf' hx)
          · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub hf' hx)
      have hEqDef : (s11g.writeU64 (mData + MktOff.adlShort) adlS').readU8 (mData + MktOff.deficitMode) = s10.readU8 (mData + MktOff.deficitMode) := by
        have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
          ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
        exact hm.memEqOutside_readU8 (by decide) hM10_11 fun hr => by
          rcases hr with h | h | h | h | h | h | h | h | h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
          · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hInM)
          · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hInM)
      have hEqMax : (s11g.writeU64 (mData + MktOff.adlShort) adlS').readU16 (mData + MktOff.maxFrontBps) = s10.readU16 (mData + MktOff.maxFrontBps) :=
        hm.memEqOutside_readU16 (by decide) hM10_11 fun x hx hr => by
          rcases hr with h | h | h | h | h | h | h | h | h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hx)
          · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hx)
      have hMI := hEqM MktOff.insurance (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hMF := hEqM MktOff.insFronted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hDI := hEqD DexOff.totalInsurance (by decide)
      have hNav : ((s11g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + MktOff.insurance)).toNat +
          ((s11g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + MktOff.insFronted)).toNat =
          (s10.readU64 (mData + MktOff.insurance)).toNat + (s10.readU64 (mData + MktOff.insFronted)).toNat := by rw [hMI, hMF]
      have hDNav : ((s11g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (dData + DexOff.totalInsurance)).toNat +
          ((s11g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + MktOff.insFronted)).toNat =
          (s10.readU64 (dData + DexOff.totalInsurance)).toNat + (s10.readU64 (mData + MktOff.insFronted)).toNat := by rw [hDI, hMF]
      have hFr := svmMktFrontingInv_of_fields_eq hEqMax hMI hMF
      refine ⟨memEqOutside_weaken hM10_11 (fun _ hx => hx.elim Or.inl fun hr => Or.inr (Or.inr (Or.inr (Or.inr (by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))))))))),
        hSt10_11,
        by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
               hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
        ⟨hNav, hDNav, hEqMax, hFr, fronting_zero_preserves_ins hNav hDNav hEqMax hFr,
         by rw [hEqM MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact Nat.le_refl _,
         by rw [hEqD DexOff.totalRewards (by decide)]; exact Nat.le_refl _⟩,
        fun h0 => by rw [hEqDef]; exact h0,
        fun _ => by
          have hAL1 : adlL' = ADL_ONE := UInt64.toNat_inj.mp (by rw [hDerLNat, hEqOiRL]; unfold deriveAdlNat; simp)
          have hAS1 : adlS' = ADL_ONE := UInt64.toNat_inj.mp (by rw [hDerSNat, hEqOiRS]; unfold deriveAdlNat; simp)
          rw [hR11 MktOff.oiLong oiL' (Or.inl ⟨rfl, rfl⟩), hR11 MktOff.oiShort oiS' (Or.inr (Or.inl ⟨rfl, rfl⟩)),
              hR11 MktOff.rawBasisLong rL' (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
              hR11 MktOff.rawBasisShort rS' (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
              hR11 MktOff.adlLong adlL' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
              hR11 MktOff.adlShort adlS' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))]
          exact ⟨hEqOiRL, hEqOiRS, hAL1, hAS1⟩,
        by unfold SvmMktAdlProRataInv
           rw [hR11 MktOff.oiLong oiL' (Or.inl ⟨rfl, rfl⟩), hR11 MktOff.oiShort oiS' (Or.inr (Or.inl ⟨rfl, rfl⟩)),
               hR11 MktOff.rawBasisLong rL' (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
               hR11 MktOff.rawBasisShort rS' (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
               hR11 MktOff.adlLong adlL' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
               hR11 MktOff.adlShort adlS' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))), hDerLNat, hDerSNat]
           exact ⟨hOiLeRL, hOiLeRS, deriveAdlNat_le_adlOne _ _, deriveAdlNat_le_adlOne _ _,
                  deriveAdlNat_mul_le _ _ hOiLeRL, deriveAdlNat_mul_le _ _ hOiLeRS,
                  fun hPos => deriveAdlNat_lt_succ hPos hOiLeRL,
                  fun hPos => deriveAdlNat_lt_succ hPos hOiLeRS⟩,
        ⟨0, 0, 0, by
          rw [hEqM MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hEqM MktOff.realizedPool (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMF]; omega⟩⟩
    have hP0_11 := hP0_10.trans hP10_11
    have hSp11r : StackRoom (s11g.writeU64 (mData + MktOff.adlShort) adlS') 464 := hP10_11.2.1.room_after (need := 464) hSp10r
    -- Final 4 calls: `syncLegMargins` × 2 + `requirePortfolioIm` × 2 + `log64`
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s12, hSyL, hMode0⟩
    have ⟨hMSyL, hStSyL, _⟩ := kernel_syncLegMargins_spec mData fLData slotL curSlot _ s12 hfL hIdxL (hSp11r.mono (by omega)) hSyL
    have hP11_12 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP0_11.2.2.2.2.2.1 hP0_11.2.2.2.2.2.2.1
      (memEqOutside_weaken hMSyL fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdxL hp)))) hStSyL
    have hSp12r : StackRoom s12 424 := hStSyL.room_after (need := 424) hSp11r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s13, hSyS, hMode0⟩
    have ⟨hMSyS, hStSyS, _⟩ := kernel_syncLegMargins_spec mData fSData slotS curSlot s12 s13 hfS hIdxS (hSp12r.mono (by omega)) hSyS
    have hP12_13 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP11_12.2.2.2.2.2.1 hP11_12.2.2.2.2.2.2.1
      (memEqOutside_weaken hMSyS fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inr (syncLegFootprint_sub_pflMut hfS hIdxS hp)))) hStSyS
    have hSp13r : StackRoom s13 384 := hStSyS.room_after (need := 384) hSp12r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s14, hImL, hMode0⟩
    have ⟨hAImL, hStImL, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s13 s14 hfL (hSp13r.mono (by omega)) hImL
    have hP13_14 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP12_13.2.2.2.2.2.1 hP12_13.2.2.2.2.2.2.1 hAImL hStImL
    have hSp14r : StackRoom s14 192 := hStImL.room_after (need := 192) hSp13r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s15, hImS, hLog⟩
    have ⟨hAImS, hStImS, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s14 s15 hfS hSp14r hImS
    have hP14_15 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP13_14.2.2.2.2.2.1 hP13_14.2.2.2.2.2.2.1 hAImS hStImS
    exact hTailLog s15 (((((hP0_11.trans hP11_12).trans hP12_13).trans hP13_14).trans hP14_15).mono (by omega)) hLog
  · rcases ite_sol_cases hNot0 with hMode1 | hNot01
    · -- ===== MODE 1: Bilateral risk-reducing close =====
      have ⟨_, hMode1⟩ := bind_require_ok hMode1
      rcases bind_pureM_ok (findLegLoop_pure fLData mid 0) hMode1 with ⟨slotL, _, hMode1⟩
      rcases bind_pureM_ok (findLegLoop_pure fSData mid 0) hMode1 with ⟨slotS, _, hMode1⟩
      have ⟨hSlots, hMode1⟩ := bind_require_ok hMode1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlots
      have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlots.1
      have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlots.2
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
      have hMode1 := bind_loadU8_ok hMode1; have hMode1 := bind_loadU8_ok hMode1
      have ⟨_, hMode1⟩ := bind_require_ok hMode1
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfL, s1, hSetL, hMode1⟩
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfS, s2, hSetS, hMode1⟩
      have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
      have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
      have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
      have ⟨hPosReq, hMode1⟩ := bind_require_ok hMode1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPosReq
      -- Because `rMktL > 0 && rMktS > 0` in `s2`, and `settleAndRefreshLeg` does NOT touch `rawBasisLong/Short`,
      -- `0 < rMktL` already held in `sClk` and `s1`!
      have hOpenS2 : 0 < (s2.readU64 (mData + MktOff.rawBasisLong)).toNat := UInt64.lt_iff_toNat_lt.mp hPosReq.1.2
      have hRawEqS : ∀ (fX : Ptr) (slotX sfX : UInt64) (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8)
          (hDFX : spansDisjoint dData DexOff.size fX PflOff.size) (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
          (st st' : SvmState), StackRoom st 56 →
          Program.settleAndRefreshLeg dData mData fX slotX curSlot false false st = .ok sfX st' →
          st'.readU64 (mData + MktOff.rawBasisLong) = st.readU64 (mData + MktOff.rawBasisLong) := fun fX slotX sfX hfX hIdxX hDFX hMFX st st' hSp' hSet =>
        let hM := (kernel_settleAndRefreshLeg_spec dData mData fX slotX curSlot sfX false false st st' hd hm hfX hIdxX hDM hDFX hMFX hSp' hSet).1
        hm.memEqOutside_readU64 (off := MktOff.rawBasisLong) (by decide) hM fun x hx hr => by
          rcases hr with h | h | h | h | h | h | h | h | h | h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
          · exact not_inSpan_of_spansDisjoint hMFX ((syncLegFootprint_sub_pflMut hfX hIdxX h).subset_pfl hfX) (hm.inSpan_sub (by decide) hx)
      have hStL1 := (kernel_settleAndRefreshLeg_spec dData mData fLData slotL curSlot sfL false false sClk s1 hd hm hfL hIdxL hDM hDFL hMFL (hSpClk.mono (by omega)) hSetL).2.1
      have hSp1r : StackRoom s1 624 := hStL1.room_after (need := 624) hSpClk
      have hOpenS1 : 0 < (s1.readU64 (mData + MktOff.rawBasisLong)).toNat := by
        rw [← hRawEqS fSData slotS sfS hfS hIdxS hDFS hMFS s1 s2 (hSp1r.mono (by omega)) hSetS]; exact hOpenS2
      have hOpenS0 : 0 < (sClk.readU64 (mData + MktOff.rawBasisLong)).toNat := by
        rw [← hRawEqS fLData slotL sfL hfL hIdxL hDFL hMFL sClk s1 (hSpClk.mono (by omega)) hSetL]; exact hOpenS1
      have hSL := tradeCorePost_of_settleL dData mData fLData fSData slotL curSlot sfL sClk s1
        hd hm hfL hIdxL hDM hDFL hMFL (hSpClk.mono (by omega)) hPClk.2.2.2.2.2.1 hPClk.2.2.2.2.2.2.1 (Or.inr (Or.inl hOpenS0)) hSetL
      have hSS := tradeCorePost_of_settleL dData mData fSData fLData slotS curSlot sfS s1 s2
        hd hm hfS hIdxS hDM hDFS hMFS (hSp1r.mono (by omega)) hSL.1.2.2.2.2.2.1 hSL.1.2.2.2.2.2.2.1 (Or.inr (Or.inl hOpenS1)) hSetS
      have hP02 := hSL.1.trans hSS.1.symm_pfl
      have hSp2r : StackRoom s2 568 := hSS.1.2.1.room_after (need := 568) hSp1r
      -- `capL`, `capS`
      have hCapStep : ∀ (rLeg oiSide rSide : UInt64) (st : SvmState) (k : UInt64 → SolanaM Unit),
          StackRoom st 8 →
          (if (oiSide == rSide) = true then pure (if rLeg < oiSide then rLeg else oiSide) >>= k
           else Math.mulDiv64Ceil rLeg oiSide rSide >>= fun q => pure (if q < oiSide then q else oiSide) >>= k) st = .ok () s' →
          ∃ cap st1, AccMemUnchanged st st1 ∧ StackStep st st1 8 ∧
            (oiSide = rSide → cap = if rLeg < oiSide then rLeg else oiSide) ∧ k cap st1 = .ok () s' := by
        intro rLeg oiSide rSide st k hSpC hCap
        by_cases heq : (oiSide == rSide) = true
        · simp only [heq, ↓reduceIte, bind_ok_iff] at hCap
          rcases hCap with ⟨cap, st1, hP, hK⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, hs1⟩; subst st1
          exact ⟨_, st, AccMemUnchanged.refl st, StackStep.refl st 8, fun _ => rfl, hK⟩
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hCap
          rw [bind_ok_iff] at hCap; rcases hCap with ⟨q, sq, hCeil, hCap⟩
          rw [bind_ok_iff] at hCap; rcases hCap with ⟨cap, st1, hP, hK⟩
          rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, hs1⟩; subst st1
          have ⟨_, _, hSpq, _⟩ := Math.mulDiv64Ceil_ok_spec rLeg oiSide rSide q st sq hSpC.1 hCeil
          exact ⟨_, sq, WritesWithin.mulDiv64Ceil_stack_frame rLeg oiSide rSide q st sq hSpC.1 hSpC.2 hCeil,
            StackStep.of_mulDiv hSpC hSpq, fun hE => absurd (beq_iff_eq.mpr hE) heq, hK⟩
      rcases hCapStep _ _ _ s2 _ (hSp2r.mono (by omega)) hMode1 with ⟨capL, s3, hA3, hSt3, hCapLEq, hMode1⟩
      have hP23 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP02.2.2.2.2.2.1 hP02.2.2.2.2.2.2.1 hA3 hSt3
      have hSp3r : StackRoom s3 560 := hSt3.room_after (need := 560) hSp2r
      rcases hCapStep _ _ _ s3 _ (hSp3r.mono (by omega)) hMode1 with ⟨capS, s4, hA4, hSt4, hCapSEq, hMode1⟩
      have hP34 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP23.2.2.2.2.2.1 hP23.2.2.2.2.2.2.1 hA4 hSt4
      have hSp4r : StackRoom s4 552 := hSt4.room_after (need := 552) hSp3r
      dsimp only at hMode1
      have ⟨hQtyCap, hMode1⟩ := bind_require_ok hMode1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hQtyCap
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redL, s5, hRedL, hMode1⟩
      have ⟨hA5, hSt5, hRedLEq⟩ := proportionalRawRedU64_spec qty _ _ _ redL s4 s5 (hSp4r.mono (by omega)) hRedL
      have hP45 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP34.2.2.2.2.2.1 hP34.2.2.2.2.2.2.1 hA5 hSt5
      have hSp5r : StackRoom s5 544 := hSt5.room_after (need := 544) hSp4r
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redS, s6, hRedS, hMode1⟩
      have ⟨hA6, hSt6, hRedSEq⟩ := proportionalRawRedU64_spec qty _ _ _ redS s5 s6 (hSp5r.mono (by omega)) hRedS
      have hP56 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP45.2.2.2.2.2.1 hP45.2.2.2.2.2.2.1 hA6 hSt6
      have hSp6r : StackRoom s6 536 := hSt6.room_after (need := 536) hSp5r
      have ⟨_, hMode1⟩ := bind_require_ok hMode1
      have ⟨hOiLeReq, hMode1⟩ := bind_require_ok hMode1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOiLeReq
      have hP06 := (((hP02.trans hP23).trans hP34).trans hP45).trans hP56
      -- When `s6.readU8 deficitMode = 0`, `s2.readU8 deficitMode = 0` so `oiL = rMktL` & `oiS = rMktS` -> `redL = qty ∧ redS = qty`!
      have hDefEq6 : s6.readU8 (mData + MktOff.deficitMode) = 0 →
          s2.readU64 (mData + MktOff.oiLong) - qty = s2.readU64 (mData + MktOff.rawBasisLong) - redL ∧
          s2.readU64 (mData + MktOff.oiShort) - qty = s2.readU64 (mData + MktOff.rawBasisShort) - redS := fun hD6 => by
        have hA26 : AccMemUnchanged s2 s6 := ((hA3.trans hA4).trans hA5).trans hA6
        have hD2 : s2.readU8 (mData + MktOff.deficitMode) = 0 := by
          rw [← hm.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hA26 (fun _ h => Or.inl h)) (fun h => h)]
          exact hD6
        have ⟨hOiEqL, hOiEqS, _, _⟩ := hP02.2.2.2.2.2.1 hD2
        have hPosOiL : 0 < (s2.readU64 (mData + MktOff.oiLong)).toNat := by rw [hOiEqL]; exact hOpenS2
        have hPosOiS : 0 < (s2.readU64 (mData + MktOff.oiShort)).toNat := by
          rw [hOiEqS]; exact UInt64.lt_iff_toNat_lt.mp hPosReq.2
        have hCL := hCapLEq hOiEqL; have hCS := hCapSEq hOiEqS
        have hQtyLeRL : qty ≤ s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) := by
          have hq := hQtyCap.1; rw [hCL] at hq
          by_cases hlt : s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) < s2.readU64 (mData + MktOff.oiLong)
          · simp only [hlt, ↓reduceIte] at hq; exact hq
          · simp only [hlt, ↓reduceIte] at hq
            exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp hq)
              (Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)))
        have hQtyLeRS : qty ≤ s2.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) := by
          have hq := hQtyCap.2; rw [hCS] at hq
          by_cases hlt : s2.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) < s2.readU64 (mData + MktOff.oiShort)
          · simp only [hlt, ↓reduceIte] at hq; exact hq
          · simp only [hlt, ↓reduceIte] at hq
            exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp hq)
              (Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)))
        have hRedL' : redL = qty := by
          rw [hRedLEq hOiEqL hPosOiL]
          by_cases hlt : qty < s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)
          · simp only [hlt, ↓reduceIte]
          · simp only [hlt, ↓reduceIte]
            exact UInt64.toNat_inj.mp (by
              have h1 := UInt64.le_iff_toNat_le.mp hQtyLeRL
              have h2 := Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega)
        have hRedS' : redS = qty := by
          rw [hRedSEq hOiEqS hPosOiS]
          by_cases hlt : qty < s2.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)
          · simp only [hlt, ↓reduceIte]
          · simp only [hlt, ↓reduceIte]
            exact UInt64.toNat_inj.mp (by
              have h1 := UInt64.le_iff_toNat_le.mp hQtyLeRS
              have h2 := Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega)
        rw [hOiEqL, hOiEqS, hRedL', hRedS']; exact ⟨rfl, rfl⟩
      -- 6 market stores + 2 `deriveAdlU64` + 2 leg `rawBasis` stores + 2 optional `SIDE_FLAT` clears
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7a, hW1, hMode1⟩; rw [storeU64_ok_iff] at hW1; subst s7a
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7b, hW2, hMode1⟩; rw [storeU64_ok_iff] at hW2; subst s7b
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7c, hW3, hMode1⟩; rw [storeU64_ok_iff] at hW3; subst s7c
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7d, hW4, hMode1⟩; rw [storeU64_ok_iff] at hW4; subst s7d
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨adlL', s7e, hDerL, hMode1⟩
      have hSp6d : StackRoom ((((s6.writeU64 (mData + MktOff.oiLong) (s2.readU64 (mData + MktOff.oiLong) - qty)).writeU64 (mData + MktOff.oiShort) (s2.readU64 (mData + MktOff.oiShort) - qty)).writeU64 (mData + MktOff.rawBasisLong) (s2.readU64 (mData + MktOff.rawBasisLong) - redL)).writeU64 (mData + MktOff.rawBasisShort) (s2.readU64 (mData + MktOff.rawBasisShort) - redS)) 536 := hSp6r
      have ⟨hDerLNat, hAL, hStAL⟩ := deriveAdlU64_spec _ _ adlL' _ s7e (hSp6d.mono (by omega)) hDerL
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7f, hW5, hMode1⟩; rw [storeU64_ok_iff] at hW5; subst s7f
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨adlS', s7g, hDerS, hMode1⟩
      have hSp7e : StackRoom (s7e.writeU64 (mData + MktOff.adlLong) adlL') 528 := hStAL.room_after (need := 528) hSp6d
      have ⟨hDerSNat, hAS, hStAS⟩ := deriveAdlU64_spec _ _ adlS' _ s7g (hSp7e.mono (by omega)) hDerS
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7, hW6, hMode1⟩; rw [storeU64_ok_iff] at hW6; subst s7
      -- Establish `s6 -> s7` via `TradeCoreCorePost` (identical pattern to Mode 0!)
      have hM6_7 : memEqOutside (s7g.writeU64 (mData + MktOff.adlShort) adlS').mem s6.mem (MemStackOr (fun x =>
          inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
          inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
          inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x)) := fun x hx => by
        rw [mem_writeU64_outside_span s7g _ x _ (hNW_M MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))),
            hAS x (fun h => hx (Or.inl h)),
            mem_writeU64_outside_span s7e _ x _ (hNW_M MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
            hAL x (fun h => hx (Or.inl h)),
            mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
            mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
            mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
            mem_writeU64_outside_span _ _ x _ (hNW_M MktOff.oiLong (by decide)) (fun h => hx (Or.inr (Or.inl h)))]
      have hR7 : ∀ (o v : UInt64),
          (o = MktOff.oiLong ∧ v = s2.readU64 (mData + MktOff.oiLong) - qty ∨
           o = MktOff.oiShort ∧ v = s2.readU64 (mData + MktOff.oiShort) - qty ∨
           o = MktOff.rawBasisLong ∧ v = s2.readU64 (mData + MktOff.rawBasisLong) - redL ∨
           o = MktOff.rawBasisShort ∧ v = s2.readU64 (mData + MktOff.rawBasisShort) - redS ∨
           o = MktOff.adlLong ∧ v = adlL' ∨ o = MktOff.adlShort ∧ v = adlS') →
          (s7g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + o) = v := by
        intro o v hCase
        have hFrame := fun {st1 st2 : SvmState} {o1 : UInt64} (hf1 : o1.toNat + 8 ≤ MktOff.size.toNat) (hAcc : AccMemUnchanged st1 st2) =>
          hm.memEqOutside_readU64 (R := fun _ => False) (off := o1) hf1 (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hWDisj := fun {st : SvmState} {o1 o2 v2 : UInt64} (hf1 : o1.toNat + 8 ≤ MktOff.size.toNat)
            (hf2 : o2.toNat + 8 ≤ MktOff.size.toNat) (hdj : ({ off := o1, size := 8 } : FieldSpan).disjoint { off := o2, size := 8 } = true) =>
          readU64_eq_of_memEqRange (hNW_M o1 hf1) fun x hx =>
            mem_writeU64_outside_span st _ x v2 (hNW_M o2 hf2) (spanValid_field_disj hm hf1 hf2 hdj hx)
        rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAS,
              hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAL,
              hWDisj (by decide) (by decide) (by decide), hWDisj (by decide) (by decide) (by decide),
              hWDisj (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
        · rw [hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAS,
              hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAL,
              hWDisj (by decide) (by decide) (by decide), hWDisj (by decide) (by decide) (by decide),
              SvmState.readU64_writeU64_same]
        · rw [hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAS,
              hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAL,
              hWDisj (by decide) (by decide) (by decide), SvmState.readU64_writeU64_same]
        · rw [hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAS,
              hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAL,
              SvmState.readU64_writeU64_same]
        · rw [hWDisj (by decide) (by decide) (by decide), hFrame (by decide) hAS,
              SvmState.readU64_writeU64_same]
        · exact SvmState.readU64_writeU64_same _ _ _
      have hP6_7 : TradeCoreCorePost dData mData fLData fSData 16 s6 (s7g.writeU64 (mData + MktOff.adlShort) adlS') := by
        have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → (s7g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (dData + o) = s6.readU64 (dData + o) := fun o hf' =>
          hd.memEqOutside_readU64 (off := o) hf' hM6_7 fun x hx hr => by
            rcases hr with h | h | h | h | h | h
            · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
            · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
            · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
            · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
            · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
            · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
        have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
            ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
            (s7g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + o) = s6.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 =>
          hm.memEqOutside_readU64 (off := o) hf' hM6_7 fun x hx hr => by
            rcases hr with h | h | h | h | h | h
            · exact spanValid_field_disj hm hf' (by decide) d1 hx h
            · exact spanValid_field_disj hm hf' (by decide) d2 hx h
            · exact spanValid_field_disj hm hf' (by decide) d3 hx h
            · exact spanValid_field_disj hm hf' (by decide) d4 hx h
            · exact spanValid_field_disj hm hf' (by decide) d5 hx h
            · exact spanValid_field_disj hm hf' (by decide) d6 hx h
        have hEqDef : (s7g.writeU64 (mData + MktOff.adlShort) adlS').readU8 (mData + MktOff.deficitMode) = s6.readU8 (mData + MktOff.deficitMode) := by
          have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
            ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
          exact hm.memEqOutside_readU8 (by decide) hM6_7 fun hr => by
            rcases hr with h | h | h | h | h | h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
        have hEqMax : (s7g.writeU64 (mData + MktOff.adlShort) adlS').readU16 (mData + MktOff.maxFrontBps) = s6.readU16 (mData + MktOff.maxFrontBps) :=
          hm.memEqOutside_readU16 (by decide) hM6_7 fun x hx hr => by
            rcases hr with h | h | h | h | h | h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
            · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
        have hMI := hEqM MktOff.insurance (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hMF := hEqM MktOff.insFronted (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hDI := hEqD DexOff.totalInsurance (by decide)
        have hNav : ((s7g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + MktOff.insurance)).toNat +
            ((s7g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + MktOff.insFronted)).toNat =
            (s6.readU64 (mData + MktOff.insurance)).toNat + (s6.readU64 (mData + MktOff.insFronted)).toNat := by rw [hMI, hMF]
        have hDNav : ((s7g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (dData + DexOff.totalInsurance)).toNat +
            ((s7g.writeU64 (mData + MktOff.adlShort) adlS').readU64 (mData + MktOff.insFronted)).toNat =
            (s6.readU64 (dData + DexOff.totalInsurance)).toNat + (s6.readU64 (mData + MktOff.insFronted)).toNat := by rw [hDI, hMF]
        have hFr := svmMktFrontingInv_of_fields_eq hEqMax hMI hMF
        have hLeL := UInt64.le_iff_toNat_le.mp hOiLeReq.1
        have hLeS := UInt64.le_iff_toNat_le.mp hOiLeReq.2
        refine ⟨memEqOutside_weaken hM6_7 (fun _ hx => hx.elim Or.inl fun hr => Or.inr (Or.inr (Or.inr (Or.inr (by
          rcases hr with h | h | h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))) ))))),
          hStAL.trans hStAS,
          by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
                 hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
          ⟨hNav, hDNav, hEqMax, hFr, fronting_zero_preserves_ins hNav hDNav hEqMax hFr,
           by rw [hEqM MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact Nat.le_refl _,
           by rw [hEqD DexOff.totalRewards (by decide)]; exact Nat.le_refl _⟩,
          fun h0 => by rw [hEqDef]; exact h0,
          fun h0 => by
            rw [hEqDef] at h0; have ⟨hEL, hES⟩ := hDefEq6 h0
            have hAL1 : adlL' = ADL_ONE := UInt64.toNat_inj.mp (by rw [hDerLNat, hEL]; unfold deriveAdlNat; simp)
            have hAS1 : adlS' = ADL_ONE := UInt64.toNat_inj.mp (by rw [hDerSNat, hES]; unfold deriveAdlNat; simp)
            rw [hR7 MktOff.oiLong _ (Or.inl ⟨rfl, rfl⟩), hR7 MktOff.oiShort _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
                hR7 MktOff.rawBasisLong _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
                hR7 MktOff.rawBasisShort _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
                hR7 MktOff.adlLong _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
                hR7 MktOff.adlShort _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))]
            exact ⟨hEL, hES, hAL1, hAS1⟩,
          by unfold SvmMktAdlProRataInv
             rw [hR7 MktOff.oiLong _ (Or.inl ⟨rfl, rfl⟩), hR7 MktOff.oiShort _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
                 hR7 MktOff.rawBasisLong _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
                 hR7 MktOff.rawBasisShort _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
                 hR7 MktOff.adlLong _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
                 hR7 MktOff.adlShort _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))), hDerLNat, hDerSNat]
             exact ⟨hLeL, hLeS, deriveAdlNat_le_adlOne _ _, deriveAdlNat_le_adlOne _ _,
                    deriveAdlNat_mul_le _ _ hLeL, deriveAdlNat_mul_le _ _ hLeS,
                    fun hPos => deriveAdlNat_lt_succ hPos hLeL,
                    fun hPos => deriveAdlNat_lt_succ hPos hLeS⟩,
          ⟨0, 0, 0, by
            rw [hEqM MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hEqM MktOff.realizedPool (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMF]; omega⟩⟩
      have hP07 := hP06.trans hP6_7
      have hSp7r : StackRoom (s7g.writeU64 (mData + MktOff.adlShort) adlS') 520 := hP6_7.2.1.room_after (need := 520) hSp6r
      -- Leg rawBasis stores + optional `SIDE_FLAT` / `activeLegs` decrements
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s8a, hWL, hMode1⟩; rw [storeU64_ok_iff] at hWL
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s8b, hWS, hMode1⟩; rw [storeU64_ok_iff] at hWS
      have hLpL := legPtrAt_spanValid hfL hIdxL; have hLpS := legPtrAt_spanValid hfS hIdxS
      have hP7_8b : TradeCoreCorePost dData mData fLData fSData 0 (s7g.writeU64 (mData + MktOff.adlShort) adlS') s8b :=
        TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP07.2.2.2.2.2.1 hP07.2.2.2.2.2.2.1
          (fun x hx => by
            rw [hWS, hWL,
                mem_writeU64_outside_span _ _ x _ (hLpS.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
                  (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxS (hLpS.inSpan_sub (by decide) h)))))))))),
                mem_writeU64_outside_span _ _ x _ (hLpL.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
                  (fun h => hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxL (hLpL.inSpan_sub (by decide) h))))))))))])
          (by unfold StackStep; rw [hWS, hWL, writeU64_stackSp, writeU64_stackSp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
      have hOptClr : ∀ (fX : Ptr) (slotX : UInt64) (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8)
          (hDFX : spansDisjoint dData DexOff.size fX PflOff.size) (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
          (cond : Bool) (st st' : SvmState) (hRest : SolanaM Unit),
          SvmMktNoBankruptcyNoAdl mData st → SvmMktAdlProRataInv mData st →
          (if cond = true then do
            storeU8 (Program.legPtrAt fX slotX) LegOff.side SIDE_FLAT
            Program.subU64At mData MktOff.activeLegs 1
            hRest
          else hRest) st = .ok () st' →
          ∃ st1, TradeCoreCorePost dData mData fX (if fX = fLData then fSData else fLData) 0 st st1 ∧ hRest st1 = .ok () st' := by
        intro fX slotX hfX hIdxX hDFX hMFX cond st st' hRest hNb' hAdl' hStep
        rcases ite_sol_cases hStep with hT | hF
        · rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, hW, hT⟩; rw [storeU8_ok_iff] at hW; subst sa
          rw [bind_ok_iff] at hT; rcases hT with ⟨_, st1, hSubA, hT⟩
          have ⟨hMA, hSpA, _⟩ := subU64At_step hm (by decide) hSubA
          have hLpX := legPtrAt_spanValid hfX hIdxX
          have hMem1 : memEqOutside st1.mem st.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ PflMutableFootprint fX x) := fun x hx => by
            rw [hMA x (fun h => hx (Or.inl h)),
                mem_writeU8_outside st _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfX hIdxX (hLpX.inSpan_sub (by decide) h)))))))))]
          have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → st1.readU64 (dData + o) = st.readU64 (dData + o) := fun o hf' =>
            readU64_eq_of_memEqRange (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 fun x hx =>
              hMem1 x (by rintro (h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h; exact not_inSpan_of_spansDisjoint hDFX (h.subset_pfl hfX) (hd.inSpan_sub hf' hx))
          have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
              ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
              st1.readU64 (mData + o) = st.readU64 (mData + o) := fun o hf' hdj =>
            readU64_eq_of_memEqRange (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 fun x hx =>
              hMem1 x (by rintro (h | h); exact spanValid_field_disj hm hf' (by decide) hdj hx h; exact not_inSpan_of_spansDisjoint hMFX (h.subset_pfl hfX) (hm.inSpan_sub hf' hx))
          have hEqDef : st1.readU8 (mData + MktOff.deficitMode) = st.readU8 (mData + MktOff.deficitMode) := by
            have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
              ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
            exact hMem1 _ (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h; exact not_inSpan_of_spansDisjoint hMFX (h.subset_pfl hfX) (hm.inSpan_sub (by decide) hInM))
          have hEqMax : st1.readU16 (mData + MktOff.maxFrontBps) = st.readU16 (mData + MktOff.maxFrontBps) :=
            DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMem1 fun x hx hr => by
              rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact not_inSpan_of_spansDisjoint hMFX (h.subset_pfl hfX) (hm.inSpan_sub (by decide) hx)
          have hMI := hEqM MktOff.insurance (by decide) (by decide)
          have hMF := hEqM MktOff.insFronted (by decide) (by decide)
          have hDI := hEqD DexOff.totalInsurance (by decide)
          have hNav : (st1.readU64 (mData + MktOff.insurance)).toNat + (st1.readU64 (mData + MktOff.insFronted)).toNat =
              (st.readU64 (mData + MktOff.insurance)).toNat + (st.readU64 (mData + MktOff.insFronted)).toNat := by rw [hMI, hMF]
          have hDNav : (st1.readU64 (dData + DexOff.totalInsurance)).toNat + (st1.readU64 (mData + MktOff.insFronted)).toNat =
              (st.readU64 (dData + DexOff.totalInsurance)).toNat + (st.readU64 (mData + MktOff.insFronted)).toNat := by rw [hDI, hMF]
          have hFr := svmMktFrontingInv_of_fields_eq hEqMax hMI hMF
          refine ⟨st1, ⟨memEqOutside_weaken hMem1 (fun _ hr => Or.inr (Or.inr (Or.inr (Or.inr (hr.elim
              (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
              (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))),
            by unfold StackStep; rw [hSpA]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
            by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide), hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
            ⟨hNav, hDNav, hEqMax, hFr, fronting_zero_preserves_ins hNav hDNav hEqMax hFr,
             by rw [hEqM MktOff.rewardAccrued (by decide) (by decide)]; exact Nat.le_refl _,
             by rw [hEqD DexOff.totalRewards (by decide)]; exact Nat.le_refl _⟩,
            fun h0 => by rw [hEqDef]; exact h0,
            fun h0 => by
              rw [hEqDef] at h0; rw [hEqM MktOff.oiLong (by decide) (by decide), hEqM MktOff.oiShort (by decide) (by decide),
                  hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
                  hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact hNb' h0,
            by unfold SvmMktAdlProRataInv at hAdl' ⊢
               rw [hEqM MktOff.oiLong (by decide) (by decide), hEqM MktOff.oiShort (by decide) (by decide),
                   hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
                   hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact hAdl',
            ⟨0, 0, 0, by rw [hEqM MktOff.totalPosPnl (by decide) (by decide), hEqM MktOff.realizedPool (by decide) (by decide), hMF]; omega⟩⟩, hT⟩
        · exact ⟨st, TradeCoreCorePost.refl 0 st hNb' hAdl', hF⟩
      rcases hOptClr fLData slotL hfL hIdxL hDFL hMFL _ s8b s' _ hP7_8b.2.2.2.2.2.1 hP7_8b.2.2.2.2.2.2.1 hMode1 with ⟨s8c, hP8c, hMode1⟩
      simp only [↓reduceIte] at hP8c
      have hNeSL : fSData ≠ fLData := fun h => by
        subst h; exact not_inSpan_of_spansDisjoint hLS (⟨Nat.le_refl _, by have : PflOff.size.toNat = 976 := rfl; omega⟩ : inSpan fSData PflOff.size fSData) ⟨Nat.le_refl _, by have : PflOff.size.toNat = 976 := rfl; omega⟩
      rcases hOptClr fSData slotS hfS hIdxS hDFS hMFS _ s8c s' _ hP8c.2.2.2.2.2.1 hP8c.2.2.2.2.2.2.1 hMode1 with ⟨s8, hP8d, hMode1⟩
      simp only [hNeSL, ↓reduceIte] at hP8d
      have hP08 := ((hP07.trans hP7_8b).trans hP8c).trans hP8d.symm_pfl
      have hSp8r : StackRoom s8 520 := (hP7_8b.2.1.trans (hP8c.2.1.trans hP8d.2.1)).room_after (need := 520) hSp7r
      -- `syncLegMargins` × 2 + `applyExecSpread` + optional `requirePortfolioIm` + `freeLegIfEmpty` × 2 + `log64`
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s9, hSyL, hMode1⟩
      have ⟨hMSyL, hStSyL, _⟩ := kernel_syncLegMargins_spec mData fLData slotL curSlot s8 s9 hfL hIdxL (hSp8r.mono (by omega)) hSyL
      have hP8_9 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP08.2.2.2.2.2.1 hP08.2.2.2.2.2.2.1
        (memEqOutside_weaken hMSyL fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdxL hp)))) hStSyL
      have hSp9r : StackRoom s9 480 := hStSyL.room_after (need := 480) hSp8r
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s10, hSyS, hMode1⟩
      have ⟨hMSyS, hStSyS, _⟩ := kernel_syncLegMargins_spec mData fSData slotS curSlot s9 s10 hfS hIdxS (hSp9r.mono (by omega)) hSyS
      have hP9_10 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP8_9.2.2.2.2.2.1 hP8_9.2.2.2.2.2.2.1
        (memEqOutside_weaken hMSyS fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inr (syncLegFootprint_sub_pflMut hfS hIdxS hp)))) hStSyS
      have hSp10r : StackRoom s10 440 := hStSyS.room_after (need := 440) hSp9r
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s11, hSpr, hMode1⟩
      have ⟨hMSpr, hStSpr, _, _⟩ := kernel_applyExecSpread_spec mData fSData fLData qty execPrice _ s10 s11 hfS hfL (spansDisjoint_symm hLS) (hSp10r.mono (by omega)) hSpr
      have hP10_11 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP9_10.2.2.2.2.2.1 hP9_10.2.2.2.2.2.2.1
        (memEqOutside_weaken hMSpr fun _ h => h.elim Or.inl (fun hp => Or.inr (hp.elim
          (fun hs => Or.inr (Or.inr (Or.inr (Or.inl hs)))) (fun hl => Or.inl (Or.inr (Or.inr (Or.inl hl))))))) hStSpr
      have hSp11r : StackRoom s11 424 := hStSpr.room_after (need := 424) hSp10r
      have hMode1 := bind_loadU64_ok hMode1
      have hOptIm : ∃ s12, TradeCoreCorePost dData mData fLData fSData 192 s11 s12 ∧
          (Program.freeLegIfEmpty fLData slotL >>= fun _ =>
            Program.freeLegIfEmpty fSData slotS >>= fun _ =>
            loadU64 mData MktOff.markPrice >>= fun __do_lift =>
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) s12 = .ok () s' := by
        rcases ite_sol_cases hMode1 with hIm | hSkip
        · rcases ite_sol_cases hIm with hImS | hImL
          · rw [bind_ok_iff] at hImS; rcases hImS with ⟨_, s12, hI, hT⟩
            have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s11 s12 hfS (hSp11r.mono (by omega)) hI
            exact ⟨s12, TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP10_11.2.2.2.2.2.1 hP10_11.2.2.2.2.2.2.1 hA hSt, hT⟩
          · rw [bind_ok_iff] at hImL; rcases hImL with ⟨_, s12, hI, hT⟩
            have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s11 s12 hfL (hSp11r.mono (by omega)) hI
            exact ⟨s12, TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP10_11.2.2.2.2.2.1 hP10_11.2.2.2.2.2.2.1 hA hSt, hT⟩
        · exact ⟨s11, TradeCoreCorePost.refl 192 s11 hP10_11.2.2.2.2.2.1 hP10_11.2.2.2.2.2.2.1, hSkip⟩
      rcases hOptIm with ⟨s12, hP11_12, hMode1⟩
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s13, hFrL, hMode1⟩
      have ⟨hMFrL, hSpFrL, _, _⟩ := kernel_freeLegIfEmpty_spec fLData slotL s12 s13 hfL hIdxL hFrL
      have hP12_13 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP11_12.2.2.2.2.2.1 hP11_12.2.2.2.2.2.2.1
        (memEqOutside_weaken hMFrL fun _ hr => Or.inr (Or.inl (hr.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxL h)))))))))
        (by unfold StackStep; rw [hSpFrL]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s12 s13 0)
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s14, hFrS, hLog⟩
      have ⟨hMFrS, hSpFrS, _, _⟩ := kernel_freeLegIfEmpty_spec fSData slotS s13 s14 hfS hIdxS hFrS
      have hP13_14 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP12_13.2.2.2.2.2.1 hP12_13.2.2.2.2.2.2.1
        (memEqOutside_weaken hMFrS fun _ hr => Or.inr (Or.inr (hr.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxS h)))))))))
        (by unfold StackStep; rw [hSpFrS]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s13 s14 0)
      exact hTailLog s14 (((((((hP08.trans hP8_9).trans hP9_10).trans hP10_11).trans hP11_12).trans hP12_13).trans hP13_14).mono (by omega)) hLog
    · rcases ite_sol_cases hNot01 with hMode23 | hFail
      · -- ===== MODE 2 / 3: Position Hand-Off (OI / rawBasis / ADL bit-for-bit invariant!) =====
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        have hMode23 : (do
            let oiSide ← loadU64 mData (if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)
            let rMktSide ← loadU64 mData (if (mode == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
            SolanaM.require (decide (oiSide > 0) && decide (qty ≤ oiSide)) PErr.invalidParams
            let slotSell ← Program.findLegLoop fLData mid 0
            SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
            Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
            let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side
            SolanaM.require (__do_lift == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr mid
            let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
            SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false false
            let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false false
            let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
            SolanaM.require (decide (rSell > 0) && decide (rMktSide > 0)) PErr.invalidParams
            let capSell ←
              if (oiSide == rMktSide) = true then pure (if rSell < oiSide then rSell else oiSide)
              else do let q ← Math.mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
            SolanaM.require (decide (qty ≤ capSell)) PErr.invalidParams
            let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
            SolanaM.require (decide (rawXfer > 0) && decide (rSell ≥ rawXfer)) PErr.invalidParams
            storeU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis (rSell - rawXfer)
            if (rSell - rawXfer == 0) = true then do
              storeU8 (Program.legPtrAt fLData slotSell) LegOff.side SIDE_FLAT
              Program.subU64At mData MktOff.activeLegs 1
            else pure ()
            Program.syncLegMargins mData fLData slotSell curSlot
            if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice
            else Program.applyExecSpread mData fLData fSData qty execPrice
            let markP ← loadU64 mData MktOff.markPrice
            let __do_lift ← loadU64 mData MktOff.tradeFeeBps
            let fee ← Program.computeMarginReq qty markP __do_lift
            if fee > 0 then do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
              Program.updatePremiumEwma mData qty execPrice markP oiSide fee
            else pure ()
            if (sBuy == SIDE_FLAT) = true then do
              storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT)
              let __do_lift ← loadU64 mData (if (mode == 2) = true then MktOff.kLong else MktOff.kShort)
              storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK __do_lift
              Program.addU64At mData MktOff.activeLegs 1
            else pure ()
            Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
            Program.syncLegMargins mData fSData slotBuy curSlot
            Program.requirePortfolioIm fSData freshCtx curSlot
            if (execPrice != 0 && execPrice != markP) = true then
              if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
                Program.requirePortfolioIm fLData freshCtx curSlot
              else pure ()
            else pure ()
            Program.freeLegIfEmpty fLData slotSell
            let __do_lift ← loadU64 mData MktOff.markPrice
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) sClk = .ok () s' := by
          rcases ite_sol_cases hMode23 with hAct | hWd
          · rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hAct with ⟨_, _, hT⟩; exact hT
          · exact hWd
        have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
        have ⟨hOiPosB, hMode23⟩ := bind_require_ok hMode23
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hOiPosB
        have hOiPos : 0 < (sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)).toNat :=
          UInt64.lt_iff_toNat_lt.mp hOiPosB.1
        have hOpenClk : 0 < (sClk.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (sClk.readU64 (mData + MktOff.rawBasisShort)).toNat := by
          have hAdlClk := hPClk.2.2.2.2.2.2.1
          by_cases hm2 : (mode == 2) = true
          · simp only [hm2, ↓reduceIte] at hOiPos; exact Or.inl (Nat.lt_of_lt_of_le hOiPos hAdlClk.1)
          · simp only [hm2, Bool.false_eq_true, ↓reduceIte] at hOiPos; exact Or.inr (Nat.lt_of_lt_of_le hOiPos hAdlClk.2.1)
        rcases bind_pureM_ok (findLegLoop_pure fLData mid 0) hMode23 with ⟨slotSell, _, hMode23⟩
        have ⟨hSlLt, hMode23⟩ := bind_require_ok hMode23
        have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlLt)
        rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode23 with ⟨_, _, hMode23⟩
        have hMode23 := bind_loadU8_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨slotBuy, s1, hAlloc, hMode23⟩
        have ⟨hIdxBuy, hSp1, hM1⟩ := findOrAllocLegSlot_spec fSData mktKeyPtr mid slotBuy sClk s1 hfS hAlloc
        have hP01 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hPClk.2.2.2.2.2.1 hPClk.2.2.2.2.2.2.1
          (memEqOutside_weaken hM1 fun _ hr => Or.inr (Or.inr (hr.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxBuy h)))))))))
          (by unfold StackStep; rw [hSp1]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep sClk s1 0)
        have hEqM1 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s1.readU64 (mData + o) = sClk.readU64 (mData + o) := fun o hf' =>
          readU64_eq_of_memEqRange (hNW_M o hf') fun x hx =>
            hM1 x (fun hr => not_inSpan_of_spansDisjoint hMFS
              ((hr.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxBuy h)))))) : PflMutableFootprint fSData x).subset_pfl hfS)
              (hm.inSpan_sub hf' hx))
        have hOpen1 : 0 < (s1.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s1.readU64 (mData + MktOff.rawBasisShort)).toNat := by
          rw [hEqM1 MktOff.rawBasisLong (by decide), hEqM1 MktOff.rawBasisShort (by decide)]; exact hOpenClk
        have hMode23 := bind_loadU8_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
        have hSp1r : StackRoom s1 680 := hP01.2.1.room_after (need := 680) hSpClk
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨sfSell, s2, hSetL, hMode23⟩
        have hSL := tradeCorePost_of_settleL dData mData fLData fSData slotSell curSlot sfSell s1 s2
          hd hm hfL hIdxSell hDM hDFL hMFL (hSp1r.mono (by omega)) hP01.2.2.2.2.2.1 hP01.2.2.2.2.2.2.1 (Or.inr hOpen1) hSetL
        have hSp2r : StackRoom s2 624 := hSL.1.2.1.room_after (need := 624) hSp1r
        have hOpen2 : 0 < (s2.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s2.readU64 (mData + MktOff.rawBasisShort)).toNat := by
          rw [hSL.2.2.2.1, hSL.2.2.2.2.1]; exact hOpen1
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨sfBuy, s3, hSetS, hMode23⟩
        have hSS := tradeCorePost_of_settleL dData mData fSData fLData slotBuy curSlot sfBuy s2 s3
          hd hm hfS hIdxBuy hDM hDFS hMFS (hSp2r.mono (by omega)) hSL.1.2.2.2.2.2.1 hSL.1.2.2.2.2.2.2.1 (Or.inr hOpen2) hSetS
        have hP03 := (hP01.trans hSL.1).trans hSS.1.symm_pfl
        have hSp3r : StackRoom s3 568 := hSS.1.2.1.room_after (need := 568) hSp2r
        have hMode23 := bind_loadU64_ok hMode23; have ⟨_, hMode23⟩ := bind_require_ok hMode23
        have hCap23 : ∀ (k : UInt64 → SolanaM Unit),
            (if (sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort) ==
                 sClk.readU64 (mData + if (mode == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)) = true
             then pure (if s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) <
                  sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)
                then s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)
                else sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)) >>= k
             else Math.mulDiv64Ceil (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis))
                  (sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort))
                  (sClk.readU64 (mData + if (mode == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)) >>=
                fun q => pure (if q < sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)
                  then q else sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)) >>= k) s3 = .ok () s' →
            ∃ capSell s4, AccMemUnchanged s3 s4 ∧ StackStep s3 s4 8 ∧ k capSell s4 = .ok () s' := fun k hC => by
          rcases ite_sol_cases hC with hE | hM
          · rw [bind_ok_iff] at hE; rcases hE with ⟨c, st1, hP, hK⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs1⟩; subst st1
            exact ⟨c, s3, AccMemUnchanged.refl s3, StackStep.refl s3 8, hK⟩
          · rw [bind_ok_iff] at hM; rcases hM with ⟨q, sq, hCeil, hM⟩
            rw [bind_ok_iff] at hM; rcases hM with ⟨c, st1, hP, hK⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs1⟩; subst st1
            have ⟨_, _, _, _, _, hStq, hAccq, _, _⟩ := MathSpecs.mulDiv64Ceil_full_spec _ _ _ q s3 sq (hSp3r.mono (by omega)) hCeil
            exact ⟨c, sq, hAccq, hStq, hK⟩
        rcases hCap23 _ hMode23 with ⟨capSell, s4, hA34, hSt34, hMode23⟩
        have hP34 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP03.2.2.2.2.2.1 hP03.2.2.2.2.2.2.1 hA34 hSt34
        have hSp4r : StackRoom s4 560 := hSt34.room_after (need := 560) hSp3r
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨rawXfer, s5, hRed, hMode23⟩
        have ⟨hA5, hSt5, _⟩ := proportionalRawRedU64_spec qty _ _ _ rawXfer s4 s5 (hSp4r.mono (by omega)) hRed
        have hP45 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP34.2.2.2.2.2.1 hP34.2.2.2.2.2.2.1 hA5 hSt5
        have hSp5r : StackRoom s5 552 := hSt5.room_after (need := 552) hSp4r
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s5a, hWrb, hMode23⟩; rw [storeU64_ok_iff] at hWrb
        have hLpSell := legPtrAt_spanValid hfL hIdxSell
        have hP5_5a : TradeCoreCorePost dData mData fLData fSData 0 s5 s5a :=
          TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP45.2.2.2.2.2.1 hP45.2.2.2.2.2.2.1
            (fun x hx => by
              rw [hWrb]
              exact mem_writeU64_outside_span s5 _ x _ (hLpSell.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
                (fun h => hx (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxSell (hLpSell.inSpan_sub (by decide) h)))))))))))
            (by unfold StackStep; rw [hWrb, writeU64_stackSp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
        -- Helper for single `activeLegs` ± 1 + leg store
        have hActiveLegStep : ∀ (fX : Ptr) (hfX : PflPtrValid fX)
            (hDFX : spansDisjoint dData DexOff.size fX PflOff.size) (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
            (st st1 : SvmState),
            st1.stackSp = st.stackSp →
            memEqOutside st1.mem st.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ PflMutableFootprint fX x) →
            SvmMktNoBankruptcyNoAdl mData st → SvmMktAdlProRataInv mData st →
            TradeCoreCorePost dData mData fX (if fX = fLData then fSData else fLData) 0 st st1 := by
          intro fX hfX hDFX hMFX st st1 hSp' hMem1 hNb' hAdl'
          have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → st1.readU64 (dData + o) = st.readU64 (dData + o) := fun o hf' =>
            readU64_eq_of_memEqRange (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 fun x hx =>
              hMem1 x (by rintro (h | h); exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h; exact not_inSpan_of_spansDisjoint hDFX (h.subset_pfl hfX) (hd.inSpan_sub hf' hx))
          have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
              ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
              st1.readU64 (mData + o) = st.readU64 (mData + o) := fun o hf' hdj =>
            readU64_eq_of_memEqRange (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1 fun x hx =>
              hMem1 x (by rintro (h | h); exact spanValid_field_disj hm hf' (by decide) hdj hx h; exact not_inSpan_of_spansDisjoint hMFX (h.subset_pfl hfX) (hm.inSpan_sub hf' hx))
          have hEqDef : st1.readU8 (mData + MktOff.deficitMode) = st.readU8 (mData + MktOff.deficitMode) := by
            have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) := ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
            exact hMem1 _ (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h; exact not_inSpan_of_spansDisjoint hMFX (h.subset_pfl hfX) (hm.inSpan_sub (by decide) hInM))
          have hEqMax : st1.readU16 (mData + MktOff.maxFrontBps) = st.readU16 (mData + MktOff.maxFrontBps) :=
            DoStep.readU16_eq_of_mem_eq_outside (hm.off_noWrap (off := MktOff.maxFrontBps) (w := 2) (by decide) (by decide)).2.1 hMem1 fun x hx hr => by
              rcases hr with h | h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact not_inSpan_of_spansDisjoint hMFX (h.subset_pfl hfX) (hm.inSpan_sub (by decide) hx)
          have hMI := hEqM MktOff.insurance (by decide) (by decide)
          have hMF := hEqM MktOff.insFronted (by decide) (by decide)
          have hDI := hEqD DexOff.totalInsurance (by decide)
          have hNav : (st1.readU64 (mData + MktOff.insurance)).toNat + (st1.readU64 (mData + MktOff.insFronted)).toNat =
              (st.readU64 (mData + MktOff.insurance)).toNat + (st.readU64 (mData + MktOff.insFronted)).toNat := by rw [hMI, hMF]
          have hDNav : (st1.readU64 (dData + DexOff.totalInsurance)).toNat + (st1.readU64 (mData + MktOff.insFronted)).toNat =
              (st.readU64 (dData + DexOff.totalInsurance)).toNat + (st.readU64 (mData + MktOff.insFronted)).toNat := by rw [hDI, hMF]
          have hFr := svmMktFrontingInv_of_fields_eq hEqMax hMI hMF
          exact ⟨memEqOutside_weaken hMem1 (fun _ hr => Or.inr (Or.inr (Or.inr (Or.inr (hr.elim
              (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
              (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))),
            by unfold StackStep; rw [hSp']; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
            by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide), hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
            ⟨hNav, hDNav, hEqMax, hFr, fronting_zero_preserves_ins hNav hDNav hEqMax hFr,
             by rw [hEqM MktOff.rewardAccrued (by decide) (by decide)]; exact Nat.le_refl _,
             by rw [hEqD DexOff.totalRewards (by decide)]; exact Nat.le_refl _⟩,
            fun h0 => by rw [hEqDef]; exact h0,
            fun h0 => by
              rw [hEqDef] at h0; rw [hEqM MktOff.oiLong (by decide) (by decide), hEqM MktOff.oiShort (by decide) (by decide),
                  hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
                  hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact hNb' h0,
            by unfold SvmMktAdlProRataInv at hAdl' ⊢
               rw [hEqM MktOff.oiLong (by decide) (by decide), hEqM MktOff.oiShort (by decide) (by decide),
                   hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
                   hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact hAdl',
            ⟨0, 0, 0, by rw [hEqM MktOff.totalPosPnl (by decide) (by decide), hEqM MktOff.realizedPool (by decide) (by decide), hMF]; omega⟩⟩
        have hAfterClr : ∃ s6, TradeCoreCorePost dData mData fLData fSData 0 s5a s6 ∧
            (do
              Program.syncLegMargins mData fLData slotSell curSlot
              if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice
              else Program.applyExecSpread mData fLData fSData qty execPrice
              let markP ← loadU64 mData MktOff.markPrice
              let __do_lift ← loadU64 mData MktOff.tradeFeeBps
              let fee ← Program.computeMarginReq qty markP __do_lift
              if fee > 0 then do
                let cBuy ← loadU64 fSData PflOff.capital
                SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cBuy - fee)
                Program.creditTradeFee dData mData fee
                Program.updatePremiumEwma mData qty execPrice markP (sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)) fee
              if (s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) == SIDE_FLAT) = true then do
                storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT)
                let __do_lift ← loadU64 mData (if (mode == 2) = true then MktOff.kLong else MktOff.kShort)
                storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK __do_lift
                Program.addU64At mData MktOff.activeLegs 1
              Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
              Program.syncLegMargins mData fSData slotBuy curSlot
              Program.requirePortfolioIm fSData freshCtx curSlot
              if (execPrice != 0 && execPrice != markP) = true then
                if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
                  Program.requirePortfolioIm fLData freshCtx curSlot
              Program.freeLegIfEmpty fLData slotSell
              let __do_lift ← loadU64 mData MktOff.markPrice
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) s6 = .ok () s' := by
          rcases ite_sol_cases hMode23 with hT | hF
          · rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, hW, hT⟩; rw [storeU8_ok_iff] at hW; subst sa
            rw [bind_ok_iff] at hT; rcases hT with ⟨_, s6, hSub, hT⟩
            have ⟨hMA, hSpA, _⟩ := subU64At_step hm (by decide) hSub
            have hP := hActiveLegStep fLData hfL hDFL hMFL s5a s6 (by rw [hSpA, writeU8_stackSp]) (fun x hx => by
              rw [hMA x (fun h => hx (Or.inl h)),
                  mem_writeU8_outside _ _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxSell (hLpSell.inSpan_sub (by decide) h)))))))))])
              hP5_5a.2.2.2.2.2.1 hP5_5a.2.2.2.2.2.2.1
            simp only [↓reduceIte] at hP; exact ⟨s6, hP, hT⟩
          · exact ⟨s5a, TradeCoreCorePost.refl 0 s5a hP5_5a.2.2.2.2.2.1 hP5_5a.2.2.2.2.2.2.1, hF⟩
        rcases hAfterClr with ⟨s6, hP5a_6, hMode23⟩
        have hP06 := (((hP03.trans hP34).trans hP45).trans hP5_5a).trans hP5a_6
        have hSp6r : StackRoom s6 552 := (hP5_5a.2.1.trans hP5a_6.2.1).room_after (need := 552) hSp5r
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s7, hSyL, hMode23⟩
        have ⟨hMSyL, hStSyL, _⟩ := kernel_syncLegMargins_spec mData fLData slotSell curSlot s6 s7 hfL hIdxSell (hSp6r.mono (by omega)) hSyL
        have hP6_7 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP06.2.2.2.2.2.1 hP06.2.2.2.2.2.2.1
          (memEqOutside_weaken hMSyL fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdxSell hp)))) hStSyL
        have hSp7r : StackRoom s7 512 := hStSyL.room_after (need := 512) hSp6r
        have hAfterSpr : ∃ s8, TradeCoreCorePost dData mData fLData fSData 16 s7 s8 ∧
            (do
              let markP ← loadU64 mData MktOff.markPrice
              let __do_lift ← loadU64 mData MktOff.tradeFeeBps
              let fee ← Program.computeMarginReq qty markP __do_lift
              if fee > 0 then do
                let cBuy ← loadU64 fSData PflOff.capital
                SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cBuy - fee)
                Program.creditTradeFee dData mData fee
                Program.updatePremiumEwma mData qty execPrice markP (sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)) fee
              if (s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) == SIDE_FLAT) = true then do
                storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT)
                let __do_lift ← loadU64 mData (if (mode == 2) = true then MktOff.kLong else MktOff.kShort)
                storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK __do_lift
                Program.addU64At mData MktOff.activeLegs 1
              Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
              Program.syncLegMargins mData fSData slotBuy curSlot
              Program.requirePortfolioIm fSData freshCtx curSlot
              if (execPrice != 0 && execPrice != markP) = true then
                if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
                  Program.requirePortfolioIm fLData freshCtx curSlot
              Program.freeLegIfEmpty fLData slotSell
              let __do_lift ← loadU64 mData MktOff.markPrice
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) s8 = .ok () s' := by
          rcases ite_sol_cases hMode23 with hS2 | hS3
          · rw [bind_ok_iff] at hS2; rcases hS2 with ⟨_, s8, hSpr, hT⟩
            have ⟨hM, hSt, _, _⟩ := kernel_applyExecSpread_spec mData fSData fLData qty execPrice true s7 s8 hfS hfL (spansDisjoint_symm hLS) (hSp7r.mono (by omega)) hSpr
            exact ⟨s8, TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP6_7.2.2.2.2.2.1 hP6_7.2.2.2.2.2.2.1
              (memEqOutside_weaken hM fun _ h => h.elim Or.inl (fun hp => Or.inr (hp.elim (fun hs => Or.inr (Or.inr (Or.inr (Or.inl hs)))) (fun hl => Or.inl (Or.inr (Or.inr (Or.inl hl))))))) hSt, hT⟩
          · rw [bind_ok_iff] at hS3; rcases hS3 with ⟨_, s8, hSpr, hT⟩
            have ⟨hM, hSt, _, _⟩ := kernel_applyExecSpread_spec mData fLData fSData qty execPrice true s7 s8 hfL hfS hLS (hSp7r.mono (by omega)) hSpr
            exact ⟨s8, TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP6_7.2.2.2.2.2.1 hP6_7.2.2.2.2.2.2.1
              (memEqOutside_weaken hM fun _ h => h.elim Or.inl (fun hp => Or.inr (hp.elim (fun hl => Or.inl (Or.inr (Or.inr (Or.inl hl)))) (fun hs => Or.inr (Or.inr (Or.inr (Or.inl hs))))))) hSt, hT⟩
        rcases hAfterSpr with ⟨s8, hP7_8, hMode23⟩
        have hSp8r : StackRoom s8 496 := hP7_8.2.1.room_after (need := 496) hSp7r
        have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨fee, s9, hFee, hMode23⟩
        have ⟨_, hA9, hSt9⟩ := computeMarginReq_spec qty _ _ fee s8 s9 (hSp8r.mono (by omega)) hFee
        have hP8_9 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP7_8.2.2.2.2.2.1 hP7_8.2.2.2.2.2.2.1 hA9 hSt9
        have hP09 := ((hP06.trans hP6_7).trans hP7_8).trans hP8_9
        have hSp9r : StackRoom s9 480 := hSt9.room_after (need := 480) hSp8r
        -- Optional buyer fee block
        have hAfterFee23 : ∃ s10, TradeCoreCorePost dData mData fLData fSData 32 s9 s10 ∧
            (do
              if (s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) == SIDE_FLAT) = true then do
                storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT)
                let __do_lift ← loadU64 mData (if (mode == 2) = true then MktOff.kLong else MktOff.kShort)
                storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK __do_lift
                Program.addU64At mData MktOff.activeLegs 1
              Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
              Program.syncLegMargins mData fSData slotBuy curSlot
              Program.requirePortfolioIm fSData freshCtx curSlot
              if (execPrice != 0 && execPrice != s8.readU64 (mData + MktOff.markPrice)) = true then
                if ((mode == 2 && decide (execPrice < s8.readU64 (mData + MktOff.markPrice))) || (mode == 3 && decide (execPrice > s8.readU64 (mData + MktOff.markPrice)))) = true then
                  Program.requirePortfolioIm fLData freshCtx curSlot
              Program.freeLegIfEmpty fLData slotSell
              let __do_lift ← loadU64 mData MktOff.markPrice
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) s10 = .ok () s' := by
          rcases ite_sol_cases hMode23 with hPos | hZero
          · rw [bind_ok_iff] at hPos; rcases hPos with ⟨cBuy, sa0, hL1, hPos⟩; rw [loadU64_ok_iff] at hL1; rcases hL1 with ⟨rfl, hsa0⟩; subst sa0
            have ⟨hReqF, hPos⟩ := bind_require_ok hPos
            rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa, hStS, hPos⟩; rw [storeU64_ok_iff] at hStS
            rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sb, hCred, hPos⟩
            rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, s10, hEwma, hTail⟩
            have hBlkOk : (if false then do
                let cL ← loadU64 fLData PflOff.capital
                let cS ← loadU64 fSData PflOff.capital
                SolanaM.require (cL ≥ fee && cS ≥ fee) PErr.insufficientFunds
                storeU64 fLData PflOff.capital (cL - fee)
                storeU64 fSData PflOff.capital (cS - fee)
                Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
                Program.updatePremiumEwma mData qty execPrice (s8.readU64 (mData + MktOff.markPrice)) (sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)) fee
              else do
                let cBuy ← loadU64 fSData PflOff.capital
                SolanaM.require (cBuy ≥ fee) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cBuy - fee)
                Program.creditTradeFee dData mData fee
                Program.updatePremiumEwma mData qty execPrice (s8.readU64 (mData + MktOff.markPrice)) (sClk.readU64 (mData + if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)) fee) s9 = .ok () s10 := by
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, loadU64_ok_iff, require_ok_iff, storeU64_ok_iff]
              exact ⟨_, s9, ⟨rfl, rfl⟩, (), s9, ⟨hReqF, rfl⟩, (), sa, hStS, (), sb, hCred, hEwma⟩
            exact ⟨s10, tradeCorePost_of_feeBlock dData mData fLData fSData qty execPrice _ _ fee false s9 s10
              hd hm hfL hfS hDM hDFL hDFS hMFL hMFS (hSp9r.mono (by omega)) hP09.2.2.2.2.2.1 hP09.2.2.2.2.2.2.1 hBlkOk, hTail⟩
          · exact ⟨s9, TradeCoreCorePost.refl 32 s9 hP09.2.2.2.2.2.1 hP09.2.2.2.2.2.2.1, hZero⟩
        rcases hAfterFee23 with ⟨s10, hP9_10, hMode23⟩
        have hSp10r : StackRoom s10 448 := hP9_10.2.1.room_after (need := 448) hSp9r
        -- Optional buyer flat-leg init
        have hNeSL : fSData ≠ fLData := fun h => by
          subst h; exact not_inSpan_of_spansDisjoint hLS (⟨Nat.le_refl _, by have : PflOff.size.toNat = 976 := rfl; omega⟩ : inSpan fSData PflOff.size fSData) ⟨Nat.le_refl _, by have : PflOff.size.toNat = 976 := rfl; omega⟩
        have hAfterBuyInit : ∃ s11, TradeCoreCorePost dData mData fLData fSData 0 s10 s11 ∧
            (do
              Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
              Program.syncLegMargins mData fSData slotBuy curSlot
              Program.requirePortfolioIm fSData freshCtx curSlot
              if (execPrice != 0 && execPrice != s8.readU64 (mData + MktOff.markPrice)) = true then
                if ((mode == 2 && decide (execPrice < s8.readU64 (mData + MktOff.markPrice))) || (mode == 3 && decide (execPrice > s8.readU64 (mData + MktOff.markPrice)))) = true then
                  Program.requirePortfolioIm fLData freshCtx curSlot
              Program.freeLegIfEmpty fLData slotSell
              let __do_lift ← loadU64 mData MktOff.markPrice
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) s11 = .ok () s' := by
          rcases ite_sol_cases hMode23 with hT | hF
          · rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, hW1, hT⟩; rw [storeU8_ok_iff] at hW1; subst sa
            have hT := bind_loadU64_ok hT
            rw [bind_ok_iff] at hT; rcases hT with ⟨_, sb, hW2, hT⟩; rw [storeU64_ok_iff] at hW2; subst sb
            rw [bind_ok_iff] at hT; rcases hT with ⟨_, s11, hAddA, hTail⟩
            have ⟨hMA, hSpA, _⟩ := addU64At_step hm (by decide) hAddA
            have hLpBuy := legPtrAt_spanValid hfS hIdxBuy
            have hP := hActiveLegStep fSData hfS hDFS hMFS s10 s11 (by rw [hSpA, writeU64_stackSp, writeU8_stackSp]) (fun x hx => by
              rw [hMA x (fun h => hx (Or.inl h)),
                  mem_writeU64_outside_span _ _ x _ (hLpBuy.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1
                    (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxBuy (hLpBuy.inSpan_sub (by decide) h))))))))),
                  mem_writeU8_outside s10 _ x _ (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxBuy (hLpBuy.inSpan_sub (by decide) h)))))))))] )
              hP9_10.2.2.2.2.2.1 hP9_10.2.2.2.2.2.2.1
            simp only [hNeSL, ↓reduceIte] at hP; exact ⟨s11, hP.symm_pfl, hTail⟩
          · exact ⟨s10, TradeCoreCorePost.refl 0 s10 hP9_10.2.2.2.2.2.1 hP9_10.2.2.2.2.2.2.1, hF⟩
        rcases hAfterBuyInit with ⟨s11, hP10_11, hMode23⟩
        have hSp11r : StackRoom s11 448 := hP10_11.2.1.room_after (need := 448) hSp10r
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s12, hAddRB, hMode23⟩
        have hLpBuy := legPtrAt_spanValid hfS hIdxBuy
        have ⟨hMRB, hSpRB, _⟩ := addU64At_step hLpBuy (by decide) hAddRB
        have hP11_12 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP10_11.2.2.2.2.2.1 hP10_11.2.2.2.2.2.2.1
          (memEqOutside_weaken hMRB fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxBuy (hLpBuy.inSpan_sub (by decide) h)))))))))
          (by unfold StackStep; rw [hSpRB]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s11 s12 0)
        have hSp12r : StackRoom s12 448 := hP11_12.2.1.room_after (need := 448) hSp11r
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s13, hSyS, hMode23⟩
        have ⟨hMSyS, hStSyS, _⟩ := kernel_syncLegMargins_spec mData fSData slotBuy curSlot s12 s13 hfS hIdxBuy (hSp12r.mono (by omega)) hSyS
        have hP12_13 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP11_12.2.2.2.2.2.1 hP11_12.2.2.2.2.2.2.1
          (memEqOutside_weaken hMSyS fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inr (syncLegFootprint_sub_pflMut hfS hIdxBuy hp)))) hStSyS
        have hSp13r : StackRoom s13 408 := hStSyS.room_after (need := 408) hSp12r
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s14, hImS, hMode23⟩
        have ⟨hAImS, hStImS, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s13 s14 hfS (hSp13r.mono (by omega)) hImS
        have hP13_14 := TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP12_13.2.2.2.2.2.1 hP12_13.2.2.2.2.2.2.1 hAImS hStImS
        have hSp14r : StackRoom s14 216 := hStImS.room_after (need := 216) hSp13r
        have hAfterOptImL : ∃ s15, TradeCoreCorePost dData mData fLData fSData 192 s14 s15 ∧
            (Program.freeLegIfEmpty fLData slotSell >>= fun _ =>
              loadU64 mData MktOff.markPrice >>= fun __do_lift =>
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) s15 = .ok () s' := by
          rcases ite_sol_cases hMode23 with h1 | h0
          · rcases ite_sol_cases h1 with hI | h0'
            · rw [bind_ok_iff] at hI; rcases hI with ⟨_, s15, hImL, hTail⟩
              have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s14 s15 hfL (hSp14r.mono (by omega)) hImL
              exact ⟨s15, TradeCoreCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP13_14.2.2.2.2.2.1 hP13_14.2.2.2.2.2.2.1 hA hSt, hTail⟩
            · exact ⟨s14, TradeCoreCorePost.refl 192 s14 hP13_14.2.2.2.2.2.1 hP13_14.2.2.2.2.2.2.1, h0'⟩
          · exact ⟨s14, TradeCoreCorePost.refl 192 s14 hP13_14.2.2.2.2.2.1 hP13_14.2.2.2.2.2.2.1, h0⟩
        rcases hAfterOptImL with ⟨s15, hP14_15, hMode23⟩
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s16, hFrL, hLog⟩
        have ⟨hMFrL, hSpFrL, _, _⟩ := kernel_freeLegIfEmpty_spec fLData slotSell s15 s16 hfL hIdxSell hFrL
        have hP15_16 := TradeCoreCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP14_15.2.2.2.2.2.1 hP14_15.2.2.2.2.2.2.1
          (memEqOutside_weaken hMFrL fun _ hr => Or.inr (Or.inl (hr.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxSell h)))))))))
          (by unfold StackStep; rw [hSpFrL]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s15 s16 0)
        exact hTailLog s16 (((((((hP09.trans hP9_10).trans hP10_11).trans hP11_12).trans hP12_13).trans hP13_14).trans hP14_15).trans hP15_16 |>.mono (by omega)) hLog
      · rw [bind_ok_iff] at hFail; rcases hFail with ⟨_, _, hErr, _⟩
        unfold SolanaM.fail at hErr; cases hErr

/-- Compositional spec of `Program.tradeNettedCore` (Mode 4 atomic auto-netting + flip):
    composes up to 3 `kernel_tradeCore_core_spec` calls plus `legCloseCapU64` and stack-local `subArgs`,
    preserving `TradeCoreCorePost` (4-bucket conservation, insurance monotonicity, S1(a), ADL pro-rata,
    and P4 pure-`Nat` value conservation) across the entire atomic netted trade! -/
theorem kernel_tradeNettedCore_core_spec (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232)
    (hNb : SvmMktNoBankruptcyNoAdl mData s)
    (hAdl : SvmMktAdlProRataInv mData s)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    TradeCoreCorePost dData mData fBuyer fSeller 2232 s s' := by
  have hStackWrite : ∀ (subArgs off : UInt64) (w : UInt64) (st : SvmState),
      subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + w.toNat ≤ 40 → 0 < w.toNat →
      ∀ x : UInt64, inSpan (subArgs + off) w x → x.toNat < STACK_MEM_HI.toNat := by
    intro subArgs off w st hSub hFit hw x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hAdd : (subArgs + off).toNat = subArgs.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx; rw [hAdd] at hx; omega
  have hStackStore64 : ∀ (subArgs off v : UInt64) (st : SvmState),
      subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 8 ≤ 40 →
      AccMemUnchanged st (st.writeU64 (subArgs + off) v) := by
    intro subArgs off v st hSub hFit x hx
    have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hNW : (subArgs + off).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]; omega
    exact mem_writeU64_outside_span st (subArgs + off) x v hNW fun hin =>
      hx (hStackWrite subArgs off 8 st hSub hFit (by decide) x hin)
  have hStackStore8 : ∀ (subArgs off : UInt64) (v : UInt8) (st : SvmState),
      subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat → off.toNat + 1 ≤ 40 →
      AccMemUnchanged st (st.writeU8 (subArgs + off) v) := by
    intro subArgs off v st hSub hFit x hx
    exact mem_writeU8_outside st (subArgs + off) x v fun hin =>
      hx (hStackWrite subArgs off 1 st hSub hFit (by decide) x hin)
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU64_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩
  have ⟨hA1, hSt1⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCB
  have hP01 := TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hNb hAdl hA1 hSt1
  have hSp1r : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have ⟨hA2, hSt2⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1r.mono (by omega)) hCS
  have hP12 := TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hP01.2.2.2.2.2.1 hP01.2.2.2.2.2.2.1 hA2 hSt2
  have hP02 := hP01.trans hP12
  have hSp2r : StackRoom s2 2216 := hSt2.room_after (need := 2216) hSp1r
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAlloc, hok⟩
  rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hs3a⟩; subst s3a
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign40] at hSubEq; subst hSubEq
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSubNat : (s2.stackSp - 40).toNat = s2.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by have := hSp2r.1; omega), h40]
  have hSubBound : (s2.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSp2r.1; have := hSp2r.2; omega
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  have hA23 : AccMemUnchanged s2 s3 := by
    have h1 : AccMemUnchanged s2 s3b := by
      rw [hW1]; exact (AccMemUnchanged.refl s2).trans (hStackStore64 (s2.stackSp - 40) 0 _ _ hSubBound (by decide))
    have h2 : AccMemUnchanged s3b s3c := by
      rw [hW2]; exact hStackStore64 (s2.stackSp - 40) 24 _ s3b hSubBound (by decide)
    have h3 : AccMemUnchanged s3c s3 := by
      rw [hW3]; exact hStackStore64 (s2.stackSp - 40) 32 _ s3c hSubBound (by decide)
    exact (h1.trans h2).trans h3
  have hSt23 : StackStep s2 s3 40 := by
    have hSpEq : s3.stackSp = s2.stackSp - 40 := by rw [hW3, hW2, hW1]; rfl
    unfold StackStep; rw [hSpEq, hSubNat]; have := hSp2r.1; omega
  have hP23 := TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hP02.2.2.2.2.2.1 hP02.2.2.2.2.2.2.1 hA23 hSt23
  have hP03 := hP02.trans hP23
  have hSp3r : StackRoom s3 2176 := hSt23.room_after (need := 2176) hSp2r
  -- Final phase 3 helper: `if rem2 > 0 then storeU64 8 0 >> storeU64 16 rem2 >> tradeCore fBuyer fSeller else pure ()`
  have hPhase3 : ∀ (rem2 : UInt64) (st : SvmState),
      TradeCoreCorePost dData mData fBuyer fSeller 1512 s st →
      StackRoom st 720 →
      (if rem2 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0
        storeU64 (s2.stackSp - 40) 16 rem2
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
      else pure ()) st = .ok () s' →
      TradeCoreCorePost dData mData fBuyer fSeller 2232 s s' := fun rem2 st hPst hSpSt hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sa, hW1, hPos⟩; rw [storeU64_ok_iff] at hW1
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨_, sb, hW2, hTC⟩; rw [storeU64_ok_iff] at hW2
      have hA : AccMemUnchanged st sb := by
        have h1 : AccMemUnchanged st sa := by rw [hW1]; exact hStackStore64 _ 8 0 st hSubBound (by decide)
        have h2 : AccMemUnchanged sa sb := by rw [hW2]; exact hStackStore64 _ 16 rem2 sa hSubBound (by decide)
        exact h1.trans h2
      have hStW : StackStep st sb 0 := by
        have hSpEq : sb.stackSp = st.stackSp := by rw [hW2, hW1]; rfl
        unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      have hPa := TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPst.2.2.2.2.2.1 hPst.2.2.2.2.2.2.1 hA hStW
      have hP0b := hPst.trans hPa
      have hPTC := kernel_tradeCore_core_spec dData mData fBuyer fSeller (s2.stackSp - 40) sb s'
        hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (hStW.room_after (need := 720) hSpSt) hP0b.2.2.2.2.2.1 hP0b.2.2.2.2.2.2.1 hTC
      exact (hP0b.trans hPTC).mono (by omega)
    · rw [pure_ok_iff] at hZero; rcases hZero with ⟨_, hs'⟩; subst s'
      exact hPst.mono (by omega)
  -- Phase 2 helper: optional hand-off (`mode 2` or `mode 3`) followed by `hPhase3`
  have hPhase2 : ∀ (rem1 : UInt64) (st : SvmState),
      TradeCoreCorePost dData mData fBuyer fSeller 776 s st →
      StackRoom st 1456 →
      (if rem1 > 0 then do
        let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
        let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
        if remS > 0 then do
          storeU64 (s2.stackSp - 40) 8 2
          storeU64 (s2.stackSp - 40) 16 (if rem1 < remS then rem1 else remS)
          Program.tradeCore dData mData fSeller fBuyer (s2.stackSp - 40)
          if rem1 - (if rem1 < remS then rem1 else remS) > 0 then do
            storeU64 (s2.stackSp - 40) 8 0
            storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remS then rem1 else remS))
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          else pure ()
        else if remB > 0 then do
          storeU64 (s2.stackSp - 40) 8 3
          storeU64 (s2.stackSp - 40) 16 (if rem1 < remB then rem1 else remB)
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          if rem1 - (if rem1 < remB then rem1 else remB) > 0 then do
            storeU64 (s2.stackSp - 40) 8 0
            storeU64 (s2.stackSp - 40) 16 (rem1 - (if rem1 < remB then rem1 else remB))
            Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
          else pure ()
        else if rem1 > 0 then do
          storeU64 (s2.stackSp - 40) 8 0
          storeU64 (s2.stackSp - 40) 16 rem1
          Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
        else pure ()
      else if rem1 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0
        storeU64 (s2.stackSp - 40) 16 rem1
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
      else pure ()) st = .ok () s' →
      TradeCoreCorePost dData mData fBuyer fSeller 2232 s s' := fun rem1 st hPst hSpSt hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨remS, sa, hRS, hPos⟩
      have ⟨hAa, hSta⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS st sa (hSpSt.mono (by omega)) hRS
      have hPsa := hPst.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPst.2.2.2.2.2.1 hPst.2.2.2.2.2.2.1 hAa hSta)
      have hSpa : StackRoom sa 1448 := hSta.room_after (need := 1448) hSpSt
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨remB, sb, hRB, hPos⟩
      have ⟨hAb, hStb⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sa sb (hSpa.mono (by omega)) hRB
      have hPsb := hPsa.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPsa.2.2.2.2.2.1 hPsa.2.2.2.2.2.2.1 hAb hStb)
      have hSpb : StackRoom sb 1440 := hStb.room_after (need := 1440) hSpa
      rcases ite_sol_cases hPos with hS | hNotS
      · rw [bind_ok_iff] at hS; rcases hS with ⟨_, sc, hW1, hS⟩; rw [storeU64_ok_iff] at hW1
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, sd, hW2, hS⟩; rw [storeU64_ok_iff] at hW2
        rw [bind_ok_iff] at hS; rcases hS with ⟨_, se, hTC, hTail⟩
        have hAw : AccMemUnchanged sb sd := by
          have h1 : AccMemUnchanged sb sc := by rw [hW1]; exact hStackStore64 _ 8 2 sb hSubBound (by decide)
          have h2 : AccMemUnchanged sc sd := by rw [hW2]; exact hStackStore64 _ 16 _ sc hSubBound (by decide)
          exact h1.trans h2
        have hStW : StackStep sb sd 0 := by
          have hSpEq : sd.stackSp = sb.stackSp := by rw [hW2, hW1]; rfl
          unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        have hPsd := hPsb.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPsb.2.2.2.2.2.1 hPsb.2.2.2.2.2.2.1 hAw hStW)
        have hSpd : StackRoom sd 1440 := hStW.room_after (need := 1440) hSpb
        have hPTC := (kernel_tradeCore_core_spec dData mData fSeller fBuyer (s2.stackSp - 40) sd se
          hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (hSpd.mono (by omega)) hPsd.2.2.2.2.2.1 hPsd.2.2.2.2.2.2.1 hTC).symm_pfl
        have hPse : TradeCoreCorePost dData mData fBuyer fSeller 1512 s se := (hPsd.trans hPTC).mono (by omega)
        exact hPhase3 _ se hPse (hPTC.2.1.room_after (need := 720) hSpd) hTail
      · rcases ite_sol_cases hNotS with hB | hSkip
        · rw [bind_ok_iff] at hB; rcases hB with ⟨_, sc, hW1, hB⟩; rw [storeU64_ok_iff] at hW1
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, sd, hW2, hB⟩; rw [storeU64_ok_iff] at hW2
          rw [bind_ok_iff] at hB; rcases hB with ⟨_, se, hTC, hTail⟩
          have hAw : AccMemUnchanged sb sd := by
            have h1 : AccMemUnchanged sb sc := by rw [hW1]; exact hStackStore64 _ 8 3 sb hSubBound (by decide)
            have h2 : AccMemUnchanged sc sd := by rw [hW2]; exact hStackStore64 _ 16 _ sc hSubBound (by decide)
            exact h1.trans h2
          have hStW : StackStep sb sd 0 := by
            have hSpEq : sd.stackSp = sb.stackSp := by rw [hW2, hW1]; rfl
            unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          have hPsd := hPsb.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPsb.2.2.2.2.2.1 hPsb.2.2.2.2.2.2.1 hAw hStW)
          have hSpd : StackRoom sd 1440 := hStW.room_after (need := 1440) hSpb
          have hPTC := kernel_tradeCore_core_spec dData mData fBuyer fSeller (s2.stackSp - 40) sd se
            hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (hSpd.mono (by omega)) hPsd.2.2.2.2.2.1 hPsd.2.2.2.2.2.2.1 hTC
          have hPse : TradeCoreCorePost dData mData fBuyer fSeller 1512 s se := (hPsd.trans hPTC).mono (by omega)
          exact hPhase3 _ se hPse (hPTC.2.1.room_after (need := 720) hSpd) hTail
        · exact hPhase3 rem1 sb (hPsb.mono (by omega)) (hSpb.mono (by omega)) hSkip
    · exact hPhase3 rem1 st (hPst.mono (by omega)) (hSpSt.mono (by omega)) hZero
  -- Phase 1: optional `cBoth > 0` (`mode 1` close) followed by `hPhase2`
  rcases ite_sol_cases hok with hBoth | hNoBoth
  · rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4a, hW1, hBoth⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4b, hW2, hBoth⟩; rw [storeU8_ok_iff] at hW2
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4c, hW3, hBoth⟩; rw [storeU64_ok_iff] at hW3
    rw [bind_ok_iff] at hBoth; rcases hBoth with ⟨_, s4, hTC1, hTail⟩
    have hAw : AccMemUnchanged s3 s4c := by
      have h1 : AccMemUnchanged s3 s4a := by rw [hW1]; exact hStackStore64 _ 8 1 s3 hSubBound (by decide)
      have h2 : AccMemUnchanged s4a s4b := by rw [hW2]; exact hStackStore8 _ 9 _ s4a hSubBound (by decide)
      have h3 : AccMemUnchanged s4b s4c := by rw [hW3]; exact hStackStore64 _ 16 _ s4b hSubBound (by decide)
      exact (h1.trans h2).trans h3
    have hStW : StackStep s3 s4c 0 := by
      have hSpEq : s4c.stackSp = s3.stackSp := by rw [hW3, hW2, hW1]; rfl
      unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hP04c := hP03.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hP03.2.2.2.2.2.1 hP03.2.2.2.2.2.2.1 hAw hStW)
    have hSp4c : StackRoom s4c 2176 := hStW.room_after (need := 2176) hSp3r
    have hPTC1 := (kernel_tradeCore_core_spec dData mData fSeller fBuyer (s2.stackSp - 40) s4c s4
      hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (hSp4c.mono (by omega)) hP04c.2.2.2.2.2.1 hP04c.2.2.2.2.2.2.1 hTC1).symm_pfl
    exact hPhase2 _ s4 ((hP04c.trans hPTC1).mono (by omega)) (hPTC1.2.1.room_after (need := 1456) hSp4c) hTail
  · exact hPhase2 _ s3 (hP03.mono (by omega)) (hSp3r.mono (by omega)) hNoBoth

/-! ===========================================================================
    SECTION 5: ITEM 2 — EXACT BOUNDED-TRADE CAPITAL, FEE, SPREAD, & LOSS SPECS
               (`TradeCoreCapPost`, `TradeCorePost`, `kernel_tradeCore_spec`,
                `kernel_tradeNettedCore_spec`)
    =========================================================================== -/

/-! #### 5A. Private Caller-Stack Frame Preservation (`CallerFramePres`) -/

private def CallerFramePres (n : Nat) (s s' : SvmState) : Prop :=
  StackStep s s' n ∧
  ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x

private theorem CallerFramePres.refl (s : SvmState) (n : Nat) : CallerFramePres n s s :=
  ⟨StackStep.refl s n, fun _ _ _ => rfl⟩

private theorem CallerFramePres.mono {n1 n2 : Nat} {s s' : SvmState}
    (h : CallerFramePres n1 s s') (hle : n1 ≤ n2) : CallerFramePres n2 s s' :=
  ⟨stackStep_mono h.1 hle, h.2⟩

private theorem CallerFramePres.trans {n1 n2 : Nat} {s s1 s2 : SvmState}
    (h1 : CallerFramePres n1 s s1) (h2 : CallerFramePres n2 s1 s2) :
    CallerFramePres (n1 + n2) s s2 :=
  ⟨h1.1.trans h2.1, fun x hx1 hx2 => (h2.2 x (Nat.le_trans h1.1.2 hx1) hx2).trans (h1.2 x hx1 hx2)⟩

private theorem CallerFramePres.readU64_eq {n : Nat} {s s' : SvmState} {p : UInt64}
    (h : CallerFramePres n s s')
    (hLo : s.stackSp.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
    s'.readU64 p = s.readU64 p := by
  have hNW : p.toNat + 8 ≤ 2 ^ 64 := Nat.le_trans hHi (Nat.le_of_lt STACK_MEM_HI.toNat_lt)
  exact readU64_eq_of_memEqRange hNW fun x hx => by
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [h8] at hx
    exact h.2 x (by omega) (by omega)

private theorem CallerFramePres.readU8_eq {n : Nat} {s s' : SvmState} {p : UInt64}
    (h : CallerFramePres n s s')
    (hLo : s.stackSp.toNat ≤ p.toNat) (hHi : p.toNat < STACK_MEM_HI.toNat) :
    s'.readU8 p = s.readU8 p := h.2 p hLo hHi

private theorem CallerFramePres.of_accWrite {s s' : SvmState} {R : UInt64 → Prop}
    (hSp : s'.stackSp = s.stackSp) (hMem : memEqOutside s'.mem s.mem R)
    (hR : ∀ x, R x → STACK_MEM_HI.toNat ≤ x.toNat) : CallerFramePres 0 s s' :=
  ⟨by unfold StackStep; rw [hSp]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    fun x _ hx => hMem x (fun hr => absurd (hR x hr) (by omega))⟩

private theorem CallerFramePres.of_storeU64 {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : storeU64 b o v s = .ok () s') : CallerFramePres 0 s s' := by
  rw [storeU64_ok_iff] at h; subst s'
  have hNW := (hv.off_noWrap (off := o) (w := 8) hfit (by decide)).2.1
  exact ⟨StackStep.refl s 0, fun x _ hx =>
    mem_writeU64_outside_span s (b + o) x v hNW fun hin =>
      by have := (hv.inSpan_sub hfit hin).1; have := hv.1; omega⟩

private theorem CallerFramePres.of_storeU8 {b len o : UInt64} {v : UInt8} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 1 ≤ len.toNat)
    (h : storeU8 b o v s = .ok () s') : CallerFramePres 0 s s' := by
  rw [storeU8_ok_iff] at h; subst s'
  exact ⟨StackStep.refl s 0, fun x _ hx =>
    mem_writeU8_outside s (b + o) x v fun hin =>
      by have := (hv.inSpan_sub (w := 1) hfit hin).1; have := hv.1; omega⟩

private theorem CallerFramePres.of_addU64At {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : Program.addU64At b o v s = .ok () s') : CallerFramePres 0 s s' := by
  have ⟨hm, sp, _⟩ := addU64At_step hv hfit h
  exact CallerFramePres.of_accWrite sp hm fun x hx =>
    Nat.le_trans hv.1 (hv.inSpan_sub hfit hx).1

private theorem CallerFramePres.of_subU64At {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (h : Program.subU64At b o v s = .ok () s') : CallerFramePres 0 s s' := by
  have ⟨hm, sp, _⟩ := subU64At_step hv hfit h
  exact CallerFramePres.of_accWrite sp hm fun x hx =>
    Nat.le_trans hv.1 (hv.inSpan_sub hfit hx).1

private theorem cf_mulDiv64 {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64 a b d s = .ok q s') : CallerFramePres 8 s s' := by
  have ⟨_, _, hSp', hMem⟩ := Math.mulDiv64_ok_spec a b d q s s' hSp.1 h
  exact ⟨StackStep.of_mulDiv hSp hSp', fun x hx _ => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩

private theorem cf_mulDiv64Ceil {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') : CallerFramePres 8 s s' := by
  have ⟨_, _, hSp', hMem⟩ := Math.mulDiv64Ceil_ok_spec a b d q s s' hSp.1 h
  exact ⟨StackStep.of_mulDiv hSp hSp', fun x hx _ => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr hx))⟩

private theorem cf_mulDiv64Sat {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.mulDiv64Sat a b d s = .ok q s') : CallerFramePres 8 s s' := by
  unfold Program.mulDiv64Sat at h
  rcases ite_sol_cases h with hSat | hMd
  · rw [pure_ok_iff] at hSat; rcases hSat with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · exact cf_mulDiv64 hSp hMd

private theorem cf_mulDiv64CeilSat {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.mulDiv64CeilSat a b d s = .ok q s') : CallerFramePres 8 s s' := by
  unfold Program.mulDiv64CeilSat at h
  rcases ite_sol_cases h with hSat | hMd
  · rw [pure_ok_iff] at hSat; rcases hSat with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · rw [bind_ok_iff] at hMd; rcases hMd with ⟨qv, s1, h1, h2⟩
    have c1 := cf_mulDiv64 hSp h1
    have hs' : s' = s1 := by
      rcases ite_sol_cases h2 with hM | h2
      · exact ((pure_ok_iff _ _ _ _).mp hM).2
      · rcases ite_sol_cases h2 with hLo | hHi
        · rcases ite_sol_cases hLo with h0 | h1'
          · exact ((pure_ok_iff _ _ _ _).mp h0).2
          · exact ((pure_ok_iff _ _ _ _).mp h1').2
        · rcases ite_sol_cases hHi with h0 | h1'
          · exact ((pure_ok_iff _ _ _ _).mp h0).2
          · exact ((pure_ok_iff _ _ _ _).mp h1').2
    subst hs'; exact c1

private theorem cf_getClockSlot {r : UInt64} {s s' : SvmState} (hSp : StackRoom s 41)
    (h : Program.getClockSlot s = .ok r s') : CallerFramePres 40 s s' := by
  have h40u : (40 : UInt64).toNat = 40 := rfl
  have h40 : 40 ≤ s.stackSp.toNat := by have := hSp.1; omega
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40u]; exact h40), h40u]
  have hNe : s.stackSp - 40 ≠ 0 := fun h0 => by
    have : (s.stackSp - 40).toNat = 0 := by rw [h0]; rfl
    have := hSp.1; omega
  have ⟨_, hSp', hMem⟩ := getClockSlot_ok_spec r s s' h40 hNe ((prog_getClockSlot_ok_iff_leanSVM r s s').mp h)
  exact ⟨by unfold StackStep; rw [hSp', hSubNat]; omega,
    fun x hx _ => hMem x (fun hin => by unfold inSpan at hin; rw [hSubNat, h40u] at hin; omega)⟩

private theorem cf_computeMarginReq {q p bps r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : Program.computeMarginReq q p bps s = .ok r s') : CallerFramePres 16 s s' := by
  unfold Program.computeMarginReq at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 16
  · rw [bind_ok_iff] at hNz; rcases hNz with ⟨n, s1, h1, h2⟩
    have c1 := cf_mulDiv64Ceil (hSp.mono (by omega)) h1
    exact c1.trans (cf_mulDiv64Ceil (c1.1.room_after (need := 8) hSp) h2)

private theorem cf_computeMarginWithFloor {q p bps fl r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : Program.computeMarginWithFloor q p bps fl s = .ok r s') : CallerFramePres 16 s s' := by
  unfold Program.computeMarginWithFloor at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 16
  · rw [bind_ok_iff] at hNz; rcases hNz with ⟨v, s1, h1, h2⟩
    rw [pure_ok_iff] at h2; rcases h2 with ⟨_, hs'⟩; subst s'
    exact cf_computeMarginReq hSp h1

private theorem cf_deriveAdlU64 {oi rb r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.deriveAdlU64 oi rb s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.deriveAdlU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · exact cf_mulDiv64 hSp hNz

private theorem cf_proportionalRawRedU64 {qty rL rS oiS r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.proportionalRawRedU64 qty rL rS oiS s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.proportionalRawRedU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · rw [bind_ok_iff] at hNe; rcases hNe with ⟨_, s1, hMd, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
      exact cf_mulDiv64Ceil hSp hMd

private theorem cf_postAdlRawAddU64 {qty oiS rS r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.postAdlRawAddU64 qty oiS rS s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.postAdlRawAddU64 at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have ⟨_, hNz⟩ := bind_require_ok hNz
    rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · rw [bind_ok_iff] at hNe; rcases hNe with ⟨_, s1, hMd, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
      exact cf_mulDiv64Ceil hSp hMd

private theorem cf_legCloseCapU64 {mD fD mid : UInt64} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Program.legCloseCapU64 mD fD mid side s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.legCloseCapU64 at h
  rcases bind_pureM_ok (findLegLoop_pure fD mid 0) h with ⟨slot, _, h⟩
  rcases ite_sol_cases h with h1 | h1
  · rw [pure_ok_iff] at h1; rcases h1 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with h2 | h2
    · rw [pure_ok_iff] at h2; rcases h2 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
    · have h2 := bind_loadU64_ok h2
      rcases ite_sol_cases h2 with h3 | h3
      · rw [pure_ok_iff] at h3; rcases h3 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
      · have h3 := bind_loadU64_ok h3; have h3 := bind_loadU64_ok h3
        rcases ite_sol_cases h3 with h4 | h4
        · rw [pure_ok_iff] at h4; rcases h4 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
        · rcases ite_sol_cases h4 with h5 | h5
          · rw [pure_ok_iff] at h5; rcases h5 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
          · rw [bind_ok_iff] at h5; rcases h5 with ⟨_, s1, hMd, hRet⟩
            rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
            exact cf_mulDiv64Ceil hSp hMd

private theorem cf_legEffectiveQty {mD lp r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Program.legEffectiveQty mD lp s = .ok r s') : CallerFramePres 8 s s' := by
  unfold Program.legEffectiveQty at h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have hNz := bind_loadU64_ok hNz
    exact cf_mulDiv64 hSp hNz

private theorem cf_syncLegMargins {mD fD slot cur : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fD) (hIdx : slot.toNat < 8) (hSp : StackRoom s 40)
    (h : Program.syncLegMargins mD fD slot cur s = .ok () s') : CallerFramePres 40 s s' := by
  have hLpV := legPtrAt_spanValid hf hIdx
  unfold Program.syncLegMargins at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨eff, s1, hEff, h⟩
  have c1 := cf_legEffectiveQty (hSp.mono (by omega)) hEff
  have hSp1 : StackRoom s1 32 := c1.1.room_after (need := 32) hSp
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨newMm, s2, hMm, h⟩
  have c2 := cf_computeMarginWithFloor (hSp1.mono (by omega)) hMm
  have hSp2 : StackRoom s2 16 := c2.1.room_after (need := 16) hSp1
  have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨newIm, s3, hIm, h⟩
  have c3 := cf_computeMarginWithFloor hSp2 hIm
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s4, w1, h⟩; have cw1 := CallerFramePres.of_storeU64 hf (by decide) w1
  rw [bind_ok_iff] at h; rcases h with ⟨_, s5, w2, h⟩; have cw2 := CallerFramePres.of_storeU64 hf (by decide) w2
  rw [bind_ok_iff] at h; rcases h with ⟨_, s6, w3, h⟩; have cw3 := CallerFramePres.of_storeU64 hLpV (by decide) w3
  rw [bind_ok_iff] at h; rcases h with ⟨_, s7, w4, h⟩; have cw4 := CallerFramePres.of_storeU64 hLpV (by decide) w4
  rw [bind_ok_iff] at h; rcases h with ⟨_, s8, w5, h⟩; have cw5 := CallerFramePres.of_storeU64 hLpV (by decide) w5
  rw [bind_ok_iff] at h; rcases h with ⟨_, s9, w6, h⟩; have cw6 := CallerFramePres.of_storeU8 hLpV (by decide) w6
  have h := bind_loadU64_ok h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s10, w7, h⟩; have cw7 := CallerFramePres.of_storeU8 hLpV (by decide) w7
  have h := bind_loadU64_ok h
  have cTail : CallerFramePres 0 s10 s' := by
    rcases ite_sol_cases h with hRel | hNRel
    · rw [bind_ok_iff] at hRel; rcases hRel with ⟨_, sa, wa, hRel⟩
      rw [bind_ok_iff] at hRel; rcases hRel with ⟨_, sb, wb, wc⟩
      exact ((CallerFramePres.of_storeU64 hLpV (by decide) wa).trans
        (CallerFramePres.of_subU64At hf (by decide) wb)).trans (CallerFramePres.of_addU64At hf (by decide) wc)
    · rcases ite_sol_cases hNRel with hNeed | hNo
      · have hNeed := bind_loadU64_ok hNeed
        rcases ite_sol_cases hNeed with hTop | hNoTop
        · rw [bind_ok_iff] at hTop; rcases hTop with ⟨_, sa, wa, hTop⟩
          rw [bind_ok_iff] at hTop; rcases hTop with ⟨_, sb, wb, wc⟩
          exact ((CallerFramePres.of_storeU64 hf (by decide) wa).trans
            (CallerFramePres.of_addU64At hf (by decide) wb)).trans
            (CallerFramePres.of_storeU64 hLpV (by decide) wc)
        · rw [pure_ok_iff] at hNoTop; rcases hNoTop with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s10 0
      · rw [pure_ok_iff] at hNo; rcases hNo with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s10 0
  exact (((((((((c1.trans c2).trans c3).trans cw1).trans cw2).trans cw3).trans cw4).trans cw5).trans cw6).trans cw7).trans cTail |>.mono (by omega)

private theorem cf_verifyLegFreshAgainstMkt {fD lp mkt progId cur : UInt64} {reqL : Bool} {s s' : SvmState}
    (hSp : StackRoom s 24) (h : Program.verifyLegFreshAgainstMkt fD lp mkt progId cur reqL s = .ok () s') :
    CallerFramePres 24 s s' := by
  unfold Program.verifyLegFreshAgainstMkt at h
  rcases bind_pureM_ok (PureM.requireKeyEq _ _ _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (PureM.dataLen _) h with ⟨_, _, h⟩
  have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU32_ok h; have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU8_ok h
  rcases ite_sol_cases h with hNorm | hBk
  · have ⟨_, hNorm⟩ := bind_require_ok hNorm; have ⟨_, hNorm⟩ := bind_require_ok hNorm
    have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU8_ok hNorm; have ⟨_, hNorm⟩ := bind_require_ok hNorm
    have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU64_ok hNorm
    have hNorm := bind_loadU64_ok hNorm; have hNorm := bind_loadU64_ok hNorm
    rw [bind_ok_iff] at hNorm; rcases hNorm with ⟨_, s1, h1, hNorm⟩
    have c1 := cf_mulDiv64 (hSp.mono (by omega)) h1
    rw [bind_ok_iff] at hNorm; rcases hNorm with ⟨_, s2, h2, hNorm⟩
    have c2 := cf_computeMarginWithFloor (c1.1.room_after (need := 16) hSp) h2
    have hNorm := bind_loadU64_ok hNorm; rw [require_ok_iff] at hNorm; rcases hNorm with ⟨_, hs'⟩; subst s'
    exact (c1.trans c2).mono (by omega)
  · have ⟨_, hBk⟩ := bind_require_ok hBk; have hBk := bind_loadU64_ok hBk
    rw [bind_ok_iff] at hBk; rcases hBk with ⟨_, s1, h1, hBk⟩
    have c1 := cf_mulDiv64CeilSat (hSp.mono (by omega)) h1
    have hBk := bind_loadU64_ok hBk; have hBk := bind_loadU64_ok hBk
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hBk with ⟨_, _, hBk⟩
    have hBk := bind_loadU64_ok hBk
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hBk with ⟨_, _, hBk⟩
    rw [require_ok_iff] at hBk; rcases hBk with ⟨_, hs'⟩; subst s'
    exact c1.mono (by omega)

private theorem cf_verifyLegMktFresh {fD lp fCtx cur : UInt64} {reqL : Bool} {s s' : SvmState}
    (hSp : StackRoom s 24) (h : Program.verifyLegMktFresh fD lp fCtx cur reqL s = .ok () s') :
    CallerFramePres 24 s s' := by
  unfold Program.verifyLegMktFresh at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases do_if_val_jp_ok h with ⟨m1, s1, hm1, h⟩
  have hs1 : s1 = s := by
    by_cases hna : s.readU64 (fCtx + 16) > 0
    · simp only [hna, ↓reduceIte] at hm1; exact findMktInArrLoop_pure _ _ _ _ s m1 s1 hm1
    · simp only [hna, ↓reduceIte, pure_ok_iff] at hm1; exact hm1.2
  subst s1
  have hTail : ∀ (mF : UInt64),
      (SolanaM.require (mF != 0) PErr.stalePortfolioLeg >>= fun _ =>
        Program.verifyLegFreshAgainstMkt fD lp mF (s.readU64 (fCtx + 0)) cur reqL) s = .ok () s' →
      CallerFramePres 24 s s' := fun mF ht => by
    have ⟨_, ht⟩ := bind_require_ok ht
    exact cf_verifyLegFreshAgainstMkt hSp ht
  dsimp only at h
  rcases ite_sol_cases h with hP | hElse
  · rw [bind_ok_iff] at hP; rcases hP with ⟨mF, sa, hp, ht⟩
    rw [pure_ok_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hTail mF ht
  · rcases ite_sol_cases hElse with hTr | hNTr
    · rw [bind_ok_iff] at hTr; rcases hTr with ⟨mF, sa, hft, ht⟩
      have hsa := findMktInTrailLoop_pure _ _ _ s mF sa hft; subst sa; exact hTail mF ht
    · rw [bind_ok_iff] at hNTr; rcases hNTr with ⟨mF, sa, hp, ht⟩
      rw [pure_ok_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hTail mF ht

private theorem cf_checkAllLegsFreshLoop {fD fCtx cur idx : UInt64} {reqL : Bool} {s s' : SvmState}
    (hSp : StackRoom s ((MAX_LEGS - idx).toNat * 24))
    (h : Program.checkAllLegsFreshLoop fD fCtx cur idx reqL s = .ok () s') :
    CallerFramePres ((MAX_LEGS - idx).toNat * 24) s s' := by
  unfold Program.checkAllLegsFreshLoop at h
  by_cases hge : idx ≥ MAX_LEGS
  · simp only [hge, ↓reduceDIte] at h
    rw [pure_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s _
  · simp only [hge, ↓reduceDIte] at h
    have hlt : idx.toNat < 8 := Nat.lt_of_not_ge fun h0 => hge (UInt64.le_iff_toNat_le.mpr h0)
    have hStepN : (MAX_LEGS - idx).toNat * 24 = 24 + (MAX_LEGS - (idx + 1)).toNat * 24 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
      have ha : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8, ha]; omega
    have h := bind_loadU8_ok h
    have hOne : ∃ s1, CallerFramePres 24 s s1 ∧ Program.checkAllLegsFreshLoop fD fCtx cur (idx + 1) reqL s1 = .ok () s' := by
      rcases ite_sol_cases h with hAct | hNoAct
      · have hAct := bind_loadU8_ok hAct
        rcases ite_sol_cases hAct with hNF | hFl
        · have hNF := bind_loadU64_ok hNF; have ⟨_, hNF⟩ := bind_require_ok hNF
          have hF : (if (fCtx != 0) = true then
              Program.verifyLegMktFresh fD (Program.legPtrAt fD idx) fCtx cur reqL >>= fun _ =>
                Program.checkAllLegsFreshLoop fD fCtx cur (idx + 1) reqL
            else Program.checkAllLegsFreshLoop fD fCtx cur (idx + 1) reqL) s = .ok () s' := by
            rcases ite_sol_cases hNF with hReq | hNReq
            · have hReq := bind_loadU8_ok hReq; have hReq := bind_loadU64_ok hReq; have hReq := bind_loadU64_ok hReq
              have ⟨_, hReq⟩ := bind_require_ok hReq; exact hReq
            · exact hNReq
          rcases ite_sol_cases hF with hV | hNV
          · rw [bind_ok_iff] at hV; rcases hV with ⟨_, s1, hv, hRec⟩
            exact ⟨s1, cf_verifyLegMktFresh (hSp.mono (by omega)) hv, hRec⟩
          · exact ⟨s, CallerFramePres.refl s 24, hNV⟩
        · exact ⟨s, CallerFramePres.refl s 24, hFl⟩
      · exact ⟨s, CallerFramePres.refl s 24, hNoAct⟩
    rcases hOne with ⟨s1, c1, hRec⟩
    have c2 := cf_checkAllLegsFreshLoop (c1.1.room_after (need := (MAX_LEGS - (idx + 1)).toNat * 24) (hSp.mono (by rw [hStepN]; omega))) hRec
    rw [hStepN]; exact c1.trans c2
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have _ : idx.toNat < 8 := Nat.lt_of_not_ge fun h0 => hge (UInt64.le_iff_toNat_le.mpr h0)
  have h8 : MAX_LEGS.toNat = 8 := rfl; have h1 : (1 : UInt64).toNat = 1 := rfl
  have ha : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8, ha]; omega

private theorem cf_requirePortfolioIm {fD fCtx cur : UInt64} {s s' : SvmState} (hSp : StackRoom s 192)
    (h : Program.requirePortfolioIm fD fCtx cur s = .ok () s') : CallerFramePres 192 s s' := by
  unfold Program.requirePortfolioIm at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hLoop, h⟩
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have c1 := cf_checkAllLegsFreshLoop (by rw [h192]; exact hSp) hLoop
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  have h := bind_loadU64_ok h; rw [require_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'
  rw [h192] at c1; exact c1

private theorem cf_applyExecSpread {mD fLD fSD qty ep : UInt64} {cl : Bool} {s s' : SvmState}
    (hfL : PflPtrValid fLD) (hfS : PflPtrValid fSD) (hSp : StackRoom s 16)
    (h : Program.applyExecSpread mD fLD fSD qty ep cl s = .ok () s') : CallerFramePres 16 s s' := by
  unfold Program.applyExecSpread at h
  rcases ite_sol_cases h with h0 | hNz
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 16
  · have hNz := bind_loadU64_ok hNz
    rcases ite_sol_cases hNz with hEq | hNe
    · rw [pure_ok_iff] at hEq; rcases hEq with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 16
    · have hTail : ∀ (st : SvmState), StackRoom st 8 →
          (do let spread ← Math.mulDiv64Ceil qty (if ep > s.readU64 (mD + MktOff.markPrice) then ep - s.readU64 (mD + MktOff.markPrice) else s.readU64 (mD + MktOff.markPrice) - ep) POS_SCALE
              if spread > 0 then
                if ep > s.readU64 (mD + MktOff.markPrice) then do
                  let cL ← loadU64 fLD PflOff.capital
                  SolanaM.require (cL >= spread) PErr.insufficientFunds
                  storeU64 fLD PflOff.capital (cL - spread)
                  Program.addU64At fSD PflOff.capital spread
                else do
                  let cS ← loadU64 fSD PflOff.capital
                  SolanaM.require (cS >= spread) PErr.insufficientFunds
                  storeU64 fSD PflOff.capital (cS - spread)
                  Program.addU64At fLD PflOff.capital spread
              else pure ()) st = .ok () s' → CallerFramePres 8 st s' := fun st hsp hSpd => by
        rw [bind_ok_iff] at hSpd; rcases hSpd with ⟨sp, s2, hMd, hSpd⟩
        have c2 := cf_mulDiv64Ceil hsp hMd
        have c3 : CallerFramePres 0 s2 s' := by
          rcases ite_sol_cases hSpd with hPos | hZ
          · rcases ite_sol_cases hPos with hGt | hLe
            · have hGt := bind_loadU64_ok hGt; have ⟨_, hGt⟩ := bind_require_ok hGt
              rw [bind_ok_iff] at hGt; rcases hGt with ⟨_, s3, hw, ha⟩
              exact (CallerFramePres.of_storeU64 hfL (by decide) hw).trans (CallerFramePres.of_addU64At hfS (by decide) ha)
            · have hLe := bind_loadU64_ok hLe; have ⟨_, hLe⟩ := bind_require_ok hLe
              rw [bind_ok_iff] at hLe; rcases hLe with ⟨_, s3, hw, ha⟩
              exact (CallerFramePres.of_storeU64 hfS (by decide) hw).trans (CallerFramePres.of_addU64At hfL (by decide) ha)
          · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s2 0
        exact (c2.trans c3).mono (by omega)
      rcases ite_sol_cases hNe with hC | hNC
      · have hC := bind_loadU64_ok hC
        rw [bind_ok_iff] at hC; rcases hC with ⟨_, s1, hMd, hC⟩
        have ⟨_, hRest⟩ := bind_require_ok hC
        have c1 := cf_mulDiv64 (hSp.mono (by omega)) hMd
        exact (c1.trans (hTail s1 (c1.1.room_after (need := 8) hSp) hRest)).mono (by omega)
      · exact (hTail s (hSp.mono (by omega)) hNC).mono (by omega)

private theorem cf_creditTradeFee {dD mD tot : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD)
    (h : Program.creditTradeFee dD mD tot s = .ok () s') : CallerFramePres 0 s s' := by
  unfold Program.creditTradeFee at h
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, h1, h⟩
  rw [bind_ok_iff] at h; rcases h with ⟨_, s2, h2, h3⟩
  exact ((CallerFramePres.of_subU64At hd (by decide) h1).trans (CallerFramePres.of_addU64At hm (by decide) h2)).trans
    (CallerFramePres.of_addU64At hd (by decide) h3)

private theorem cf_updatePremiumEwma {mD qty ep mp oiRef fee : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mD) (hSp : StackRoom s 24)
    (h : Program.updatePremiumEwma mD qty ep mp oiRef fee s = .ok () s') : CallerFramePres 24 s s' := by
  unfold Program.updatePremiumEwma at h
  rcases ite_sol_cases h with h0 | h1
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 24
  · have h1 := bind_loadU64_ok h1
    rcases ite_sol_cases h1 with h0 | h2
    · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 24
    · rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s1, hm1, h2⟩
      have c1 := cf_mulDiv64 (hSp.mono (by omega)) hm1
      have h2 := bind_loadU64_ok h2
      rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s2, hm2, h2⟩
      have c2 := cf_mulDiv64 ((c1.1.room_after (need := 16) hSp).mono (by omega)) hm2
      rcases ite_sol_cases h2 with h0 | h3
      · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact (c1.trans c2).mono (by omega)
      · have h3 := bind_loadU64_ok h3
        have hSp2 : StackRoom s2 8 := c2.1.room_after (need := 8) (c1.1.room_after (need := 16) hSp)
        have c3 : CallerFramePres 8 s2 s' := by
          rcases ite_sol_cases h3 with hGe | hLt
          · rw [bind_ok_iff] at hGe; rcases hGe with ⟨_, sa, hm3, hGe⟩
            rw [bind_ok_iff] at hGe; rcases hGe with ⟨_, sb, hp, hSt⟩
            rw [pure_ok_iff] at hp; rcases hp with ⟨_, rfl⟩
            exact ((cf_mulDiv64 hSp2 hm3).trans (CallerFramePres.of_storeU64 hm (by decide) hSt)).mono (by omega)
          · rw [bind_ok_iff] at hLt; rcases hLt with ⟨_, sa, hm3, hLt⟩
            rw [bind_ok_iff] at hLt; rcases hLt with ⟨_, sb, hp, hSt⟩
            rw [pure_ok_iff] at hp; rcases hp with ⟨_, rfl⟩
            exact ((cf_mulDiv64 hSp2 hm3).trans (CallerFramePres.of_storeU64 hm (by decide) hSt)).mono (by omega)
        exact ((c1.trans c2).trans c3).mono (by omega)

private theorem cf_if_unit_jp {α : Type} {c : Prop} [Decidable c] {a : SolanaM Unit} {k : Unit → SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then (a >>= k) else k ()) s = .ok r s') :
    ∃ s1, (a s = .ok () s1 ∨ s1 = s) ∧ k () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨_, s1, ha, hk⟩; exact ⟨s1, Or.inl ha, hk⟩
  · simp only [hc, ↓reduceIte] at h; exact ⟨s, Or.inr rfl, h⟩

private theorem cf_if_unit2_jp {α : Type} {c : Prop} [Decidable c] {a b : SolanaM Unit} {k : Unit → SolanaM α}
    {s s' : SvmState} {r : α} (h : (if c then (a >>= fun _ => b >>= k) else k ()) s = .ok r s') :
    ∃ s1, ((∃ sa, a s = .ok () sa ∧ b sa = .ok () s1) ∨ s1 = s) ∧ k () s1 = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, bind_ok_iff] at h
    rcases h with ⟨_, sa, ha, _, s1, hb, hk⟩; exact ⟨s1, Or.inl ⟨sa, ha, hb⟩, hk⟩
  · simp only [hc, ↓reduceIte] at h; exact ⟨s, Or.inr rfl, h⟩

private theorem cf_realizeFrontedPnl {dD mD fD pp rPool totPnl availIns r : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD)
    (h : Program.realizeFrontedPnl dD mD fD pp rPool totPnl availIns s = .ok r s') : CallerFramePres 0 s s' := by
  unfold Program.realizeFrontedPnl at h
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) h with ⟨_, _, h⟩
  rcases ite_sol_cases h with hDo | hRet
  · rcases cf_if_unit2_jp hDo with ⟨s1, h1, hDo⟩
    have c1 : CallerFramePres 0 s s1 := by
      rcases h1 with ⟨sa, ha, hb⟩ | rfl
      · exact (CallerFramePres.of_subU64At hm (by decide) ha).trans (CallerFramePres.of_subU64At hd (by decide) hb)
      · exact CallerFramePres.refl _ 0
    have h2 : ∃ s2, CallerFramePres 0 s1 s2 ∧
        (Program.addU64At fD PflOff.capital pp >>= fun _ =>
          Program.addU64At dD DexOff.totalCapital pp >>= fun _ =>
          Program.subU64At mD MktOff.totalPosPnl pp >>= fun _ => pure 0) s2 = .ok r s' := by
      rcases ite_sol_cases hDo with hI | hN
      · rw [bind_ok_iff] at hI; rcases hI with ⟨_, sa, ha, hI⟩
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sb, hb, hI⟩
        rw [bind_ok_iff] at hI; rcases hI with ⟨_, sc, hc, ht⟩
        exact ⟨sc, ((CallerFramePres.of_subU64At hm (by decide) ha).trans (CallerFramePres.of_subU64At hd (by decide) hb)).trans
          (CallerFramePres.of_addU64At hm (by decide) hc), ht⟩
      · exact ⟨s1, CallerFramePres.refl _ 0, hN⟩
    rcases h2 with ⟨s2, c2, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sa, ha, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sb, hb, hDo⟩
    rw [bind_ok_iff] at hDo; rcases hDo with ⟨_, sc, hc, hR⟩
    rw [pure_ok_iff] at hR; rcases hR with ⟨_, rfl⟩
    exact ((c1.trans c2).trans (((CallerFramePres.of_addU64At hf (by decide) ha).trans (CallerFramePres.of_addU64At hd (by decide) hb)).trans
      (CallerFramePres.of_subU64At hm (by decide) hc))).mono (by omega)
  · rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 0

private theorem cf_realizeWinnerPnl {dD mD fD pp curSlot r : UInt64} {fh : Bool} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hSp : StackRoom s 8)
    (h : Program.realizeWinnerPnl dD mD fD pp curSlot fh s = .ok r s') : CallerFramePres 8 s s' := by
  have hHC : ∀ (a b c q : UInt64) (st st' : SvmState), StackRoom st 8 → Program.haircutPayoutU64 a b c st = .ok q st' → CallerFramePres 8 st st' :=
    fun a b c q st st' hs hh => by
      unfold Program.haircutPayoutU64 at hh
      rcases ite_sol_cases hh with h0 | h1
      · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst st'; exact CallerFramePres.refl st 8
      · exact cf_mulDiv64 hs h1
  unfold Program.realizeWinnerPnl at h
  rcases ite_sol_cases h with h0 | h1
  · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
  · have h1 := bind_loadU64_ok h1; have h1 := bind_loadU64_ok h1; have h1 := bind_loadU8_ok h1
    rcases ite_sol_cases h1 with hDef | hNorm
    · have hDef := bind_loadU64_ok hDef; have hDef := bind_loadU64_ok hDef
      rcases ite_sol_cases hDef with hOpen | hFlat
      · rw [pure_ok_iff] at hOpen; rcases hOpen with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8
      · rw [bind_ok_iff] at hFlat; rcases hFlat with ⟨pay, s1, hHc, hFlat⟩
        have c1 := hHC _ _ _ pay s s1 hSp hHc
        have hTailDef : ∀ (st : SvmState),
            (do Program.subU64At mD MktOff.totalPosPnl pp
                if (← loadU64 mD MktOff.totalPosPnl) == 0 then storeU8 mD MktOff.deficitMode 0
                return 0) st = .ok r s' → CallerFramePres 0 st s' := fun st hf1 => by
          rw [bind_ok_iff] at hf1; rcases hf1 with ⟨_, s3, hSubP, hf1⟩
          have c3 := CallerFramePres.of_subU64At hm (by decide) hSubP
          have hf1 := bind_loadU64_ok hf1
          have c4 : CallerFramePres 0 s3 s' := by
            rcases ite_sol_cases hf1 with h0 | hNz
            · rw [bind_ok_iff] at h0; rcases h0 with ⟨_, sa, hw, hRet⟩
              rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
              exact CallerFramePres.of_storeU8 hm (by decide) hw
            · rw [pure_ok_iff] at hNz; rcases hNz with ⟨_, rfl⟩; exact CallerFramePres.refl _ 0
          exact c3.trans c4
        have c24 : CallerFramePres 0 s1 s' := by
          rcases ite_sol_cases hFlat with hP | hZ
          · rw [bind_ok_iff] at hP; rcases hP with ⟨_, a, h1, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, b, h2, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, c, h3, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, s2, h4, hR⟩
            exact ((((CallerFramePres.of_subU64At hm (by decide) h1).trans (CallerFramePres.of_subU64At hd (by decide) h2)).trans
              (CallerFramePres.of_addU64At hf (by decide) h3)).trans (CallerFramePres.of_addU64At hd (by decide) h4)).trans (hTailDef s2 hR)
          · exact hTailDef s1 hZ
        exact (c1.trans c24).mono (by omega)
    · rcases ite_sol_cases hNorm with hFull | hFront
      · rw [bind_ok_iff] at hFull; rcases hFull with ⟨pay, s1, hHc, hFull⟩
        have c1 := hHC _ _ _ pay s s1 hSp hHc
        have hTailNorm : ∀ (st : SvmState),
            (do Program.subU64At mD MktOff.totalPosPnl pp; return 0) st = .ok r s' → CallerFramePres 0 st s' := fun st hf1 => by
          rw [bind_ok_iff] at hf1; rcases hf1 with ⟨_, sa, hSubP, hRet⟩
          rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
          exact CallerFramePres.of_subU64At hm (by decide) hSubP
        have c23 : CallerFramePres 0 s1 s' := by
          rcases ite_sol_cases hFull with hP | hZ
          · rw [bind_ok_iff] at hP; rcases hP with ⟨_, a, h1, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, b, h2, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, c, h3, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, s2, h4, hR⟩
            exact ((((CallerFramePres.of_subU64At hm (by decide) h1).trans (CallerFramePres.of_subU64At hd (by decide) h2)).trans
              (CallerFramePres.of_addU64At hf (by decide) h3)).trans (CallerFramePres.of_addU64At hd (by decide) h4)).trans (hTailNorm s2 hR)
          · exact hTailNorm s1 hZ
        exact (c1.trans c23).mono (by omega)
      · have hFront := bind_loadU16_ok hFront; have hFront := bind_loadU64_ok hFront
        have hFront := bind_loadU8_ok hFront; have hFront := bind_loadU64_ok hFront; have hFront := bind_loadU64_ok hFront
        rcases ite_sol_cases hFront with hFr | hPend
        · have hFr := bind_loadU64_ok hFr; have hFr := bind_loadU64_ok hFr
          rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hFr with ⟨nav, _, hFr⟩
          rcases do_if_val_jp_ok hFr with ⟨capIns, s1, hCap, hRF⟩
          have c1 : CallerFramePres 8 s s1 := by
            rcases ite_sol_cases hCap with hP | hMd
            · rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs1⟩; subst s1; exact CallerFramePres.refl s 8
            · exact cf_mulDiv64 hSp hMd
          exact (c1.trans (cf_realizeFrontedPnl hd hm hf hRF)).mono (by omega)
        · rw [pure_ok_iff] at hPend; rcases hPend with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s 8

private theorem cf_creditMarketFromLoser {dD mD capDeb : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD)
    (h : Program.creditMarketFromLoser dD mD capDeb s = .ok () s') : CallerFramePres 0 s s' := by
  unfold Program.creditMarketFromLoser at h
  have h := bind_loadU64_ok h
  have h1 : ∃ s1, CallerFramePres 0 s s1 ∧
      (if capDeb - (if capDeb < s.readU64 (mD + MktOff.insFronted) then capDeb else s.readU64 (mD + MktOff.insFronted)) > 0 then
        Program.addU64At mD MktOff.realizedPool (capDeb - (if capDeb < s.readU64 (mD + MktOff.insFronted) then capDeb else s.readU64 (mD + MktOff.insFronted))) >>= fun _ =>
        Program.addU64At dD DexOff.totalResidual (capDeb - (if capDeb < s.readU64 (mD + MktOff.insFronted) then capDeb else s.readU64 (mD + MktOff.insFronted)))
      else pure ()) s1 = .ok () s' := by
    rcases ite_sol_cases h with hR | hN
    · rw [bind_ok_iff] at hR; rcases hR with ⟨_, sa, ha, hR⟩
      rw [bind_ok_iff] at hR; rcases hR with ⟨_, sb, hb, hR⟩
      rw [bind_ok_iff] at hR; rcases hR with ⟨_, sc, hc, ht⟩
      exact ⟨sc, ((CallerFramePres.of_subU64At hm (by decide) ha).trans (CallerFramePres.of_addU64At hm (by decide) hb)).trans
        (CallerFramePres.of_addU64At hd (by decide) hc), ht⟩
    · exact ⟨s, CallerFramePres.refl s 0, hN⟩
  rcases h1 with ⟨s1, c1, h⟩
  have c2 : CallerFramePres 0 s1 s' := by
    rcases ite_sol_cases h with hT | hZ
    · rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, ha, hb⟩
      exact (CallerFramePres.of_addU64At hm (by decide) ha).trans (CallerFramePres.of_addU64At hd (by decide) hb)
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, hs'⟩; subst s'; exact CallerFramePres.refl s1 0
  exact (c1.trans c2).mono (by omega)

private theorem cf_settleFirewallLoss {dD mD fD lp pp loss : UInt64} {ab : Bool} {r : UInt64 × UInt64} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hl : SpanValid lp PflOff.legStride)
    (h : Program.settleFirewallLoss dD mD fD lp pp loss ab s = .ok r s') : CallerFramePres 0 s s' := by
  unfold Program.settleFirewallLoss at h
  rcases cf_if_unit_jp h with ⟨s1, h1, h⟩
  have c1 : CallerFramePres 0 s s1 := by
    rcases h1 with h1 | rfl
    · exact CallerFramePres.of_subU64At hm (by decide) h1
    · exact CallerFramePres.refl _ 0
  have h := bind_loadU64_ok h
  rcases cf_if_unit_jp h with ⟨s2, h2, h⟩
  have c2 : CallerFramePres 0 s1 s2 := by
    rcases h2 with h2 | rfl
    · exact CallerFramePres.of_storeU64 hf (by decide) h2
    · exact CallerFramePres.refl _ 0
  have h := bind_loadU64_ok h
  rcases cf_if_unit2_jp h with ⟨s3, h3, h⟩
  have c3 : CallerFramePres 0 s2 s3 := by
    rcases h3 with ⟨sa, ha, hb⟩ | rfl
    · exact (CallerFramePres.of_storeU64 hl (by decide) ha).trans (CallerFramePres.of_subU64At hf (by decide) hb)
    · exact CallerFramePres.refl _ 0
  rw [bind_ok_iff] at h; rcases h with ⟨sf, s4, hWo, h⟩
  have c4 : CallerFramePres 0 s3 s4 := by
    unfold Program.writeOffShortfall at hWo
    rcases ite_sol_cases hWo with h0 | hNz
    · rw [pure_ok_iff] at h0; rcases h0 with ⟨_, rfl⟩; exact CallerFramePres.refl _ 0
    · rcases ite_sol_cases hNz with hFail | hW
      · unfold SolanaM.fail at hFail; cases hFail
      · rw [bind_ok_iff] at hW; rcases hW with ⟨_, sa, ha, hr⟩
        rw [pure_ok_iff] at hr; rcases hr with ⟨_, rfl⟩
        exact CallerFramePres.of_storeU8 hm (by decide) ha
  have c5 : CallerFramePres 0 s4 s' := by
    rcases ite_sol_cases h with hP | hZ
    · rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa, ha, hP⟩
      rw [bind_ok_iff] at hP; rcases hP with ⟨_, sb, hCr, hRet⟩
      rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
      exact (CallerFramePres.of_subU64At hd (by decide) ha).trans (cf_creditMarketFromLoser hd hm hCr)
    · rw [pure_ok_iff] at hZ; rcases hZ with ⟨_, rfl⟩; exact CallerFramePres.refl _ 0
  exact ((((c1.trans c2).trans c3).trans c4).trans c5).mono (by omega)

private theorem cf_settleAndRefreshLeg {dD mD fD slot cur sf : UInt64} {fh ab : Bool} {s s' : SvmState}
    (hd : DexPtrValid dD) (hm : MktPtrValid mD) (hf : PflPtrValid fD) (hIdx : slot.toNat < 8)
    (hSp : StackRoom s 56) (h : Program.settleAndRefreshLeg dD mD fD slot cur fh ab s = .ok sf s') :
    CallerFramePres 56 s s' := by
  have hLpV := legPtrAt_spanValid hf hIdx
  unfold Program.settleAndRefreshLeg at h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have hTail : ∀ (pp sf0 : UInt64) (st : SvmState), StackRoom st 48 →
      (do let posPnl ← Program.realizeWinnerPnl dD mD fD pp cur fh
          storeU64 (Program.legPtrAt fD slot) LegOff.posPnl posPnl
          Program.syncLegMargins mD fD slot cur
          return sf0) st = .ok sf s' → CallerFramePres 48 st s' := fun pp sf0 st hsp ht => by
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s2, hRel, ht⟩
    have c2 := cf_realizeWinnerPnl hd hm hf (hsp.mono (by omega)) hRel
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s3, hSt, ht⟩
    have c3 := CallerFramePres.of_storeU64 hLpV (by decide) hSt
    rw [bind_ok_iff] at ht; rcases ht with ⟨_, s4, hSy, hRet⟩
    have c4 := cf_syncLegMargins hf hIdx (c3.1.room_after (need := 40) (c2.1.room_after (need := 40) hsp)) hSy
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, rfl⟩
    exact ((c2.trans c3).trans c4).mono (by omega)
  dsimp only at h
  rcases ite_sol_cases h with hAct | hNo
  · have hAct := bind_loadU64_ok hAct; have hAct := bind_loadU64_ok hAct
    have hAfterK : ∀ (pp sf0 : UInt64) (st : SvmState), StackRoom st 48 →
        (do storeU64 (Program.legPtrAt fD slot) LegOff.entryK
              (s.readU64 (mD + if s.readU8 (Program.legPtrAt fD slot + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort))
            let posPnl ← Program.realizeWinnerPnl dD mD fD pp cur fh
            storeU64 (Program.legPtrAt fD slot) LegOff.posPnl posPnl
            Program.syncLegMargins mD fD slot cur
            return sf0) st = .ok sf s' → CallerFramePres 48 st s' := fun pp sf0 st hsp hk => by
      rw [bind_ok_iff] at hk; rcases hk with ⟨_, sb, hSt, hk⟩
      have cb := CallerFramePres.of_storeU64 hLpV (by decide) hSt
      exact (cb.trans (hTail pp sf0 sb (cb.1.room_after (need := 48) hsp) hk)).mono (by omega)
    rcases ite_sol_cases hAct with hG | hL
    · rw [bind_ok_iff] at hG; rcases hG with ⟨_, sb, hMd, hCr⟩
      have cb := cf_mulDiv64Sat (hSp.mono (by omega)) hMd
      rw [bind_ok_iff] at hCr; rcases hCr with ⟨pp', sc, hCs, hK⟩
      unfold Program.creditSatGain at hCs
      have hCs := bind_loadU64_ok hCs
      rw [bind_ok_iff] at hCs; rcases hCs with ⟨_, sd, hSt, hR2⟩
      rw [pure_ok_iff] at hR2; rcases hR2 with ⟨_, hsc⟩; subst sc
      have c1 := cb.trans (CallerFramePres.of_storeU64 hm (by decide) hSt)
      exact (c1.trans (hAfterK pp' 0 sd (c1.1.room_after (need := 48) hSp) hK)).mono (by omega)
    · rcases ite_sol_cases hL with hLoss | hEq
      · rw [bind_ok_iff] at hLoss; rcases hLoss with ⟨_, sb, hMd, hLoss⟩
        have cb := cf_mulDiv64CeilSat (hSp.mono (by omega)) hMd
        rw [bind_ok_iff] at hLoss; rcases hLoss with ⟨⟨pp', sf'⟩, sc, hFl, hLoss⟩
        have cc := cf_settleFirewallLoss hd hm hf hLpV hFl
        rcases ite_sol_cases hLoss with hW | hP
        · rw [bind_ok_iff] at hW; rcases hW with ⟨_, sd, hSt, hK⟩
          have c1 := (cb.trans cc).trans (CallerFramePres.of_storeU64 hm (by decide) hSt)
          exact (c1.trans (hAfterK pp' sf' sd (c1.1.room_after (need := 48) hSp) hK)).mono (by omega)
        · have c1 := cb.trans cc
          exact (c1.trans (hAfterK pp' sf' sc (c1.1.room_after (need := 48) hSp) hP)).mono (by omega)
      · exact (hAfterK _ 0 s (hSp.mono (by omega)) hEq).mono (by omega)
  · exact (hTail _ 0 s (hSp.mono (by omega)) hNo).mono (by omega)

private theorem cf_findOrAllocLegSlot {fD mKey mid slot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fD) (h : Program.findOrAllocLegSlot fD mKey mid s = .ok slot s') :
    CallerFramePres 0 s s' ∧ slot.toNat < 8 := by
  have ⟨hSlot, hSpEq, hMem⟩ := findOrAllocLegSlot_spec fD mKey mid slot s s' hf h
  exact ⟨CallerFramePres.of_accWrite hSpEq hMem (fun x hx => by
    rcases hx with h1 | h2
    · exact Nat.le_trans hf.1 (hf.inSpan_sub (by decide) h1).1
    · exact Nat.le_trans hf.1 (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hSlot h2)).1), hSlot⟩

private theorem cf_freeLegIfEmpty {fD slot : UInt64} {s s' : SvmState}
    (hf : PflPtrValid fD) (hIdx : slot.toNat < 8) (h : Program.freeLegIfEmpty fD slot s = .ok () s') :
    CallerFramePres 0 s s' := by
  have ⟨hMem, hSpEq, _, _⟩ := kernel_freeLegIfEmpty_spec fD slot s s' hf hIdx h
  exact CallerFramePres.of_accWrite hSpEq hMem (fun x hx => by
    rcases hx with h1 | h2
    · exact Nat.le_trans hf.1 (hf.inSpan_sub (by decide) h1).1
    · exact Nat.le_trans hf.1 (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hIdx h2)).1)

private theorem cf_tradeCore {dData mData fLData fSData argsPtr : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hSp : StackRoom s 720)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    CallerFramePres 720 s s' := by
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have cClk := cf_getClockSlot (hSp.mono (by omega)) hClk
  have hSpClk : StackRoom sClk 680 := cClk.1.room_after (need := 680) hSp
  have hok := bind_loadU64_ok hok
  have hLog : ∀ (sBody : SvmState), CallerFramePres 680 sClk sBody →
      (loadU64 mData MktOff.markPrice >>= fun __do_lift =>
        log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
          (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) sBody = .ok () s' →
      CallerFramePres 720 s s' := fun sBody cB hL => by
    have hL := bind_loadU64_ok hL
    have ⟨hML, hSpL⟩ := log64_spec _ _ _ _ _ sBody s' hL
    have cL : CallerFramePres 0 sBody s' :=
      ⟨by unfold StackStep; rw [hSpL]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩, fun x _ _ => by rw [hML]⟩
    exact ((cClk.trans cB).trans cL).mono (by omega)
  rcases ite_sol_cases hok with hM0 | hNot0
  · -- Mode 0
    have ⟨_, hM0⟩ := bind_require_ok hM0
    have hM0 := bind_loadU8_ok hM0; have ⟨_, hM0⟩ := bind_require_ok hM0
    rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hM0 with ⟨_, _, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨slotL, s1, hFL, hM0⟩
    have ⟨c1, hIdxL⟩ := cf_findOrAllocLegSlot hfL hFL
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨slotS, s2, hFS, hM0⟩
    have ⟨c2, hIdxS⟩ := cf_findOrAllocLegSlot hfS hFS
    have c02 := c1.trans c2
    have hSp2 : StackRoom s2 680 := c02.1.room_after (need := 680) hSpClk
    have hM0 := bind_loadU8_ok hM0; have hM0 := bind_loadU8_ok hM0
    have ⟨_, hM0⟩ := bind_require_ok hM0; have ⟨_, hM0⟩ := bind_require_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s3, hSetL, hM0⟩
    have c3 := cf_settleAndRefreshLeg hd hm hfL hIdxL (hSp2.mono (by omega)) hSetL
    have hSp3 : StackRoom s3 624 := c3.1.room_after (need := 624) hSp2
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s4, hSetS, hM0⟩
    have c4 := cf_settleAndRefreshLeg hd hm hfS hIdxS (hSp3.mono (by omega)) hSetS
    have hSp4 : StackRoom s4 568 := c4.1.room_after (need := 568) hSp3
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s5, hSpr, hM0⟩
    have c5 := cf_applyExecSpread hfL hfS (hSp4.mono (by omega)) hSpr
    have hSp5 : StackRoom s5 552 := c5.1.room_after (need := 552) hSp4
    have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0
    have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0; have hM0 := bind_loadU64_ok hM0
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨oiL', _, hM0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨oiS', _, hM0⟩
    have ⟨_, hM0⟩ := bind_require_ok hM0; have hM0 := bind_loadU64_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s6, hON, hM0⟩
    have c6 := cf_mulDiv64Ceil (hSp5.mono (by omega)) hON
    have ⟨_, hM0⟩ := bind_require_ok hM0
    have hSp6 : StackRoom s6 544 := c6.1.room_after (need := 544) hSp5
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨rawAddL, s7, hRAL, hM0⟩
    have c7 := cf_postAdlRawAddU64 (hSp6.mono (by omega)) hRAL
    have hSp7 : StackRoom s7 536 := c7.1.room_after (need := 536) hSp6
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨rawAddS, s8, hRAS, hM0⟩
    have c8 := cf_postAdlRawAddU64 (hSp7.mono (by omega)) hRAS
    have hSp8 : StackRoom s8 528 := c8.1.room_after (need := 528) hSp7
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨rL', _, hM0⟩
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hM0 with ⟨rS', _, hM0⟩
    have ⟨_, hM0⟩ := bind_require_ok hM0; have hM0 := bind_loadU64_ok hM0
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨fee, s9, hFee, hM0⟩
    have c9 := cf_computeMarginReq (hSp8.mono (by omega)) hFee
    have hSp9 : StackRoom s9 512 := c9.1.room_after (need := 512) hSp8
    -- Optional fee block
    have hFeeBlk : ∃ s10, CallerFramePres 24 s9 s10 ∧
        (do
          if (s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) == SIDE_FLAT) = true then do
            storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_LONG
            let __do_lift ← loadU64 mData MktOff.kLong
            storeU64 (Program.legPtrAt fLData slotL) LegOff.entryK __do_lift
            Program.addU64At mData MktOff.activeLegs 1
          else pure ()
          if (s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) == SIDE_FLAT) = true then do
            storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT
            let __do_lift ← loadU64 mData MktOff.kShort
            storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK __do_lift
            Program.addU64At mData MktOff.activeLegs 1
          else pure ()
          Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL
          Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
          storeU64 mData MktOff.oiLong oiL'
          storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'
          storeU64 mData MktOff.rawBasisShort rS'
          let __do_lift ← Program.deriveAdlU64 oiL' rL'
          storeU64 mData MktOff.adlLong __do_lift
          let __do_lift ← Program.deriveAdlU64 oiS' rS'
          storeU64 mData MktOff.adlShort __do_lift
          Program.syncLegMargins mData fLData slotL curSlot
          Program.syncLegMargins mData fSData slotS curSlot
          Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot
          Program.requirePortfolioIm fSData (s.readU64 (argsPtr + 32)) curSlot
          let __do_lift ← loadU64 mData MktOff.markPrice
          log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
            (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) s10 = .ok () s' := by
      rcases ite_sol_cases hM0 with hP | hZ
      · have hP := bind_loadU64_ok hP; have hP := bind_loadU64_ok hP; have ⟨_, hP⟩ := bind_require_ok hP
        rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa, wa, hP⟩
        rw [bind_ok_iff] at hP; rcases hP with ⟨_, sb, wb, hP⟩
        rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hP with ⟨_, _, hP⟩
        rw [bind_ok_iff] at hP; rcases hP with ⟨_, sc, hc, hP⟩
        rw [bind_ok_iff] at hP; rcases hP with ⟨_, s10, he, hT⟩
        have cA := ((CallerFramePres.of_storeU64 hfL (by decide) wa).trans (CallerFramePres.of_storeU64 hfS (by decide) wb)).trans (cf_creditTradeFee hd hm hc)
        exact ⟨s10, (cA.trans (cf_updatePremiumEwma hm (cA.1.room_after (need := 24) (hSp9.mono (by omega))) he)).mono (by omega), hT⟩
      · exact ⟨s9, CallerFramePres.refl s9 24, hZ⟩
    rcases hFeeBlk with ⟨s10, c10, hM0⟩
    have hSp10 : StackRoom s10 488 := c10.1.room_after (need := 488) hSp9
    have hOptInit : ∀ (fX : Ptr) (slotX : UInt64) (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8)
        (sideV kOff : UInt64) (cond : Bool) (st : SvmState) (rest : SolanaM Unit),
        (if cond = true then do
          storeU8 (Program.legPtrAt fX slotX) LegOff.side sideV.toUInt8
          let __do_lift ← loadU64 mData kOff
          storeU64 (Program.legPtrAt fX slotX) LegOff.entryK __do_lift
          Program.addU64At mData MktOff.activeLegs 1
          rest
        else rest) st = .ok () s' →
        ∃ st1, CallerFramePres 0 st st1 ∧ rest st1 = .ok () s' := fun fX slotX hfX hIdxX sideV kOff cond st rest hStep => by
      rcases ite_sol_cases hStep with hT | hF
      · have hLpX := legPtrAt_spanValid hfX hIdxX
        rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, w1, hT⟩
        have hT := bind_loadU64_ok hT
        rw [bind_ok_iff] at hT; rcases hT with ⟨_, sb, w2, hT⟩
        rw [bind_ok_iff] at hT; rcases hT with ⟨_, sc, w3, hR⟩
        exact ⟨sc, ((CallerFramePres.of_storeU8 hLpX (by decide) w1).trans (CallerFramePres.of_storeU64 hLpX (by decide) w2)).trans (CallerFramePres.of_addU64At hm (by decide) w3), hR⟩
      · exact ⟨st, CallerFramePres.refl st 0, hF⟩
    rcases hOptInit fLData slotL hfL hIdxL SIDE_LONG.toUInt64 MktOff.kLong _ s10 _ hM0 with ⟨s10a, c10a, hM0⟩
    rcases hOptInit fSData slotS hfS hIdxS SIDE_SHORT.toUInt64 MktOff.kShort _ s10a _ hM0 with ⟨s10b, c10b, hM0⟩
    have hLpL := legPtrAt_spanValid hfL hIdxL; have hLpS := legPtrAt_spanValid hfS hIdxS
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s10c, wRL, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s10d, wRS, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s11a, w1, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s11b, w2, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s11c, w3, hM0⟩
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s11d, w4, hM0⟩
    have c10_11d : CallerFramePres 0 s10 s11d :=
      (((((((c10a.trans c10b).trans (CallerFramePres.of_addU64At hLpL (by decide) wRL)).trans
        (CallerFramePres.of_addU64At hLpS (by decide) wRS)).trans (CallerFramePres.of_storeU64 hm (by decide) w1)).trans
        (CallerFramePres.of_storeU64 hm (by decide) w2)).trans (CallerFramePres.of_storeU64 hm (by decide) w3)).trans
        (CallerFramePres.of_storeU64 hm (by decide) w4)).mono (by omega)
    have hSp11d : StackRoom s11d 488 := c10_11d.1.room_after (need := 488) hSp10
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s11e, hDL, hM0⟩
    have cDL := cf_deriveAdlU64 (hSp11d.mono (by omega)) hDL
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s11f, w5, hM0⟩
    have c11f := cDL.trans (CallerFramePres.of_storeU64 hm (by decide) w5)
    have hSp11f : StackRoom s11f 480 := c11f.1.room_after (need := 480) hSp11d
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s11g, hDS, hM0⟩
    have cDS := cf_deriveAdlU64 (hSp11f.mono (by omega)) hDS
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s11, w6, hM0⟩
    have c11 := cDS.trans (CallerFramePres.of_storeU64 hm (by decide) w6)
    have hSp11 : StackRoom s11 472 := c11.1.room_after (need := 472) hSp11f
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s12, hSyL, hM0⟩
    have c12 := cf_syncLegMargins hfL hIdxL (hSp11.mono (by omega)) hSyL
    have hSp12 : StackRoom s12 432 := c12.1.room_after (need := 432) hSp11
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s13, hSyS, hM0⟩
    have c13 := cf_syncLegMargins hfS hIdxS (hSp12.mono (by omega)) hSyS
    have hSp13 : StackRoom s13 392 := c13.1.room_after (need := 392) hSp12
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s14, hImL, hM0⟩
    have c14 := cf_requirePortfolioIm (hSp13.mono (by omega)) hImL
    have hSp14 : StackRoom s14 200 := c14.1.room_after (need := 200) hSp13
    rw [bind_ok_iff] at hM0; rcases hM0 with ⟨_, s15, hImS, hM0⟩
    have c15 := cf_requirePortfolioIm (hSp14.mono (by omega)) hImS
    exact hLog s15 ((((((((((((((c02.trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c10_11d).trans c11f).trans c11).trans c12).trans c13).trans (c14.trans c15) |>.mono (by omega)) hM0
  · rcases ite_sol_cases hNot0 with hM1 | hNot01
    · -- Mode 1
      have ⟨_, hM1⟩ := bind_require_ok hM1
      rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hM1 with ⟨slotL, _, hM1⟩
      rcases bind_pureM_ok (findLegLoop_pure fSData _ 0) hM1 with ⟨slotS, _, hM1⟩
      have ⟨hSlB, hM1⟩ := bind_require_ok hM1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlB
      have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlB.1
      have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlB.2
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hM1 with ⟨_, _, hM1⟩
      rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hM1 with ⟨_, _, hM1⟩
      have hM1 := bind_loadU8_ok hM1; have hM1 := bind_loadU8_ok hM1; have ⟨_, hM1⟩ := bind_require_ok hM1
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s1, hSetL, hM1⟩
      have c1 := cf_settleAndRefreshLeg hd hm hfL hIdxL (hSpClk.mono (by omega)) hSetL
      have hSp1 : StackRoom s1 624 := c1.1.room_after (need := 624) hSpClk
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s2, hSetS, hM1⟩
      have c2 := cf_settleAndRefreshLeg hd hm hfS hIdxS (hSp1.mono (by omega)) hSetS
      have hSp2 : StackRoom s2 568 := c2.1.room_after (need := 568) hSp1
      have hM1 := bind_loadU64_ok hM1; have hM1 := bind_loadU64_ok hM1
      have hM1 := bind_loadU64_ok hM1; have hM1 := bind_loadU64_ok hM1
      have hM1 := bind_loadU64_ok hM1; have hM1 := bind_loadU64_ok hM1
      have ⟨_, hM1⟩ := bind_require_ok hM1
      have hCap : ∀ (a b c : UInt64) (st : SvmState) (k : UInt64 → SolanaM Unit), StackRoom st 8 →
          (if (b == c) = true then pure (if a < b then a else b) >>= k
           else Math.mulDiv64Ceil a b c >>= fun q => pure (if q < b then q else b) >>= k) st = .ok () s' →
          ∃ cap st1, CallerFramePres 8 st st1 ∧ k cap st1 = .ok () s' := fun a b c st k hsp hC => by
        rcases ite_sol_cases hC with hE | hM
        · rw [bind_ok_iff] at hE; rcases hE with ⟨cap, sa, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨_, hsa⟩; subst sa
          exact ⟨cap, st, CallerFramePres.refl st 8, hk⟩
        · rw [bind_ok_iff] at hM; rcases hM with ⟨q, sa, hm1, hM⟩
          rw [bind_ok_iff] at hM; rcases hM with ⟨cap, sb, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨_, hsb⟩; subst sb
          exact ⟨cap, sa, cf_mulDiv64Ceil hsp hm1, hk⟩
      rcases hCap _ _ _ s2 _ (hSp2.mono (by omega)) hM1 with ⟨capL, s3, c3, hM1⟩
      have hSp3 : StackRoom s3 560 := c3.1.room_after (need := 560) hSp2
      rcases hCap _ _ _ s3 _ (hSp3.mono (by omega)) hM1 with ⟨capS, s4, c4, hM1⟩
      have hSp4 : StackRoom s4 552 := c4.1.room_after (need := 552) hSp3
      have ⟨_, hM1⟩ := bind_require_ok hM1
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨redL, s5, hRL, hM1⟩
      have c5 := cf_proportionalRawRedU64 (hSp4.mono (by omega)) hRL
      have hSp5 : StackRoom s5 544 := c5.1.room_after (need := 544) hSp4
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨redS, s6, hRS, hM1⟩
      have c6 := cf_proportionalRawRedU64 (hSp5.mono (by omega)) hRS
      have hSp6 : StackRoom s6 536 := c6.1.room_after (need := 536) hSp5
      have ⟨_, hM1⟩ := bind_require_ok hM1; have ⟨_, hM1⟩ := bind_require_ok hM1
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s7a, w1, hM1⟩
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s7b, w2, hM1⟩
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s7c, w3, hM1⟩
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s7d, w4, hM1⟩
      have c7d := (((CallerFramePres.of_storeU64 hm (by decide) w1).trans (CallerFramePres.of_storeU64 hm (by decide) w2)).trans
        (CallerFramePres.of_storeU64 hm (by decide) w3)).trans (CallerFramePres.of_storeU64 hm (by decide) w4)
      have hSp7d : StackRoom s7d 536 := c7d.1.room_after (need := 536) hSp6
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s7e, hDL, hM1⟩
      have cDL := cf_deriveAdlU64 (hSp7d.mono (by omega)) hDL
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s7f, w5, hM1⟩
      have c7f := cDL.trans (CallerFramePres.of_storeU64 hm (by decide) w5)
      have hSp7f : StackRoom s7f 528 := c7f.1.room_after (need := 528) hSp7d
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s7g, hDS, hM1⟩
      have cDS := cf_deriveAdlU64 (hSp7f.mono (by omega)) hDS
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s8a, w6, hM1⟩
      have hLpL := legPtrAt_spanValid hfL hIdxL; have hLpS := legPtrAt_spanValid hfS hIdxS
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s8b, w7, hM1⟩
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s8c, w8, hM1⟩
      have c8c := ((cDS.trans (CallerFramePres.of_storeU64 hm (by decide) w6)).trans
        (CallerFramePres.of_storeU64 hLpL (by decide) w7)).trans (CallerFramePres.of_storeU64 hLpS (by decide) w8)
      have hOptClr : ∀ (fX : Ptr) (slotX : UInt64) (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8)
          (cond : Bool) (st : SvmState) (rest : SolanaM Unit),
          (if cond = true then do storeU8 (Program.legPtrAt fX slotX) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1; rest else rest) st = .ok () s' →
          ∃ st1, CallerFramePres 0 st st1 ∧ rest st1 = .ok () s' := fun fX slotX hfX hIdxX cond st rest hStep => by
        rcases ite_sol_cases hStep with hT | hF
        · have hLpX := legPtrAt_spanValid hfX hIdxX
          rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, wa, hT⟩
          rw [bind_ok_iff] at hT; rcases hT with ⟨_, sb, wb, hR⟩
          exact ⟨sb, (CallerFramePres.of_storeU8 hLpX (by decide) wa).trans (CallerFramePres.of_subU64At hm (by decide) wb), hR⟩
        · exact ⟨st, CallerFramePres.refl st 0, hF⟩
      rcases hOptClr fLData slotL hfL hIdxL _ s8c _ hM1 with ⟨s8d, c8d, hM1⟩
      rcases hOptClr fSData slotS hfS hIdxS _ s8d _ hM1 with ⟨s8, c8, hM1⟩
      have c78 := ((c7d.trans c7f).trans c8c).trans (c8d.trans c8)
      have hSp8 : StackRoom s8 520 := c78.1.room_after (need := 520) hSp6
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s9, hSyL, hM1⟩
      have c9 := cf_syncLegMargins hfL hIdxL (hSp8.mono (by omega)) hSyL
      have hSp9 : StackRoom s9 480 := c9.1.room_after (need := 480) hSp8
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s10, hSyS, hM1⟩
      have c10 := cf_syncLegMargins hfS hIdxS (hSp9.mono (by omega)) hSyS
      have hSp10 : StackRoom s10 440 := c10.1.room_after (need := 440) hSp9
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s11, hSpr, hM1⟩
      have c11 := cf_applyExecSpread hfS hfL (hSp10.mono (by omega)) hSpr
      have hSp11 : StackRoom s11 424 := c11.1.room_after (need := 424) hSp10
      have hM1 := bind_loadU64_ok hM1
      have hOptIm : ∃ s12, CallerFramePres 192 s11 s12 ∧
          (Program.freeLegIfEmpty fLData slotL >>= fun _ =>
            Program.freeLegIfEmpty fSData slotS >>= fun _ =>
            loadU64 mData MktOff.markPrice >>= fun __do_lift =>
            log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
              (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) s12 = .ok () s' := by
        rcases ite_sol_cases hM1 with hIm | hSk
        · rcases ite_sol_cases hIm with hS | hL
          · rw [bind_ok_iff] at hS; rcases hS with ⟨_, s12, hi, ht⟩
            exact ⟨s12, cf_requirePortfolioIm (hSp11.mono (by omega)) hi, ht⟩
          · rw [bind_ok_iff] at hL; rcases hL with ⟨_, s12, hi, ht⟩
            exact ⟨s12, cf_requirePortfolioIm (hSp11.mono (by omega)) hi, ht⟩
        · exact ⟨s11, CallerFramePres.refl s11 192, hSk⟩
      rcases hOptIm with ⟨s12, c12, hM1⟩
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s13, hFrL, hM1⟩
      have c13 := cf_freeLegIfEmpty hfL hIdxL hFrL
      rw [bind_ok_iff] at hM1; rcases hM1 with ⟨_, s14, hFrS, hM1⟩
      have c14 := cf_freeLegIfEmpty hfS hIdxS hFrS
      exact hLog s14 (((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c78).trans c9).trans c10).trans c11).trans c12).trans (c13.trans c14) |>.mono (by omega)) hM1
    · rcases ite_sol_cases hNot01 with hM23 | hFail
      · -- Mode 2 / 3
        have ⟨_, hM23⟩ := bind_require_ok hM23
        have hM23 : (do
            let oiSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort)
            let rMktSide ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
            SolanaM.require (decide (oiSide > 0) && decide (s.readU64 (argsPtr + 16) ≤ oiSide)) PErr.invalidParams
            let slotSell ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
            SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
            Program.requireKeyEq (s.readU64 (argsPtr + 0)) (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
            let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side
            SolanaM.require (__do_lift == if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let slotBuy ← Program.findOrAllocLegSlot fSData (s.readU64 (argsPtr + 0)) (sClk.readU64 (mData + MktOff.marketId))
            let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
            SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
            let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false false
            let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false false
            let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
            SolanaM.require (decide (rSell > 0) && decide (rMktSide > 0)) PErr.invalidParams
            let capSell ←
              if (oiSide == rMktSide) = true then pure (if rSell < oiSide then rSell else oiSide)
              else do let q ← Math.mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
            SolanaM.require (decide (s.readU64 (argsPtr + 16) ≤ capSell)) PErr.invalidParams
            let rawXfer ← Program.proportionalRawRedU64 (s.readU64 (argsPtr + 16)) rSell rMktSide oiSide
            SolanaM.require (decide (rawXfer > 0) && decide (rSell ≥ rawXfer)) PErr.invalidParams
            storeU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis (rSell - rawXfer)
            if (rSell - rawXfer == 0) = true then do
              storeU8 (Program.legPtrAt fLData slotSell) LegOff.side SIDE_FLAT
              Program.subU64At mData MktOff.activeLegs 1
            else pure ()
            Program.syncLegMargins mData fLData slotSell curSlot
            if (s.readU8 (argsPtr + 8) == 2) = true then Program.applyExecSpread mData fSData fLData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24))
            else Program.applyExecSpread mData fLData fSData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24))
            let markP ← loadU64 mData MktOff.markPrice
            let __do_lift ← loadU64 mData MktOff.tradeFeeBps
            let fee ← Program.computeMarginReq (s.readU64 (argsPtr + 16)) markP __do_lift
            if fee > 0 then do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
              Program.updatePremiumEwma mData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) markP oiSide fee
            else pure ()
            if (sBuy == SIDE_FLAT) = true then do
              storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT)
              let __do_lift ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.kLong else MktOff.kShort)
              storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK __do_lift
              Program.addU64At mData MktOff.activeLegs 1
            else pure ()
            Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
            Program.syncLegMargins mData fSData slotBuy curSlot
            Program.requirePortfolioIm fSData (s.readU64 (argsPtr + 32)) curSlot
            if (s.readU64 (argsPtr + 24) != 0 && s.readU64 (argsPtr + 24) != markP) = true then
              if ((s.readU8 (argsPtr + 8) == 2 && decide (s.readU64 (argsPtr + 24) < markP)) ||
                  (s.readU8 (argsPtr + 8) == 3 && decide (s.readU64 (argsPtr + 24) > markP))) = true then
                Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot
              else pure ()
            else pure ()
            Program.freeLegIfEmpty fLData slotSell
            let __do_lift ← loadU64 mData MktOff.markPrice
            log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
              (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) sClk = .ok () s' := by
          rcases ite_sol_cases hM23 with hA | hW
          · rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hA with ⟨_, _, ht⟩; exact ht
          · exact hW
        have hM23 := bind_loadU64_ok hM23; have hM23 := bind_loadU64_ok hM23; have ⟨_, hM23⟩ := bind_require_ok hM23
        rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hM23 with ⟨slotSell, _, hM23⟩
        have ⟨hSlB, hM23⟩ := bind_require_ok hM23
        have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
        rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hM23 with ⟨_, _, hM23⟩
        have hM23 := bind_loadU8_ok hM23; have ⟨_, hM23⟩ := bind_require_ok hM23
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨slotBuy, s1, hAlloc, hM23⟩
        have ⟨c1, hIdxBuy⟩ := cf_findOrAllocLegSlot hfS hAlloc
        have hSp1 : StackRoom s1 680 := c1.1.room_after (need := 680) hSpClk
        have hM23 := bind_loadU8_ok hM23; have ⟨_, hM23⟩ := bind_require_ok hM23
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s2, hSetL, hM23⟩
        have c2 := cf_settleAndRefreshLeg hd hm hfL hIdxSell (hSp1.mono (by omega)) hSetL
        have hSp2 : StackRoom s2 624 := c2.1.room_after (need := 624) hSp1
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s3, hSetS, hM23⟩
        have c3 := cf_settleAndRefreshLeg hd hm hfS hIdxBuy (hSp2.mono (by omega)) hSetS
        have hSp3 : StackRoom s3 568 := c3.1.room_after (need := 568) hSp2
        have hM23 := bind_loadU64_ok hM23; have ⟨_, hM23⟩ := bind_require_ok hM23
        have hCap : ∀ (k : UInt64 → SolanaM Unit),
            (if (sClk.readU64 (mData + if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort) ==
                 sClk.readU64 (mData + if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)) = true
             then pure (if s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) <
                  sClk.readU64 (mData + if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort)
                then s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)
                else sClk.readU64 (mData + if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort)) >>= k
             else Math.mulDiv64Ceil (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis))
                  (sClk.readU64 (mData + if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort))
                  (sClk.readU64 (mData + if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)) >>=
                fun q => pure (if q < sClk.readU64 (mData + if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort)
                  then q else sClk.readU64 (mData + if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort)) >>= k) s3 = .ok () s' →
            ∃ capSell s4, CallerFramePres 8 s3 s4 ∧ k capSell s4 = .ok () s' := fun k hC => by
          rcases ite_sol_cases hC with hE | hM
          · rw [bind_ok_iff] at hE; rcases hE with ⟨cap, sa, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨_, hsa⟩; subst sa
            exact ⟨cap, s3, CallerFramePres.refl s3 8, hk⟩
          · rw [bind_ok_iff] at hM; rcases hM with ⟨q, sa, hm1, hM⟩
            rw [bind_ok_iff] at hM; rcases hM with ⟨cap, sb, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨_, hsb⟩; subst sb
            exact ⟨cap, sa, cf_mulDiv64Ceil (hSp3.mono (by omega)) hm1, hk⟩
        rcases hCap _ hM23 with ⟨capSell, s4, c4, hM23⟩
        have ⟨_, hM23⟩ := bind_require_ok hM23
        have hSp4 : StackRoom s4 560 := c4.1.room_after (need := 560) hSp3
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨rawXfer, s5, hRed, hM23⟩
        have c5 := cf_proportionalRawRedU64 (hSp4.mono (by omega)) hRed
        have hSp5 : StackRoom s5 552 := c5.1.room_after (need := 552) hSp4
        have ⟨_, hM23⟩ := bind_require_ok hM23
        have hLpSell := legPtrAt_spanValid hfL hIdxSell; have hLpBuy := legPtrAt_spanValid hfS hIdxBuy
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s6a, wSell, hM23⟩
        have c6a := CallerFramePres.of_storeU64 hLpSell (by decide) wSell
        have hOptClr : ∀ (rest : SolanaM Unit),
            (if (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer == 0) = true then do
              storeU8 (Program.legPtrAt fLData slotSell) LegOff.side SIDE_FLAT
              Program.subU64At mData MktOff.activeLegs 1
              rest
            else rest) s6a = .ok () s' →
            ∃ s6, CallerFramePres 0 s6a s6 ∧ rest s6 = .ok () s' := fun rest hStep => by
          rcases ite_sol_cases hStep with hT | hF
          · rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, wa, hT⟩
            rw [bind_ok_iff] at hT; rcases hT with ⟨_, sb, wb, hRest⟩
            exact ⟨sb, (CallerFramePres.of_storeU8 hLpSell (by decide) wa).trans (CallerFramePres.of_subU64At hm (by decide) wb), hRest⟩
          · exact ⟨s6a, CallerFramePres.refl s6a 0, hF⟩
        rcases hOptClr _ hM23 with ⟨s6, c6b, hM23⟩
        have c6 := c6a.trans c6b
        have hSp6 : StackRoom s6 552 := c6.1.room_after (need := 552) hSp5
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s7, hSyL, hM23⟩
        have c7 := cf_syncLegMargins hfL hIdxSell (hSp6.mono (by omega)) hSyL
        have hSp7 : StackRoom s7 512 := c7.1.room_after (need := 512) hSp6
        have hOptSpr : ∀ (rest : SolanaM Unit),
            (if (s.readU8 (argsPtr + 8) == 2) = true then
              Program.applyExecSpread mData fSData fLData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) >>= fun _ => rest
             else
              Program.applyExecSpread mData fLData fSData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) >>= fun _ => rest) s7 = .ok () s' →
            ∃ s8, CallerFramePres 16 s7 s8 ∧ rest s8 = .ok () s' := fun rest hStep => by
          rcases ite_sol_cases hStep with h2 | h3
          · rw [bind_ok_iff] at h2; rcases h2 with ⟨_, s8, hSpr, hRest⟩
            exact ⟨s8, cf_applyExecSpread hfS hfL (hSp7.mono (by omega)) hSpr, hRest⟩
          · rw [bind_ok_iff] at h3; rcases h3 with ⟨_, s8, hSpr, hRest⟩
            exact ⟨s8, cf_applyExecSpread hfL hfS (hSp7.mono (by omega)) hSpr, hRest⟩
        rcases hOptSpr _ hM23 with ⟨s8, c8, hM23⟩
        have hSp8 : StackRoom s8 496 := c8.1.room_after (need := 496) hSp7
        have hM23 := bind_loadU64_ok hM23; have hM23 := bind_loadU64_ok hM23
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨fee, s9, hFee, hM23⟩
        have c9 := cf_computeMarginReq (hSp8.mono (by omega)) hFee
        have hSp9 : StackRoom s9 480 := c9.1.room_after (need := 480) hSp8
        have hOptFee : ∀ (rest : SolanaM Unit),
            (if fee > 0 then do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
              Program.updatePremiumEwma mData (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24))
                (s8.readU64 (mData + MktOff.markPrice))
                (sClk.readU64 (mData + if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.oiLong else MktOff.oiShort)) fee
              rest
            else rest) s9 = .ok () s' →
            ∃ s10, CallerFramePres 24 s9 s10 ∧ rest s10 = .ok () s' := fun rest hStep => by
          rcases ite_sol_cases hStep with hP | hZ
          · have hP := bind_loadU64_ok hP; have ⟨_, hP⟩ := bind_require_ok hP
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, sa, wa, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, sb, hc, hP⟩
            rw [bind_ok_iff] at hP; rcases hP with ⟨_, s10, he, hRest⟩
            have cA := (CallerFramePres.of_storeU64 hfS (by decide) wa).trans (cf_creditTradeFee hd hm hc)
            exact ⟨s10, (cA.trans (cf_updatePremiumEwma hm (cA.1.room_after (need := 24) (hSp9.mono (by omega))) he)).mono (by omega), hRest⟩
          · exact ⟨s9, CallerFramePres.refl s9 24, hZ⟩
        rcases hOptFee _ hM23 with ⟨s10, c10, hM23⟩
        have hSp10 : StackRoom s10 456 := c10.1.room_after (need := 456) hSp9
        have hOptInit : ∀ (rest : SolanaM Unit),
            (if (s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) == SIDE_FLAT) = true then do
              storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if (s.readU8 (argsPtr + 8) == 2) = true then SIDE_LONG else SIDE_SHORT)
              let __do_lift ← loadU64 mData (if (s.readU8 (argsPtr + 8) == 2) = true then MktOff.kLong else MktOff.kShort)
              storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK __do_lift
              Program.addU64At mData MktOff.activeLegs 1
              rest
            else rest) s10 = .ok () s' →
            ∃ s11a, CallerFramePres 0 s10 s11a ∧ rest s11a = .ok () s' := fun rest hStep => by
          rcases ite_sol_cases hStep with hT | hF
          · rw [bind_ok_iff] at hT; rcases hT with ⟨_, sa, w1, hT⟩
            have hT := bind_loadU64_ok hT
            rw [bind_ok_iff] at hT; rcases hT with ⟨_, sb, w2, hT⟩
            rw [bind_ok_iff] at hT; rcases hT with ⟨_, s11a, w3, hRest⟩
            exact ⟨s11a, ((CallerFramePres.of_storeU8 hLpBuy (by decide) w1).trans (CallerFramePres.of_storeU64 hLpBuy (by decide) w2)).trans (CallerFramePres.of_addU64At hm (by decide) w3), hRest⟩
          · exact ⟨s10, CallerFramePres.refl s10 0, hF⟩
        rcases hOptInit _ hM23 with ⟨s11a, c11a, hM23⟩
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s11, wAdd, hM23⟩
        have c11 := c11a.trans (CallerFramePres.of_addU64At hLpBuy (by decide) wAdd)
        have hSp11 : StackRoom s11 456 := c11.1.room_after (need := 456) hSp10
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s12, hSyS, hM23⟩
        have c12 := cf_syncLegMargins hfS hIdxBuy (hSp11.mono (by omega)) hSyS
        have hSp12 : StackRoom s12 416 := c12.1.room_after (need := 416) hSp11
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s13, hImS, hM23⟩
        have c13 := cf_requirePortfolioIm (hSp12.mono (by omega)) hImS
        have hSp13 : StackRoom s13 224 := c13.1.room_after (need := 224) hSp12
        have hOptImL : ∀ (rest : SolanaM Unit),
            (if (s.readU64 (argsPtr + 24) != 0 && s.readU64 (argsPtr + 24) != s8.readU64 (mData + MktOff.markPrice)) = true then
              if ((s.readU8 (argsPtr + 8) == 2 && decide (s.readU64 (argsPtr + 24) < s8.readU64 (mData + MktOff.markPrice))) ||
                  (s.readU8 (argsPtr + 8) == 3 && decide (s.readU64 (argsPtr + 24) > s8.readU64 (mData + MktOff.markPrice)))) = true then
                Program.requirePortfolioIm fLData (s.readU64 (argsPtr + 32)) curSlot >>= fun _ => rest
              else rest
            else rest) s13 = .ok () s' →
            ∃ s14, CallerFramePres 192 s13 s14 ∧ rest s14 = .ok () s' := fun rest hStep => by
          rcases ite_sol_cases hStep with h1 | h0
          · rcases ite_sol_cases h1 with hI | h0'
            · rw [bind_ok_iff] at hI; rcases hI with ⟨_, s14, hImL, hRest⟩
              exact ⟨s14, cf_requirePortfolioIm (hSp13.mono (by omega)) hImL, hRest⟩
            · exact ⟨s13, CallerFramePres.refl s13 192, h0'⟩
          · exact ⟨s13, CallerFramePres.refl s13 192, h0⟩
        rcases hOptImL _ hM23 with ⟨s14, c14, hM23⟩
        rw [bind_ok_iff] at hM23; rcases hM23 with ⟨_, s15, hFrL, hM23⟩
        have c15 := cf_freeLegIfEmpty hfL hIdxSell hFrL
        exact hLog s15 ((((((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12).trans c13).trans c14).trans c15 |>.mono (by omega)) hM23
      · rw [bind_ok_iff] at hFail; rcases hFail with ⟨_, _, hErr, _⟩
        unfold SolanaM.fail at hErr; cases hErr

/-! #### 5B. Svm-Level Portfolio Capital, Leg Cleanliness, & Loss Potential -/

/-- Svm-level total portfolio capital `freeCapital + totalLockedMm` (matches `Spec.acctPflTotalCap`). -/
def svmPflTotalCap (fData : Ptr) (s : SvmState) : Nat :=
  (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat

/-- Svm-level portfolio leg cleanliness invariant (matches `Spec.PflLegsClean`):
    any active leg slot with `rawBasis = 0` has `side = SIDE_FLAT`. -/
def SvmPflLegsClean (fData : Ptr) (s : SvmState) : Prop :=
  ∀ i : UInt64, i.toNat < 8 →
    s.readU8 (Program.legPtrAt fData i + LegOff.active) ≠ 0 →
    s.readU64 (Program.legPtrAt fData i + LegOff.rawBasis) = 0 →
    s.readU8 (Program.legPtrAt fData i + LegOff.side) = SIDE_FLAT

/-- Pre-state settlement loss of slot `i` of `fData` against market `mData` (matches `Spec.acctLegSettleLoss`). -/
def svmLegLossAt (mData fData : Ptr) (i : UInt64) (s : SvmState) : Nat :=
  let lp := Program.legPtrAt fData i
  let side := s.readU8 (lp + LegOff.side)
  let rawB := (s.readU64 (lp + LegOff.rawBasis)).toNat
  let entryK := (s.readU64 (lp + LegOff.entryK)).toNat
  let kSide := (s.readU64 (mData + if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat
  if s.readU8 (lp + LegOff.active) ≠ 0 ∧
     s.readU64 (lp + LegOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
     side ≠ SIDE_FLAT ∧ 0 < rawB ∧ kSide < entryK
  then mulDivCeilSatNat rawB (entryK - kSide) POS_SCALE.toNat
  else 0

/-- Sum of `svmLegLossAt` across all `MAX_LEGS = 8` slots of `fData` on market `mData`
    (matches `Spec.acctPflMktLossSum`). -/
def svmPflMktLossSum (mData fData : Ptr) (s : SvmState) : Nat :=
  svmLegLossAt mData fData 0 s + svmLegLossAt mData fData 1 s +
  svmLegLossAt mData fData 2 s + svmLegLossAt mData fData 3 s +
  svmLegLossAt mData fData 4 s + svmLegLossAt mData fData 5 s +
  svmLegLossAt mData fData 6 s + svmLegLossAt mData fData 7 s

theorem legPtrAt_disj_slots {fData i j : UInt64} (hf : PflPtrValid fData)
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j) :
    spansDisjoint (Program.legPtrAt fData i) PflOff.legStride (Program.legPtrAt fData j) PflOff.legStride := by
  have hni := legPtrAt_toNat hf hi
  have hnj := legPtrAt_toNat hf hj
  have hStr : PflOff.legStride.toNat = 104 := rfl
  have hneN : i.toNat ≠ j.toNat := fun h => hne (UInt64.toNat_inj.mp h)
  unfold spansDisjoint; rw [hni, hnj, hStr]
  by_cases hlt : i.toNat < j.toNat
  · left; omega
  · right; omega

theorem svmLegLossAt_eq_of_fields {mData fData i : UInt64} {s1 s2 : SvmState}
    (hMidM : s2.readU64 (mData + MktOff.marketId) = s1.readU64 (mData + MktOff.marketId))
    (hKL : s2.readU64 (mData + MktOff.kLong) = s1.readU64 (mData + MktOff.kLong))
    (hKS : s2.readU64 (mData + MktOff.kShort) = s1.readU64 (mData + MktOff.kShort))
    (hAct : s2.readU8 (Program.legPtrAt fData i + LegOff.active) = s1.readU8 (Program.legPtrAt fData i + LegOff.active))
    (hSide : s2.readU8 (Program.legPtrAt fData i + LegOff.side) = s1.readU8 (Program.legPtrAt fData i + LegOff.side))
    (hMidL : s2.readU64 (Program.legPtrAt fData i + LegOff.marketId) = s1.readU64 (Program.legPtrAt fData i + LegOff.marketId))
    (hRaw : s2.readU64 (Program.legPtrAt fData i + LegOff.rawBasis) = s1.readU64 (Program.legPtrAt fData i + LegOff.rawBasis))
    (hEK : s2.readU64 (Program.legPtrAt fData i + LegOff.entryK) = s1.readU64 (Program.legPtrAt fData i + LegOff.entryK)) :
    svmLegLossAt mData fData i s2 = svmLegLossAt mData fData i s1 := by
  unfold svmLegLossAt
  dsimp only
  rw [hMidM, hAct, hSide, hMidL, hRaw, hEK]
  by_cases hL : (s1.readU8 (Program.legPtrAt fData i + LegOff.side) == SIDE_LONG) = true
  · simp only [hL, ↓reduceIte, hKL]
  · simp only [hL, Bool.false_eq_true, ↓reduceIte, hKS]

theorem svmLegLossAt_zero_of_side_flat {mData fData i : UInt64} {s : SvmState}
    (h : s.readU8 (Program.legPtrAt fData i + LegOff.side) = SIDE_FLAT) :
    svmLegLossAt mData fData i s = 0 := by
  unfold svmLegLossAt; dsimp only; rw [h]; simp

theorem svmLegLossAt_zero_of_inactive {mData fData i : UInt64} {s : SvmState}
    (h : s.readU8 (Program.legPtrAt fData i + LegOff.active) = 0) :
    svmLegLossAt mData fData i s = 0 := by
  unfold svmLegLossAt; dsimp only; rw [h]; simp

theorem svmLegLossAt_zero_of_entryK_eq {mData fData i : UInt64} {s : SvmState}
    (h : s.readU64 (Program.legPtrAt fData i + LegOff.entryK) =
      s.readU64 (mData + if s.readU8 (Program.legPtrAt fData i + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) :
    svmLegLossAt mData fData i s = 0 := by
  unfold svmLegLossAt; dsimp only; rw [h]; simp

private theorem u64_lt_8_cases {i : UInt64} (hi : i.toNat < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨
         i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h
  · exact Or.inl (UInt64.toNat_inj.mp h)
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
  · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))

theorem svmLegLossAt_le_sum {mData fData idx : UInt64} {s : SvmState} (hIdx : idx.toNat < 8) :
    svmLegLossAt mData fData idx s ≤ svmPflMktLossSum mData fData s := by
  unfold svmPflMktLossSum
  rcases u64_lt_8_cases hIdx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem svmPflMktLossSum_single_slot_zero {mData fData idx : UInt64} {s s' : SvmState}
    (hIdx : idx.toNat < 8)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ idx → svmLegLossAt mData fData j s' = svmLegLossAt mData fData j s)
    (hZero : svmLegLossAt mData fData idx s' = 0) :
    svmLegLossAt mData fData idx s + svmPflMktLossSum mData fData s' = svmPflMktLossSum mData fData s := by
  unfold svmPflMktLossSum
  rcases u64_lt_8_cases hIdx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hZero, hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide), hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hZero, hOther 2 (by decide) (by decide), hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hZero, hOther 3 (by decide) (by decide),
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide), hZero,
        hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hZero, hOther 5 (by decide) (by decide), hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hZero, hOther 6 (by decide) (by decide),
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide), hZero,
        hOther 7 (by decide) (by decide)]; omega
  · rw [hOther 0 (by decide) (by decide), hOther 1 (by decide) (by decide), hOther 2 (by decide) (by decide),
        hOther 3 (by decide) (by decide), hOther 4 (by decide) (by decide), hOther 5 (by decide) (by decide),
        hOther 6 (by decide) (by decide), hZero]; omega

theorem svmPflMktLossSum_eq_of_slots {mData fData : UInt64} {s s' : SvmState}
    (hAll : ∀ j : UInt64, j.toNat < 8 → svmLegLossAt mData fData j s' = svmLegLossAt mData fData j s) :
    svmPflMktLossSum mData fData s' = svmPflMktLossSum mData fData s := by
  unfold svmPflMktLossSum
  rw [hAll 0 (by decide), hAll 1 (by decide), hAll 2 (by decide), hAll 3 (by decide),
      hAll 4 (by decide), hAll 5 (by decide), hAll 6 (by decide), hAll 7 (by decide)]

theorem svmPflLegsClean_of_single_slot {fData idx : UInt64} {s s' : SvmState}
    (hClean : SvmPflLegsClean fData s)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
      s'.readU8 (Program.legPtrAt fData j + LegOff.active) = s.readU8 (Program.legPtrAt fData j + LegOff.active) ∧
      s'.readU8 (Program.legPtrAt fData j + LegOff.side) = s.readU8 (Program.legPtrAt fData j + LegOff.side) ∧
      s'.readU64 (Program.legPtrAt fData j + LegOff.rawBasis) = s.readU64 (Program.legPtrAt fData j + LegOff.rawBasis))
    (hSlot : s'.readU8 (Program.legPtrAt fData idx + LegOff.active) ≠ 0 →
      s'.readU64 (Program.legPtrAt fData idx + LegOff.rawBasis) = 0 →
      s'.readU8 (Program.legPtrAt fData idx + LegOff.side) = SIDE_FLAT) :
    SvmPflLegsClean fData s' := fun j hj hAct hRaw => by
  by_cases hEq : j = idx
  · subst hEq; exact hSlot hAct hRaw
  · have ⟨hA, hS, hR⟩ := hOther j hj hEq
    rw [hS]; exact hClean j hj (by rw [← hA]; exact hAct) (by rw [← hR]; exact hRaw)

/-! #### 5C. `TradeCoreCapPost` & Unified `TradeCorePost` (Item 2) -/

/-- **Item 2 Exact Per-Portfolio Capital, Fee, Spread, & Settlement-Loss Postcondition**:
    Bounds BOTH portfolios' `totalCap = freeCapital + totalLockedMm` loss across `tradeCore`
    (`mode ∈ {0,1,2,3}`) and `tradeNettedCore` (`mode = 4`) by exact byte-linked protocol terms:
    - `feeL, feeS ≤ maxTradeFeeNat mode qty markP feeBps` with `feeL + feeS = ΔrewardAccrued`,
    - `spreadLPaid + spreadSPaid ≤ maxTradeSpreadNat mode qty execPrice markP`,
    - exact `maxMoveBps` spread clamp whenever clamping is active,
    - `svmPflTotalCap fX s ≤ svmPflTotalCap fX s' + settleLossX + feeX + spreadXPaid`,
    - `settleLossX ≤ svmPflMktLossSum mData fX s` (unconditionally for `mode ≠ 4`, and under
      `SvmPflLegsClean` for `mode = 4`), plus exact telescoping
      `settleLossX + svmPflMktLossSum mData fX s' ≤ svmPflMktLossSum mData fX s` under `SvmPflLegsClean`. -/
def TradeCoreCapPost (mData fLData fSData : Ptr)
    (mode : UInt8) (qty execPrice : Nat) (allowWideClose : UInt8) (s s' : SvmState) : Prop :=
  let markP := (s.readU64 (mData + MktOff.markPrice)).toNat
  let feeBps := (s.readU64 (mData + MktOff.tradeFeeBps)).toNat
  let maxMoveBps := (s.readU64 (mData + MktOff.maxMoveBps)).toNat
  0 < qty ∧
  (mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
  (((mode = 0 ∨ mode = 2 ∨ mode = 3) ∨ ((mode = 1 ∨ mode = 4) ∧ allowWideClose = 0)) →
    execPrice ≠ 0 →
    natAbsDiff execPrice markP ≤ mulDivNat markP maxMoveBps BPS_DEN.toNat) ∧
  (SvmPflLegsClean fLData s → SvmPflLegsClean fLData s') ∧
  (SvmPflLegsClean fSData s → SvmPflLegsClean fSData s') ∧
  ∃ settleLossL settleLossS feeL feeS spreadLPaid spreadSPaid : Nat,
    feeL ≤ maxTradeFeeNat mode qty markP feeBps ∧
    feeS ≤ maxTradeFeeNat mode qty markP feeBps ∧
    feeL + feeS = (s'.readU64 (mData + MktOff.rewardAccrued)).toNat - (s.readU64 (mData + MktOff.rewardAccrued)).toNat ∧
    spreadLPaid + spreadSPaid ≤ maxTradeSpreadNat mode qty execPrice markP ∧
    svmPflTotalCap fLData s ≤ svmPflTotalCap fLData s' + settleLossL + feeL + spreadLPaid ∧
    svmPflTotalCap fSData s ≤ svmPflTotalCap fSData s' + settleLossS + feeS + spreadSPaid ∧
    ((mode ≠ 4 ∨ SvmPflLegsClean fLData s) → settleLossL ≤ svmPflMktLossSum mData fLData s) ∧
    ((mode ≠ 4 ∨ SvmPflLegsClean fSData s) → settleLossS ≤ svmPflMktLossSum mData fSData s) ∧
    (SvmPflLegsClean fLData s → settleLossL + svmPflMktLossSum mData fLData s' ≤ svmPflMktLossSum mData fLData s) ∧
    (SvmPflLegsClean fSData s → settleLossS + svmPflMktLossSum mData fSData s' ≤ svmPflMktLossSum mData fSData s)

theorem TradeCoreCapPost.symm_pfl {mData fLData fSData : Ptr} {mode : UInt8}
    {qty execPrice : Nat} {allowWideClose : UInt8} {s s' : SvmState}
    (h : TradeCoreCapPost mData fSData fLData mode qty execPrice allowWideClose s s') :
    TradeCoreCapPost mData fLData fSData mode qty execPrice allowWideClose s s' := by
  rcases h with ⟨hq, hm, hcl, hclS, hclL, sS, sL, fS, fL, spS, spL, hfS, hfL, hRew, hSp, hCapS, hCapL, hLeS, hLeL, hTelS, hTelL⟩
  exact ⟨hq, hm, hcl, hclL, hclS, sL, sS, fL, fS, spL, spS, hfL, hfS, by omega, by omega, hCapL, hCapS, hLeL, hLeS, hTelL, hTelS⟩

/-- **Unified `TradeCorePost`**: combines `TradeCoreCorePost` (4-bucket conservation, fronting-NAV
    invariants, S1(a), 1-ULP ADL pro-rata, P4 value conservation) with `TradeCoreCapPost`
    (Item 2 exact per-portfolio capital/fee/spread/settlement-loss bounds). -/
def TradeCorePost (dData mData fLData fSData : Ptr) (nStack : Nat)
    (mode : UInt8) (qty execPrice : Nat) (allowWideClose : UInt8) (s s' : SvmState) : Prop :=
  TradeCoreCorePost dData mData fLData fSData nStack s s' ∧
  TradeCoreCapPost mData fLData fSData mode qty execPrice allowWideClose s s'

theorem TradeCorePost.mono {dData mData fLData fSData : Ptr} {n1 n2 : Nat}
    {mode : UInt8} {qty execPrice : Nat} {allowWideClose : UInt8} {s s' : SvmState}
    (h : TradeCorePost dData mData fLData fSData n1 mode qty execPrice allowWideClose s s')
    (hle : n1 ≤ n2) :
    TradeCorePost dData mData fLData fSData n2 mode qty execPrice allowWideClose s s' :=
  ⟨h.1.mono hle, h.2⟩

theorem TradeCorePost.symm_pfl {dData mData fLData fSData : Ptr} {n : Nat}
    {mode : UInt8} {qty execPrice : Nat} {allowWideClose : UInt8} {s s' : SvmState}
    (h : TradeCorePost dData mData fSData fLData n mode qty execPrice allowWideClose s s') :
    TradeCorePost dData mData fLData fSData n mode qty execPrice allowWideClose s s' :=
  ⟨h.1.symm_pfl, h.2.symm_pfl⟩

/-! #### 5D. Exact Proofs of `kernel_tradeCore_cap_spec`, `kernel_tradeNettedCore_cap_spec`,
              `kernel_tradeCore_spec`, and `kernel_tradeNettedCore_spec` -/

private theorem memEqOutside_leg_fields_eq {fX j : UInt64} {s1 s2 : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fX) (hj : j.toNat < 8)
    (hMem : memEqOutside s2.mem s1.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (Program.legPtrAt fX j) PflOff.legStride x → ¬ R x) :
    let lp := Program.legPtrAt fX j
    s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
    s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
    s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
    s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
    s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := by
  have hLpV := legPtrAt_spanValid hf hj
  refine ⟨hLpV.memEqOutside_readU8 (off := LegOff.active) (by decide) hMem (fun hr =>
            hDisj _ (hLpV.inSpan_sub (off := LegOff.active) (w := 1) (by decide)
              ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩) hr),
          hLpV.memEqOutside_readU8 (off := LegOff.side) (by decide) hMem (fun hr =>
            hDisj _ (hLpV.inSpan_sub (off := LegOff.side) (w := 1) (by decide)
              ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩) hr),
          hLpV.memEqOutside_readU64 (off := LegOff.marketId) (by decide) hMem (fun x hx hr =>
            hDisj x (hLpV.inSpan_sub (by decide) hx) hr),
          hLpV.memEqOutside_readU64 (off := LegOff.rawBasis) (by decide) hMem (fun x hx hr =>
            hDisj x (hLpV.inSpan_sub (by decide) hx) hr),
          hLpV.memEqOutside_readU64 (off := LegOff.entryK) (by decide) hMem (fun x hx hr =>
            hDisj x (hLpV.inSpan_sub (by decide) hx) hr)⟩

private theorem memEqOutside_totalCap_eq {fX : UInt64} {s1 s2 : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fX) (hMem : memEqOutside s2.mem s1.mem (MemStackOr R))
    (hDisjC : ∀ x, inSpan (fX + PflOff.capital) 8 x → ¬ R x)
    (hDisjL : ∀ x, inSpan (fX + PflOff.totalLockedMm) 8 x → ¬ R x) :
    svmPflTotalCap fX s2 = svmPflTotalCap fX s1 := by
  unfold svmPflTotalCap
  rw [hf.memEqOutside_readU64 (off := PflOff.capital) (by decide) hMem hDisjC,
      hf.memEqOutside_readU64 (off := PflOff.totalLockedMm) (by decide) hMem hDisjL]

private theorem memEqOutside_acc_readU64_eq {b len o : UInt64} {s1 s2 : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat) (hAcc : AccMemUnchanged s1 s2) :
    s2.readU64 (b + o) = s1.readU64 (b + o) :=
  hv.memEqOutside_readU64 (R := fun _ => False) hfit (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h)

private theorem memEqOutside_acc_readU8_eq {b len o : UInt64} {s1 s2 : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 1 ≤ len.toNat) (hAcc : AccMemUnchanged s1 s2) :
    s2.readU8 (b + o) = s1.readU8 (b + o) :=
  hv.memEqOutside_readU8 (R := fun _ => False) hfit (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun h => h)

private theorem accMem_preserves_leg_fields {fX j : UInt64} {s1 s2 : SvmState}
    (hf : PflPtrValid fX) (hj : j.toNat < 8) (hAcc : AccMemUnchanged s1 s2) :
    let lp := Program.legPtrAt fX j
    s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
    s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
    s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
    s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
    s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) :=
  memEqOutside_leg_fields_eq hf hj (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h)

private theorem accMem_preserves_totalCap {fX : UInt64} {s1 s2 : SvmState}
    (hf : PflPtrValid fX) (hAcc : AccMemUnchanged s1 s2) :
    svmPflTotalCap fX s2 = svmPflTotalCap fX s1 :=
  memEqOutside_totalCap_eq hf (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) (fun _ _ h => h) (fun _ _ h => h)

private theorem accMem_preserves_clean {fX : UInt64} {s1 s2 : SvmState}
    (hf : PflPtrValid fX) (hAcc : AccMemUnchanged s1 s2) (h : SvmPflLegsClean fX s1) :
    SvmPflLegsClean fX s2 := fun i hi hAct hRaw => by
  have ⟨hA, hS, _, hR, _⟩ := accMem_preserves_leg_fields hf hi hAcc
  rw [hS]; exact h i hi (by rw [← hA]; exact hAct) (by rw [← hR]; exact hRaw)

private theorem accMem_preserves_lossSum {mData fX : UInt64} {s1 s2 : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hAcc : AccMemUnchanged s1 s2) :
    svmPflMktLossSum mData fX s2 = svmPflMktLossSum mData fX s1 :=
  svmPflMktLossSum_eq_of_slots fun j hj => by
    have ⟨hA, hS, hM, hR, hE⟩ := accMem_preserves_leg_fields hf hj hAcc
    exact svmLegLossAt_eq_of_fields
      (memEqOutside_acc_readU64_eq hm (by decide) hAcc)
      (memEqOutside_acc_readU64_eq hm (by decide) hAcc)
      (memEqOutside_acc_readU64_eq hm (by decide) hAcc)
      hA hS hM hR hE

/-- Helper: if `memEqOutside s2.mem s1.mem (MemStackOr R)` where `R` is disjoint from `fX`'s
    entire `PflOff.size` span AND from `mData.{marketId, kLong, kShort}`, then `fX`'s
    `totalCap`, `SvmPflLegsClean`, and `svmPflMktLossSum` are all preserved. -/
private theorem spansDisj_contra {b1 l1 b2 l2 x : UInt64}
    (hd : spansDisjoint b1 l1 b2 l2) (h1 : inSpan b1 l1 x) (h2 : inSpan b2 l2 x) : False :=
  not_inSpan_of_spansDisjoint hd h2 h1

private theorem disj_pfl_preserves_all {mData fX : UInt64} {s1 s2 : SvmState} {R : UInt64 → Prop}
    (hf : PflPtrValid fX)
    (hMem : memEqOutside s2.mem s1.mem (MemStackOr R))
    (hDisjF : ∀ x, inSpan fX PflOff.size x → ¬ R x)
    (hMidM : s2.readU64 (mData + MktOff.marketId) = s1.readU64 (mData + MktOff.marketId))
    (hKL : s2.readU64 (mData + MktOff.kLong) = s1.readU64 (mData + MktOff.kLong))
    (hKS : s2.readU64 (mData + MktOff.kShort) = s1.readU64 (mData + MktOff.kShort)) :
    svmPflTotalCap fX s2 = svmPflTotalCap fX s1 ∧
    (SvmPflLegsClean fX s1 → SvmPflLegsClean fX s2) ∧
    svmPflMktLossSum mData fX s2 = svmPflMktLossSum mData fX s1 ∧
    (∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fX j
      s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK)) := by
  have hLeg : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fX j
      s2.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s2.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s2.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s2.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s2.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hf hj hMem (fun x hx =>
      hDisjF x (hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hj hx)))
  refine ⟨memEqOutside_totalCap_eq hf hMem
            (fun x hx => hDisjF x (hf.inSpan_sub (by decide) hx))
            (fun x hx => hDisjF x (hf.inSpan_sub (by decide) hx)),
          fun hCl j hj hA hR => by
            have ⟨ha, hs, _, hr, _⟩ := hLeg j hj
            rw [hs]; exact hCl j hj (by rw [← ha]; exact hA) (by rw [← hr]; exact hR),
          svmPflMktLossSum_eq_of_slots fun j hj => by
            have ⟨ha, hs, hm', hr, he⟩ := hLeg j hj
            exact svmLegLossAt_eq_of_fields hMidM hKL hKS ha hs hm' hr he,
          hLeg⟩

/-- Helper for `findOrAllocLegSlot`: preserves `totalCap`, `SvmPflLegsClean`, `svmPflMktLossSum`,
    all other slots `j ≠ slot`, and guarantees `active' ≠ 0 ∧ marketId' = mid`. -/
private theorem findOrAllocLegSlot_cap_pres {mData fX mktKey mid slot : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hok : Program.findOrAllocLegSlot fX mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧
    s'.readU8 (Program.legPtrAt fX slot + LegOff.active) ≠ 0 ∧
    s'.readU64 (Program.legPtrAt fX slot + LegOff.marketId) = mid ∧
    svmPflTotalCap fX s' = svmPflTotalCap fX s ∧
    (SvmPflLegsClean fX s → SvmPflLegsClean fX s') ∧
    svmPflMktLossSum mData fX s' = svmPflMktLossSum mData fX s ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slot →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) := by
  have ⟨hIdx, _, hMem⟩ := findOrAllocLegSlot_spec fX mktKey mid slot s s' hf hok
  have ⟨_, hAct, hMid, hCase⟩ := findOrAllocLegSlot_leg_props fX mktKey mid slot s s' hf hok
  have hMemW : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan (fX + PflOff.legCount) 1 x ∨ inSpan (Program.legPtrAt fX slot) PflOff.legStride x)) :=
    memEqOutside_weaken hMem (fun _ h => Or.inr h)
  have hMemF : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) :=
    memEqOutside_weaken hMem (fun _ h => Or.inr (h.elim (fun h1 => hf.inSpan_sub (by decide) h1)
      (fun h2 => hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hIdx h2))))
  have hMkt : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMemF fun x hx hr => not_inSpan_of_spansDisjoint hMF hr (hm.inSpan_sub hf' hx)
  have hHdrV : SpanValid fX PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hDisjHdr := legPtrAt_disj_hdr hf hIdx
  have hCap : svmPflTotalCap fX s' = svmPflTotalCap fX s :=
    memEqOutside_totalCap_eq hf hMemW
      (fun x hx hr => hr.elim (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)
        (fun h => not_inSpan_of_spansDisjoint hDisjHdr h (hHdrV.inSpan_sub (by decide) hx)))
      (fun x hx hr => hr.elim (spanValid_field_disj hf (by decide) (by decide) (by decide) hx)
        (fun h => not_inSpan_of_spansDisjoint hDisjHdr h (hHdrV.inSpan_sub (by decide) hx)))
  have hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slot →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hf hj hMemW fun x hx hr =>
      hr.elim (fun hc => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) hc))
        (fun hs => not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) hs hx)
  refine ⟨hIdx, hAct, hMid, hCap, fun hCl => ?_, ?_, hOther, hMkt, hMemF⟩
  · rcases hCase with rfl | ⟨_, hSFl, _⟩
    · exact hCl
    · exact svmPflLegsClean_of_single_slot hCl
        (fun j hj hne => by have ⟨ha, hs, _, hr, _⟩ := hOther j hj hne; exact ⟨ha, hs, hr⟩)
        (fun _ _ => hSFl)
  · rcases hCase with rfl | ⟨hA0, hSFl, _⟩
    · rfl
    · refine svmPflMktLossSum_eq_of_slots fun j hj => ?_
      by_cases hEq : j = slot
      · subst hEq
        rw [svmLegLossAt_zero_of_side_flat hSFl, svmLegLossAt_zero_of_inactive hA0]
      · have ⟨ha, hs, hm', hr, he⟩ := hOther j hj hEq
        exact svmLegLossAt_eq_of_fields (hMkt MktOff.marketId (by decide))
          (hMkt MktOff.kLong (by decide)) (hMkt MktOff.kShort (by decide)) ha hs hm' hr he

/-- Helper for `settleAndRefreshLeg` on `fX` slot `slotX`: packages the exact `totalCap` bound,
    `entryK = kSide`, preservation of `other slots`, preservation of `mData.{marketId, kLong, kShort,
    markPrice, tradeFeeBps, maxMoveBps, rewardAccrued}`, and `MemStackOr` containment. -/
private theorem settleAndRefreshLeg_cap_helper {dData mData fX slotX curSlot sf : UInt64} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fX PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hSp : StackRoom s 56)
    (hAct : s.readU8 (Program.legPtrAt fX slotX + LegOff.active) ≠ 0)
    (hMid : s.readU64 (Program.legPtrAt fX slotX + LegOff.marketId) = s.readU64 (mData + MktOff.marketId))
    (hok : Program.settleAndRefreshLeg dData mData fX slotX curSlot false false s = .ok sf s') :
    let lp := Program.legPtrAt fX slotX
    svmPflTotalCap fX s ≤ svmPflTotalCap fX s' + svmLegLossAt mData fX slotX s ∧
    (s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT → 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat →
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (mData + if s.readU8 (lp + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)) ∧
    s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
    s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
    s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
    s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lpj := Program.legPtrAt fX j
      s'.readU8 (lpj + LegOff.active) = s.readU8 (lpj + LegOff.active) ∧
      s'.readU8 (lpj + LegOff.side) = s.readU8 (lpj + LegOff.side) ∧
      s'.readU64 (lpj + LegOff.marketId) = s.readU64 (lpj + LegOff.marketId) ∧
      s'.readU64 (lpj + LegOff.rawBasis) = s.readU64 (lpj + LegOff.rawBasis) ∧
      s'.readU64 (lpj + LegOff.entryK) = s.readU64 (lpj + LegOff.entryK)) ∧
    (s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
     s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧
     s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧
     s'.readU64 (mData + MktOff.markPrice) = s.readU64 (mData + MktOff.markPrice) ∧
     s'.readU64 (mData + MktOff.tradeFeeBps) = s.readU64 (mData + MktOff.tradeFeeBps) ∧
     s'.readU64 (mData + MktOff.maxMoveBps) = s.readU64 (mData + MktOff.maxMoveBps) ∧
     s'.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fX PflOff.size x)) ∧
    StackStep s s' 56 := by
  have ⟨hCap, hEK, hA, hS, hM, hR⟩ :=
    kernel_settleAndRefreshLeg_cap_and_entryK dData mData fX slotX curSlot sf false false s s'
      hd hm hf hIdx hDM hDF hMF hSp hok
  have ⟨hMem, hSt, _⟩ :=
    kernel_settleAndRefreshLeg_spec dData mData fX slotX curSlot sf false false s s'
      hd hm hf hIdx hDM hDF hMF hSp hok
  have hLossEq :
      (if s.readU8 (Program.legPtrAt fX slotX + LegOff.side) ≠ SIDE_FLAT ∧
          0 < (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis)).toNat ∧
          (s.readU64 (mData + if s.readU8 (Program.legPtrAt fX slotX + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat <
            (s.readU64 (Program.legPtrAt fX slotX + LegOff.entryK)).toNat
       then mulDivCeilSatNat (s.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis)).toNat
         ((s.readU64 (Program.legPtrAt fX slotX + LegOff.entryK)).toNat -
          (s.readU64 (mData + if s.readU8 (Program.legPtrAt fX slotX + LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)).toNat)
         POS_SCALE.toNat else 0) = svmLegLossAt mData fX slotX s := by
    unfold svmLegLossAt; dsimp only; simp [hAct, hMid]
  rw [hLossEq] at hCap
  have hMktField : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insFronted, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.deficitMode, size := 1 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.lastRampSlot, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 =>
    hm.memEqOutside_readU64 hf' hMem fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact spanValid_field_disj hm hf' (by decide) d5 hx h
      · exact spanValid_field_disj hm hf' (by decide) d6 hx h
      · exact not_inSpan_of_spansDisjoint hMF ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf) (hm.inSpan_sub hf' hx)
  have hHdrV : SpanValid fX PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lpj := Program.legPtrAt fX j
      s'.readU8 (lpj + LegOff.active) = s.readU8 (lpj + LegOff.active) ∧
      s'.readU8 (lpj + LegOff.side) = s.readU8 (lpj + LegOff.side) ∧
      s'.readU64 (lpj + LegOff.marketId) = s.readU64 (lpj + LegOff.marketId) ∧
      s'.readU64 (lpj + LegOff.rawBasis) = s.readU64 (lpj + LegOff.rawBasis) ∧
      s'.readU64 (lpj + LegOff.entryK) = s.readU64 (lpj + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hf hj hMem fun x hx hr => by
      have hxF : inSpan fX PflOff.size x := hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hj hx)
      rcases hr with h | h | h | h | h | h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hDF hxF (hd.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint hMF hxF (hm.inSpan_sub (by decide) h)
      · rcases h with h | h | h | h | h
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) h hx
  have hMemW : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan dData DexOff.size x ∨ inSpan mData MktOff.size x ∨ inSpan fX PflOff.size x)) :=
    memEqOutside_weaken hMem fun _ hx => hx.elim Or.inl fun hr => Or.inr (by
      rcases hr with h | h | h | h | h | h | h | h | h | h
      · exact Or.inl (hd.inSpan_sub (by decide) h)
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inl (hd.inSpan_sub (by decide) h)
      · exact Or.inl (hd.inSpan_sub (by decide) h)
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inl (hm.inSpan_sub (by decide) h))
      · exact Or.inr (Or.inr ((syncLegFootprint_sub_pflMut hf hIdx h).subset_pfl hf)))
  exact ⟨hCap, hEK, hA, hS, hM, hR, hOther,
    ⟨hMktField MktOff.marketId (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.kLong (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.kShort (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.markPrice (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.tradeFeeBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.maxMoveBps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     hMktField MktOff.rewardAccrued (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    hMemW, hSt⟩

/-- Helper for `syncLegMargins`: preserves `totalCap`, `SvmPflLegsClean`, `svmPflMktLossSum`,
    all leg identity fields of ALL slots (including `slotX`), and all `mData` fields. -/
private theorem syncLegMargins_cap_helper {mData fX slotX curSlot : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hSp : StackRoom s 40)
    (hok : Program.syncLegMargins mData fX slotX curSlot s = .ok () s') :
    svmPflTotalCap fX s' = svmPflTotalCap fX s ∧
    (∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) ∧
    StackStep s s' 40 := by
  have ⟨hMem, hSt, hCap⟩ := kernel_syncLegMargins_spec mData fX slotX curSlot s s' hf hIdx hSp hok
  have hId := kernel_syncLegMargins_preserves_leg_id mData fX slotX curSlot s s' hf hIdx hSp hok
  have hMemF : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) :=
    memEqOutside_weaken hMem fun _ hx => hx.elim Or.inl fun hr => Or.inr ((syncLegFootprint_sub_pflMut hf hIdx hr).subset_pfl hf)
  have hMkt : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMemF fun x hx hr => not_inSpan_of_spansDisjoint hMF hr (hm.inSpan_sub hf' hx)
  have hHdrV : SpanValid fX PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  refine ⟨hCap, fun j hj => ?_, hMkt, hMemF, hSt⟩
  by_cases hEq : j = slotX
  · subst hEq; exact hId
  · exact memEqOutside_leg_fields_eq hf hj hMem fun x hx hr => by
      rcases hr with h | h | h | h | h
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) h)
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hEq) h hx

/-- Helper for `freeLegIfEmpty`: preserves `totalCap`, preserves `SvmPflLegsClean` and
    `svmLegLossAt slotX = 0`, preserves all other slots `j ≠ slotX` and all `mData` fields. -/
private theorem freeLegIfEmpty_cap_helper {mData fX slotX : UInt64} {s s' : SvmState}
    (hm : MktPtrValid mData) (hf : PflPtrValid fX) (hIdx : slotX.toNat < 8)
    (hMF : spansDisjoint mData MktOff.size fX PflOff.size)
    (hok : Program.freeLegIfEmpty fX slotX s = .ok () s') :
    svmPflTotalCap fX s' = svmPflTotalCap fX s ∧
    (SvmPflLegsClean fX s → SvmPflLegsClean fX s') ∧
    (svmLegLossAt mData fX slotX s = 0 → svmLegLossAt mData fX slotX s' = 0) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK)) ∧
    (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o)) ∧
    memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) := by
  have ⟨hMem, _, hC, hL⟩ := kernel_freeLegIfEmpty_spec fX slotX s s' hf hIdx hok
  have hSt := kernel_freeLegIfEmpty_state fX slotX s s' hf hIdx hok
  have hMemW : memEqOutside s'.mem s.mem (MemStackOr (FreeLegFootprint fX slotX)) :=
    memEqOutside_weaken hMem (fun _ h => Or.inr h)
  have hMemF : memEqOutside s'.mem s.mem (MemStackOr (fun x => inSpan fX PflOff.size x)) :=
    memEqOutside_weaken hMem fun _ h => Or.inr (h.elim (fun h1 => hf.inSpan_sub (by decide) h1)
      (fun h2 => hf.inSpan_sub (by decide) (legPtrAt_inSpan_legs hf hIdx h2)))
  have hMkt : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMemF fun x hx hr => not_inSpan_of_spansDisjoint hMF hr (hm.inSpan_sub hf' hx)
  have hHdrV : SpanValid fX PflOff.headerSize :=
    ⟨hf.1, by have := hf.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ slotX →
      let lp := Program.legPtrAt fX j
      s'.readU8 (lp + LegOff.active) = s.readU8 (lp + LegOff.active) ∧
      s'.readU8 (lp + LegOff.side) = s.readU8 (lp + LegOff.side) ∧
      s'.readU64 (lp + LegOff.marketId) = s.readU64 (lp + LegOff.marketId) ∧
      s'.readU64 (lp + LegOff.rawBasis) = s.readU64 (lp + LegOff.rawBasis) ∧
      s'.readU64 (lp + LegOff.entryK) = s.readU64 (lp + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hf hj hMemW fun x hx hr =>
      hr.elim (fun hc => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hf hj) hx (hHdrV.inSpan_sub (by decide) hc))
        (fun hs => not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hf hj hIdx hne) hs hx)
  refine ⟨by unfold svmPflTotalCap; rw [hC, hL], fun hCl => ?_, fun hZ => ?_, hOther, hMkt, hMemF⟩
  · rcases hSt with rfl | ⟨_, _, hA0⟩
    · exact hCl
    · exact svmPflLegsClean_of_single_slot hCl
        (fun j hj hne => by have ⟨ha, hs, _, hr, _⟩ := hOther j hj hne; exact ⟨ha, hs, hr⟩)
        (fun hAct _ => absurd hA0 hAct)
  · rcases hSt with rfl | ⟨_, _, hA0⟩
    · exact hZ
    · exact svmLegLossAt_zero_of_inactive hA0

/-- Helper: Mode 0 optional fee deduction + `creditTradeFee` + `updatePremiumEwma` block. -/
private theorem tradeCore_mode0_fee_helper
    {dData mData fLData fSData qty execPrice markP maxOi' fee : UInt64} {s9 sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp9r : StackRoom s9 512)
    (hStep : (if fee > 0 then do
        let cL ← loadU64 fLData PflOff.capital
        let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee)
        storeU64 fSData PflOff.capital (cS - fee)
        let __do_lift ← checkedAdd64 fee fee
        Program.creditTradeFee dData mData __do_lift
        let __r ← Program.updatePremiumEwma mData qty execPrice markP maxOi' fee
        jp __r
      else jp ()) s9 = .ok () sOut) :
    ∃ s10, StackRoom s10 480 ∧
      svmPflTotalCap fLData s10 + fee.toNat = svmPflTotalCap fLData s9 ∧
      svmPflTotalCap fSData s10 + fee.toNat = svmPflTotalCap fSData s9 ∧
      (s10.readU64 (mData + MktOff.rewardAccrued)).toNat = (s9.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat + fee.toNat ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.premiumEwma, size := 8 } = true →
        s10.readU64 (mData + o) = s9.readU64 (mData + o)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fLData j
        s10.readU8 (lp + LegOff.active) = s9.readU8 (lp + LegOff.active) ∧
        s10.readU8 (lp + LegOff.side) = s9.readU8 (lp + LegOff.side) ∧
        s10.readU64 (lp + LegOff.marketId) = s9.readU64 (lp + LegOff.marketId) ∧
        s10.readU64 (lp + LegOff.rawBasis) = s9.readU64 (lp + LegOff.rawBasis) ∧
        s10.readU64 (lp + LegOff.entryK) = s9.readU64 (lp + LegOff.entryK)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fSData j
        s10.readU8 (lp + LegOff.active) = s9.readU8 (lp + LegOff.active) ∧
        s10.readU8 (lp + LegOff.side) = s9.readU8 (lp + LegOff.side) ∧
        s10.readU64 (lp + LegOff.marketId) = s9.readU64 (lp + LegOff.marketId) ∧
        s10.readU64 (lp + LegOff.rawBasis) = s9.readU64 (lp + LegOff.rawBasis) ∧
        s10.readU64 (lp + LegOff.entryK) = s9.readU64 (lp + LegOff.entryK)) ∧
      jp () s10 = .ok () sOut := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_L := fun o hf' => (hfL.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_S := fun o hf' => (hfS.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hHdrL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  by_cases hFPos : fee > 0
  · simp only [hFPos, ↓reduceIte] at hStep
    have hStep := bind_loadU64_ok hStep; have hStep := bind_loadU64_ok hStep
    have ⟨hReqF, hStep⟩ := bind_require_ok hStep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hReqF
    have hCLGe : fee.toNat ≤ (s9.readU64 (fLData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp hReqF.1
    have hCSGe : fee.toNat ≤ (s9.readU64 (fSData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp hReqF.2
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sa, hStL, hStep⟩; rw [storeU64_ok_iff] at hStL
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sb, hStS, hStep⟩; rw [storeU64_ok_iff] at hStS
    rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hStep with ⟨totF, hAddF, hStep⟩
    rw [checkedAdd64_ok_iff] at hAddF
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sc, hCred, hStep⟩
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, s10, hEwma, hTail⟩
    have ⟨hMCr, hSpCr, _, _, _, _, hRewCr, _⟩ := kernel_creditTradeFee_spec dData mData totF sb sc hd hm hDM hCred
    have hSpC : StackRoom sc 512 := by unfold StackRoom at hSp9r ⊢; rw [hSpCr, hStS, hStL]; exact hSp9r
    have ⟨hMEw, hStEw⟩ := kernel_updatePremiumEwma_spec mData qty execPrice markP maxOi' fee sc s10 hm (hSpC.mono (by omega)) hEwma
    have hM9_10 : memEqOutside s10.mem s9.mem (MemStackOr (fun x =>
        inSpan (fLData + PflOff.capital) 8 x ∨ inSpan (fSData + PflOff.capital) 8 x ∨
        CreditTradeFeeFootprint dData mData x ∨ inSpan (mData + MktOff.premiumEwma) 8 x)) := fun x hx => by
      rw [hMEw x (fun h => hx (h.elim Or.inl (fun h2 => Or.inr (Or.inr (Or.inr (Or.inr h2)))))),
          hMCr x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
          hStS, mem_writeU64_outside_span sa _ x _ (hNW_S PflOff.capital (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          hStL, mem_writeU64_outside_span s9 _ x _ (hNW_L PflOff.capital (by decide)) (fun h => hx (Or.inr (Or.inl h)))]
    have hCapEqCrEw : ∀ (fX : Ptr) (hfX : PflPtrValid fX) (hDFX : spansDisjoint dData DexOff.size fX PflOff.size)
        (hMFX : spansDisjoint mData MktOff.size fX PflOff.size) (o : UInt64) (hf' : o.toNat + 8 ≤ PflOff.size.toNat),
        s10.readU64 (fX + o) = sb.readU64 (fX + o) := fun fX hfX hDFX hMFX o hf' => by
      rw [hfX.memEqOutside_readU64 hf' hMEw (fun x hx hr => not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub hf' hx) (hm.inSpan_sub (by decide) hr)),
          DoStep.readU64_eq_of_mem_eq_outside (hfX.off_noWrap (w := 8) hf' (by decide)).2.1 hMCr (fun x hx hr => by
            rcases hr with h | h | h
            · exact spansDisj_contra hDFX (hd.inSpan_sub (by decide) h) (hfX.inSpan_sub hf' hx)
            · exact spansDisj_contra hDFX (hd.inSpan_sub (by decide) h) (hfX.inSpan_sub hf' hx)
            · exact spansDisj_contra hMFX (hm.inSpan_sub (by decide) h) (hfX.inSpan_sub hf' hx))]
    have hCL10 : s10.readU64 (fLData + PflOff.capital) = s9.readU64 (fLData + PflOff.capital) - fee := by
      have h1 : sb.readU64 (fLData + PflOff.capital) = sa.readU64 (fLData + PflOff.capital) := by
        rw [hStS]
        exact readU64_eq_of_memEqRange (hNW_L PflOff.capital (by decide)) fun x hx =>
          mem_writeU64_outside_span sa _ x _ (hNW_S PflOff.capital (by decide))
            (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) h))
      rw [hCapEqCrEw fLData hfL hDFL hMFL PflOff.capital (by decide), h1, hStL, SvmState.readU64_writeU64_same]
    have hCS10 : s10.readU64 (fSData + PflOff.capital) = s9.readU64 (fSData + PflOff.capital) - fee := by
      rw [hCapEqCrEw fSData hfS hDFS hMFS PflOff.capital (by decide), hStS, SvmState.readU64_writeU64_same]
    have hLL10 : s10.readU64 (fLData + PflOff.totalLockedMm) = s9.readU64 (fLData + PflOff.totalLockedMm) :=
      hfL.memEqOutside_readU64 (by decide) hM9_10 fun x hx hr => by
        rcases hr with h | h | (h | h | h) | h
        · exact spanValid_field_disj hfL (by decide) (by decide) (by decide) hx h
        · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) h)
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx)
    have hLS10 : s10.readU64 (fSData + PflOff.totalLockedMm) = s9.readU64 (fSData + PflOff.totalLockedMm) :=
      hfS.memEqOutside_readU64 (by decide) hM9_10 fun x hx hr => by
        rcases hr with h | h | (h | h | h) | h
        · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spanValid_field_disj hfS (by decide) (by decide) (by decide) hx h
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
    have hRew10 : (s10.readU64 (mData + MktOff.rewardAccrued)).toNat = (s9.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat + fee.toNat := by
      have hEqEw : s10.readU64 (mData + MktOff.rewardAccrued) = sc.readU64 (mData + MktOff.rewardAccrued) :=
        hm.memEqOutside_readU64 (by decide) hMEw (fun x hx hr => spanValid_field_disj hm (by decide) (by decide) (by decide) hx hr)
      have hEqSb : sb.readU64 (mData + MktOff.rewardAccrued) = s9.readU64 (mData + MktOff.rewardAccrued) := by
        have h1 : sb.readU64 (mData + MktOff.rewardAccrued) = sa.readU64 (mData + MktOff.rewardAccrued) := by
          rw [hStS]
          exact readU64_eq_of_memEqRange (hNW_M MktOff.rewardAccrued (by decide)) fun x hx =>
            mem_writeU64_outside_span sa _ x _ (hNW_S PflOff.capital (by decide))
              (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub (by decide) hx))
        have h2 : sa.readU64 (mData + MktOff.rewardAccrued) = s9.readU64 (mData + MktOff.rewardAccrued) := by
          rw [hStL]
          exact readU64_eq_of_memEqRange (hNW_M MktOff.rewardAccrued (by decide)) fun x hx =>
            mem_writeU64_outside_span s9 _ x _ (hNW_L PflOff.capital (by decide))
              (fun h => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) h) (hm.inSpan_sub (by decide) hx))
        exact h1.trans h2
      rw [hEqEw, hRewCr, hEqSb, hAddF.2.2.1]; omega
    refine ⟨s10, hStEw.room_after (need := 480) (hSpC.mono (by omega)),
      by unfold svmPflTotalCap; rw [hCL10, hLL10, u64_sub_toNat_noWrap hCLGe]; omega,
      by unfold svmPflTotalCap; rw [hCS10, hLS10, u64_sub_toNat_noWrap hCSGe]; omega,
      hRew10,
      fun o hf' d1 d2 => hm.memEqOutside_readU64 hf' hM9_10 fun x hx hr => by
        rcases hr with h | h | (h | h | h) | h
        · exact not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx)
        · exact not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx)
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm hf' (by decide) d1 hx h
        · exact spanValid_field_disj hm hf' (by decide) d2 hx h,
      fun j hj => memEqOutside_leg_fields_eq hfL hj hM9_10 fun x hx hr => by
        have hxF := hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)
        rcases hr with h | h | (h | h | h) | h
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h)
        · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) h)
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF,
      fun j hj => memEqOutside_leg_fields_eq hfS hj hM9_10 fun x hx hr => by
        have hxF := hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)
        rcases hr with h | h | (h | h | h) | h
        · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) hxF
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h)
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF,
      hTail⟩
  · simp only [hFPos, ↓reduceIte] at hStep
    have hF0 : fee.toNat = 0 := by
      have hGe : ¬ (0 < fee.toNat) := fun h => hFPos (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    exact ⟨s9, hSp9r.mono (by omega), by omega, by omega, by omega,
      fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, hStep⟩

/-- Helper: optional flat-leg initialization (`side := sideV`, `entryK := kSide`, `activeLegs += 1`). -/
private theorem tradeCore_optInit_helper
    {mData fX slotX kOff : UInt64} {sideV : UInt8} {cond : Bool} {st sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hm : MktPtrValid mData) (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8)
    (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
    (hkFit : kOff.toNat + 8 ≤ MktOff.size.toNat)
    (hStep : (if cond = true then do
        storeU8 (Program.legPtrAt fX slotX) LegOff.side sideV
        let __do_lift ← loadU64 mData kOff
        storeU64 (Program.legPtrAt fX slotX) LegOff.entryK __do_lift
        let __r ← Program.addU64At mData MktOff.activeLegs 1
        jp __r
      else jp ()) st = .ok () sOut) :
    ∃ st1, memEqOutside st1.mem st.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (Program.legPtrAt fX slotX) PflOff.legStride x) ∧
      st1.stackSp = st.stackSp ∧
      (cond = true → st1.readU8 (Program.legPtrAt fX slotX + LegOff.side) = sideV ∧
        st1.readU64 (Program.legPtrAt fX slotX + LegOff.entryK) = st.readU64 (mData + kOff)) ∧
      (cond ≠ true → st1 = st) ∧
      st1.readU8 (Program.legPtrAt fX slotX + LegOff.active) = st.readU8 (Program.legPtrAt fX slotX + LegOff.active) ∧
      st1.readU64 (Program.legPtrAt fX slotX + LegOff.marketId) = st.readU64 (Program.legPtrAt fX slotX + LegOff.marketId) ∧
      st1.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) = st.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) ∧
      jp () st1 = .ok () sOut := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  by_cases hC : cond = true
  · simp only [hC, ↓reduceIte] at hStep
    have hLpX := legPtrAt_spanValid hfX hIdxX
    have hNWX := fun o hf' => (hLpX.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sa, w1, hStep⟩; rw [storeU8_ok_iff] at w1
    have hStep := bind_loadU64_ok hStep
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sb, w2, hStep⟩; rw [storeU64_ok_iff] at w2
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, sc, hAddA, hRest⟩
    have ⟨hMA, hSpA, _⟩ := addU64At_step hm (by decide) hAddA
    have hDisjMLp : ∀ x, inSpan (Program.legPtrAt fX slotX) PflOff.legStride x → ¬ inSpan (mData + MktOff.activeLegs) 8 x := fun x hx hA =>
      not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfX hIdxX hx)) (hm.inSpan_sub (by decide) hA)
    have hKRead : sa.readU64 (mData + kOff) = st.readU64 (mData + kOff) := by
      rw [w1]
      exact readU64_eq_of_memEqRange (hNW_M kOff hkFit) fun x hx =>
        mem_writeU8_outside st _ x _ fun h1 =>
          not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfX hIdxX (hLpX.inSpan_sub (by decide) h1))) (hm.inSpan_sub hkFit hx)
    have hIn1 : ∀ o : UInt64, inSpan (Program.legPtrAt fX slotX + o) 1 (Program.legPtrAt fX slotX + o) := fun o =>
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    refine ⟨sc, fun x hx => ?_, by rw [hSpA, w2, w1]; rfl, fun _ => ⟨?_, ?_⟩, fun h => absurd hC h, ?_, ?_, ?_, hRest⟩
    · rw [hMA x (fun h => hx (Or.inl h)),
          w2, mem_writeU64_outside_span sa _ x _ (hNWX LegOff.entryK (by decide)) (fun h => hx (Or.inr (hLpX.inSpan_sub (by decide) h))),
          w1, mem_writeU8_outside st _ x _ (fun h => hx (Or.inr (hLpX.inSpan_sub (by decide) h)))]
    · rw [DoStep.readU8_eq_of_mem_eq_outside hMA (hDisjMLp _ (hLpX.inSpan_sub (by decide) (hIn1 LegOff.side))), w2,
          DoStep.readU8_eq_of_mem_eq_outside (fun x hx => mem_writeU64_outside_span sa _ x _ (hNWX LegOff.entryK (by decide)) hx)
            (spanValid_field_disj hLpX (by decide) (by decide) (by decide) (hIn1 LegOff.side)), w1]
      exact mem_writeU8_same st _ _
    · rw [DoStep.readU64_eq_of_mem_eq_outside (hNWX LegOff.entryK (by decide)) hMA
            (fun x hx => hDisjMLp x (hLpX.inSpan_sub (by decide) hx)), w2,
          SvmState.readU64_writeU64_same, hKRead]
    · rw [DoStep.readU8_eq_of_mem_eq_outside hMA (hDisjMLp _ (hLpX.inSpan_sub (by decide) (hIn1 LegOff.active))), w2,
          DoStep.readU8_eq_of_mem_eq_outside (fun x hx => mem_writeU64_outside_span sa _ x _ (hNWX LegOff.entryK (by decide)) hx)
            (spanValid_field_disj hLpX (by decide) (by decide) (by decide) (hIn1 LegOff.active)), w1]
      exact mem_writeU8_outside st _ _ _ (spanValid_field_disj hLpX (by decide) (by decide) (by decide) (hIn1 LegOff.active))
    · have h1 : sb.readU64 (Program.legPtrAt fX slotX + LegOff.marketId) = sa.readU64 (Program.legPtrAt fX slotX + LegOff.marketId) := by
        rw [w2]
        exact readU64_eq_of_memEqRange (hNWX LegOff.marketId (by decide)) fun x hx =>
          mem_writeU64_outside_span sa _ x _ (hNWX LegOff.entryK (by decide)) (spanValid_field_disj hLpX (by decide) (by decide) (by decide) hx)
      have h2 : sa.readU64 (Program.legPtrAt fX slotX + LegOff.marketId) = st.readU64 (Program.legPtrAt fX slotX + LegOff.marketId) := by
        rw [w1]
        exact readU64_eq_of_memEqRange (hNWX LegOff.marketId (by decide)) fun x hx =>
          mem_writeU8_outside st _ x _ (spanValid_field_disj hLpX (by decide) (by decide) (by decide) hx)
      rw [DoStep.readU64_eq_of_mem_eq_outside (hNWX LegOff.marketId (by decide)) hMA
            (fun x hx => hDisjMLp x (hLpX.inSpan_sub (by decide) hx)), h1, h2]
    · have h1 : sb.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) = sa.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) := by
        rw [w2]
        exact readU64_eq_of_memEqRange (hNWX LegOff.rawBasis (by decide)) fun x hx =>
          mem_writeU64_outside_span sa _ x _ (hNWX LegOff.entryK (by decide)) (spanValid_field_disj hLpX (by decide) (by decide) (by decide) hx)
      have h2 : sa.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) = st.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) := by
        rw [w1]
        exact readU64_eq_of_memEqRange (hNWX LegOff.rawBasis (by decide)) fun x hx =>
          mem_writeU8_outside st _ x _ (spanValid_field_disj hLpX (by decide) (by decide) (by decide) hx)
      rw [DoStep.readU64_eq_of_mem_eq_outside (hNWX LegOff.rawBasis (by decide)) hMA
            (fun x hx => hDisjMLp x (hLpX.inSpan_sub (by decide) hx)), h1, h2]
  · simp only [hC] at hStep
    exact ⟨st, memEqOutside_refl _ _, rfl, fun h => absurd h hC, fun _ => rfl, rfl, rfl, rfl, hStep⟩

/-- Helper: Mode 0 leg `rawBasis` adds + OI/rawBasis/ADL market stores (`s10b → s11`). -/
private theorem tradeCore_mode0_oiAdl_helper
    {mData fLData fSData slotL slotS rawAddL rawAddS oiL' oiS' rL' rS' : UInt64} {s10b sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp10b : StackRoom s10b 480)
    (hRALPos : 0 < rawAddL.toNat) (hRASPos : 0 < rawAddS.toNat)
    (hStep : (do
        Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL
        Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
        storeU64 mData MktOff.oiLong oiL'
        storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'
        storeU64 mData MktOff.rawBasisShort rS'
        let __do_lift ← Program.deriveAdlU64 oiL' rL'
        storeU64 mData MktOff.adlLong __do_lift
        let __do_lift ← Program.deriveAdlU64 oiS' rS'
        let __r ← storeU64 mData MktOff.adlShort __do_lift
        jp __r) s10b = .ok () sOut) :
    ∃ s11, StackRoom s11 464 ∧
      memEqOutside s11.mem s10b.mem (MemStackOr (fun x =>
        inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
        inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
        inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
        inSpan (Program.legPtrAt fLData slotL) PflOff.legStride x ∨
        inSpan (Program.legPtrAt fSData slotS) PflOff.legStride x)) ∧
      0 < (s11.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat ∧
      0 < (s11.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat ∧
      s11.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = s10b.readU8 (Program.legPtrAt fLData slotL + LegOff.side) ∧
      s11.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = s10b.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) ∧
      s11.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = s10b.readU8 (Program.legPtrAt fSData slotS + LegOff.side) ∧
      s11.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) = s10b.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) ∧
      jp () s11 = .ok () sOut := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hLpL := legPtrAt_spanValid hfL hIdxL; have hLpS := legPtrAt_spanValid hfS hIdxS
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s10c, hAddRL, hStep⟩
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s10d, hAddRS, hStep⟩
  have ⟨hMRL, hSpRL, hRRL⟩ := addU64At_step hLpL (by decide) hAddRL
  have ⟨hMRS, hSpRS, hRRS⟩ := addU64At_step hLpS (by decide) hAddRS
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s11a, w1, hStep⟩; rw [storeU64_ok_iff] at w1
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s11b, w2, hStep⟩; rw [storeU64_ok_iff] at w2
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s11c, w3, hStep⟩; rw [storeU64_ok_iff] at w3
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s11d, w4, hStep⟩; rw [storeU64_ok_iff] at w4
  have hSp11d : StackRoom s11d 480 := by
    unfold StackRoom at hSp10b ⊢; rw [w4, w3, w2, w1]
    change 480 ≤ s10d.stackSp.toNat ∧ s10d.stackSp.toNat ≤ STACK_MEM_HI.toNat
    rw [hSpRS, hSpRL]; exact hSp10b
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨adlL', s11e, hDL, hStep⟩
  have ⟨_, hADL, hStDL⟩ := deriveAdlU64_spec oiL' rL' adlL' s11d s11e (hSp11d.mono (by omega)) hDL
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s11f, w5, hStep⟩; rw [storeU64_ok_iff] at w5
  have hSp11f : StackRoom s11f 472 := by rw [w5]; exact hStDL.room_after (need := 472) hSp11d
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨adlS', s11g, hDS, hStep⟩
  have ⟨_, hADS, hStDS⟩ := deriveAdlU64_spec oiS' rS' adlS' s11f s11g (hSp11f.mono (by omega)) hDS
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, s11, w6, hRest⟩; rw [storeU64_ok_iff] at w6
  have hM10d_11 : memEqOutside s11.mem s10d.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) := fun x hx => by
    rw [w6, mem_writeU64_outside_span s11g _ x _ (hNW_M MktOff.adlShort (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))),
        hADS x (fun h => hx (Or.inl h)),
        w5, mem_writeU64_outside_span s11e _ x _ (hNW_M MktOff.adlLong (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))),
        hADL x (fun h => hx (Or.inl h)),
        w4, mem_writeU64_outside_span s11c _ x _ (hNW_M MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))),
        w3, mem_writeU64_outside_span s11b _ x _ (hNW_M MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))),
        w2, mem_writeU64_outside_span s11a _ x _ (hNW_M MktOff.oiShort (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))),
        w1, mem_writeU64_outside_span s10d _ x _ (hNW_M MktOff.oiLong (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h)))]
  have hM10c_11 : memEqOutside s11.mem s10c.mem (MemStackOr (fun x =>
      inSpan mData MktOff.size x ∨ inSpan (Program.legPtrAt fSData slotS) PflOff.legStride x)) := fun x hx => by
    rw [hM10d_11 x (fun h => hx (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))),
        hMRS x (fun h => hx (Or.inr (Or.inr (hLpS.inSpan_sub (by decide) h))))]
  have hLegL10c_11 := memEqOutside_leg_fields_eq hfL hIdxL hM10c_11 fun x hx hr =>
    hr.elim (fun h => spansDisj_contra hMFL h (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL hx)))
      (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL hx))
        (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h)))
  have hLegS10d_11 := memEqOutside_leg_fields_eq hfS hIdxS hM10d_11 fun x hx hr =>
    spansDisj_contra hMFS hr (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS hx))
  have hLegS10b_10c := memEqOutside_leg_fields_eq hfS hIdxS (memEqOutside_weaken hMRL (fun _ h => Or.inr h)) fun x hx hr =>
    spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL (hLpL.inSpan_sub (by decide) hr)))
      (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS hx))
  have hIn1L : inSpan (Program.legPtrAt fLData slotL + LegOff.side) 1 (Program.legPtrAt fLData slotL + LegOff.side) :=
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  have hIn1S : inSpan (Program.legPtrAt fSData slotS + LegOff.side) 1 (Program.legPtrAt fSData slotS + LegOff.side) :=
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  refine ⟨s11, by rw [w6]; exact hStDS.room_after (need := 464) hSp11f, fun x hx => ?_,
    by rw [hLegL10c_11.2.2.2.1]; omega, by rw [hLegS10d_11.2.2.2.1]; omega,
    hLegL10c_11.2.1.trans (DoStep.readU8_eq_of_mem_eq_outside hMRL (spanValid_field_disj hLpL (by decide) (by decide) (by decide) hIn1L)),
    hLegL10c_11.2.2.2.2.trans (DoStep.readU64_eq_of_mem_eq_outside (hLpL.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 hMRL
      (fun x hx hr => spanValid_field_disj hLpL (by decide) (by decide) (by decide) hx hr)),
    hLegS10d_11.2.1.trans ((DoStep.readU8_eq_of_mem_eq_outside hMRS (spanValid_field_disj hLpS (by decide) (by decide) (by decide) hIn1S)).trans hLegS10b_10c.2.1),
    hLegS10d_11.2.2.2.2.trans ((DoStep.readU64_eq_of_mem_eq_outside (hLpS.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 hMRS
      (fun x hx hr => spanValid_field_disj hLpS (by decide) (by decide) (by decide) hx hr)).trans hLegS10b_10c.2.2.2.2),
    hRest⟩
  rw [w6, mem_writeU64_outside_span s11g _ x _ (hNW_M MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
      hADS x (fun h => hx (Or.inl h)),
      w5, mem_writeU64_outside_span s11e _ x _ (hNW_M MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
      hADL x (fun h => hx (Or.inl h)),
      w4, mem_writeU64_outside_span s11c _ x _ (hNW_M MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
      w3, mem_writeU64_outside_span s11b _ x _ (hNW_M MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
      w2, mem_writeU64_outside_span s11a _ x _ (hNW_M MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
      w1, mem_writeU64_outside_span s10d _ x _ (hNW_M MktOff.oiLong (by decide)) (fun h => hx (Or.inr (Or.inl h))),
      hMRS x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpS.inSpan_sub (by decide) h)))))))))),
      hMRL x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hLpL.inSpan_sub (by decide) h))))))))))]

/-- Helper: Mode 0 tail `s11 → sOut` (`syncLegMargins × 2 + requirePortfolioIm × 2 + log64`). -/
private theorem tradeCore_mode0_tail_helper
    {mData fLData fSData slotL slotS freshCtx curSlot mid0 qty execPrice : UInt64} {s11 sOut : SvmState}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp11 : StackRoom s11 464)
    (hStep : (do
        Program.syncLegMargins mData fLData slotL curSlot
        Program.syncLegMargins mData fSData slotS curSlot
        Program.requirePortfolioIm fLData freshCtx curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
        let __do_lift ← loadU64 mData MktOff.markPrice
        log64 EvtTag.trade ((mid0 <<< 8) ||| (0 : UInt8).toUInt64) qty execPrice __do_lift) s11 = .ok () sOut) :
    ∃ sBody, sOut.mem = sBody.mem ∧
      svmPflTotalCap fLData sBody = svmPflTotalCap fLData s11 ∧
      svmPflTotalCap fSData sBody = svmPflTotalCap fSData s11 ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sBody.readU64 (mData + o) = s11.readU64 (mData + o)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fLData j
        sBody.readU8 (lp + LegOff.active) = s11.readU8 (lp + LegOff.active) ∧
        sBody.readU8 (lp + LegOff.side) = s11.readU8 (lp + LegOff.side) ∧
        sBody.readU64 (lp + LegOff.marketId) = s11.readU64 (lp + LegOff.marketId) ∧
        sBody.readU64 (lp + LegOff.rawBasis) = s11.readU64 (lp + LegOff.rawBasis) ∧
        sBody.readU64 (lp + LegOff.entryK) = s11.readU64 (lp + LegOff.entryK)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fSData j
        sBody.readU8 (lp + LegOff.active) = s11.readU8 (lp + LegOff.active) ∧
        sBody.readU8 (lp + LegOff.side) = s11.readU8 (lp + LegOff.side) ∧
        sBody.readU64 (lp + LegOff.marketId) = s11.readU64 (lp + LegOff.marketId) ∧
        sBody.readU64 (lp + LegOff.rawBasis) = s11.readU64 (lp + LegOff.rawBasis) ∧
        sBody.readU64 (lp + LegOff.entryK) = s11.readU64 (lp + LegOff.entryK)) := by
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s12, hSyL, hStep⟩
  have ⟨hCapL11_12, hLegL11_12, hMkt11_12, hMemF11_12, hSt11_12⟩ :=
    syncLegMargins_cap_helper hm hfL hIdxL hMFL (hSp11.mono (by omega)) hSyL
  have ⟨hCapS11_12, _, _, hLegS11_12⟩ :=
    disj_pfl_preserves_all hfS hMemF11_12 (fun x hx hr => spansDisj_contra hLS hr hx)
      (hMkt11_12 MktOff.marketId (by decide)) (hMkt11_12 MktOff.kLong (by decide)) (hMkt11_12 MktOff.kShort (by decide))
  have hSp12 : StackRoom s12 424 := hSt11_12.room_after (need := 424) hSp11
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s13, hSyS, hStep⟩
  have ⟨hCapS12_13, hLegS12_13, hMkt12_13, hMemF12_13, hSt12_13⟩ :=
    syncLegMargins_cap_helper hm hfS hIdxS hMFS (hSp12.mono (by omega)) hSyS
  have ⟨hCapL12_13, _, _, hLegL12_13⟩ :=
    disj_pfl_preserves_all hfL hMemF12_13 (fun x hx hr => spansDisj_contra hLS hx hr)
      (hMkt12_13 MktOff.marketId (by decide)) (hMkt12_13 MktOff.kLong (by decide)) (hMkt12_13 MktOff.kShort (by decide))
  have hSp13 : StackRoom s13 384 := hSt12_13.room_after (need := 384) hSp12
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s14, hImL, hStep⟩
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sBody, hImS, hLog⟩
  have hLog := bind_loadU64_ok hLog
  have ⟨hMemLog, _⟩ := log64_spec _ _ _ _ _ sBody sOut hLog
  have ⟨hAcc13_14, hSt13_14, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s13 s14 hfL (hSp13.mono (by omega)) hImL
  have ⟨hAcc14_15, _, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s14 sBody hfS (hSt13_14.room_after (need := 192) hSp13) hImS
  have hAcc13_B : AccMemUnchanged s13 sBody := hAcc13_14.trans hAcc14_15
  refine ⟨sBody, hMemLog,
    (accMem_preserves_totalCap hfL hAcc13_B).trans (hCapL12_13.trans hCapL11_12),
    (accMem_preserves_totalCap hfS hAcc13_B).trans (hCapS12_13.trans hCapS11_12),
    fun o hf' => (memEqOutside_acc_readU64_eq hm hf' hAcc13_B).trans ((hMkt12_13 o hf').trans (hMkt11_12 o hf')),
    fun j hj => by
      have p1 := hLegL11_12 j hj; have p2 := hLegL12_13 j hj; have p3 := accMem_preserves_leg_fields hfL hj hAcc13_B
      exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
             p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1),
             p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)⟩,
    fun j hj => by
      have p1 := hLegS11_12 j hj; have p2 := hLegS12_13 j hj; have p3 := accMem_preserves_leg_fields hfS hj hAcc13_B
      exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
             p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1),
             p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)⟩⟩

/-- Helper: Mode 0 suffix `s4 → sBody` (applyExecSpread, math, fee, optInit × 2, oiAdl, sync/IM/log64). -/
private theorem tradeCore_mode0_suffix_helper
    {dData mData fLData fSData slotL slotS qty execPrice freshCtx curSlot mid0 : UInt64} {sL sS : UInt8}
    {s4 sOut : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxL : slotL.toNat < 8) (hIdxS : slotS.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp4 : StackRoom s4 568)
    (hQtyPos : 0 < qty.toNat)
    (hTail : (do
      Program.applyExecSpread mData fLData fSData qty execPrice
      let oiL ← loadU64 mData MktOff.oiLong
      let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong
      let rS ← loadU64 mData MktOff.rawBasisShort
      let maxOi ← loadU64 mData MktOff.maxOi
      let oiL' ← checkedAdd64 oiL qty
      let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (decide (oiL' ≤ maxOi) && decide (oiS' ≤ maxOi)) PErr.oiLimitExceeded
      let markP ← loadU64 mData MktOff.markPrice
      let openNot ← Math.mulDiv64Ceil (if oiL' > oiS' then oiL' else oiS') markP POS_SCALE
      SolanaM.require (decide (openNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded
      let rawAddL ← Program.postAdlRawAddU64 qty oiL rL
      let rawAddS ← Program.postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL
      let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (decide (rL' ≤ MAX_RAW) && decide (rS' ≤ MAX_RAW) && decide (oiL' ≤ rL') && decide (oiS' ≤ rS')) PErr.oiLimitExceeded
      let __do_lift ← loadU64 mData MktOff.tradeFeeBps
      let fee ← Program.computeMarginReq qty markP __do_lift
      if fee > 0 then do
        let cL ← loadU64 fLData PflOff.capital
        let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee)
        storeU64 fSData PflOff.capital (cS - fee)
        let __do_lift ← checkedAdd64 fee fee
        Program.creditTradeFee dData mData __do_lift
        Program.updatePremiumEwma mData qty execPrice markP (if oiL' > oiS' then oiL' else oiS') fee
      else pure ()
      if (sL == SIDE_FLAT) = true then do
        storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_LONG
        let __do_lift ← loadU64 mData MktOff.kLong
        storeU64 (Program.legPtrAt fLData slotL) LegOff.entryK __do_lift
        Program.addU64At mData MktOff.activeLegs 1
      else pure ()
      if (sS == SIDE_FLAT) = true then do
        storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT
        let __do_lift ← loadU64 mData MktOff.kShort
        storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK __do_lift
        Program.addU64At mData MktOff.activeLegs 1
      else pure ()
      Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL
      Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
      storeU64 mData MktOff.oiLong oiL'
      storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'
      storeU64 mData MktOff.rawBasisShort rS'
      let __do_lift ← Program.deriveAdlU64 oiL' rL'
      storeU64 mData MktOff.adlLong __do_lift
      let __do_lift ← Program.deriveAdlU64 oiS' rS'
      storeU64 mData MktOff.adlShort __do_lift
      Program.syncLegMargins mData fLData slotL curSlot
      Program.syncLegMargins mData fSData slotS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      let __do_lift ← loadU64 mData MktOff.markPrice
      log64 EvtTag.trade ((mid0 <<< 8) ||| (0 : UInt8).toUInt64) qty execPrice __do_lift) s4 = .ok () sOut) :
    ∃ sBody fee spL spS, sOut.mem = sBody.mem ∧
      (execPrice ≠ 0 → natAbsDiff execPrice.toNat (s4.readU64 (mData + MktOff.markPrice)).toNat ≤
        mulDivNat (s4.readU64 (mData + MktOff.markPrice)).toNat (s4.readU64 (mData + MktOff.maxMoveBps)).toNat BPS_DEN.toNat) ∧
      fee ≤ maxTradeFeeNat 0 qty.toNat (s4.readU64 (mData + MktOff.markPrice)).toNat (s4.readU64 (mData + MktOff.tradeFeeBps)).toNat ∧
      spL + spS ≤ maxTradeSpreadNat 0 qty.toNat execPrice.toNat (s4.readU64 (mData + MktOff.markPrice)).toNat ∧
      svmPflTotalCap fLData sBody + fee + spL = svmPflTotalCap fLData s4 + spS ∧
      svmPflTotalCap fSData sBody + fee + spS = svmPflTotalCap fSData s4 + spL ∧
      (sBody.readU64 (mData + MktOff.rewardAccrued)).toNat = (s4.readU64 (mData + MktOff.rewardAccrued)).toNat + fee + fee ∧
      (∀ o : UInt64, o = MktOff.marketId ∨ o = MktOff.kLong ∨ o = MktOff.kShort →
        sBody.readU64 (mData + o) = s4.readU64 (mData + o)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
        let lp := Program.legPtrAt fLData j
        sBody.readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) ∧
        sBody.readU8 (lp + LegOff.side) = s4.readU8 (lp + LegOff.side) ∧
        sBody.readU64 (lp + LegOff.marketId) = s4.readU64 (lp + LegOff.marketId) ∧
        sBody.readU64 (lp + LegOff.rawBasis) = s4.readU64 (lp + LegOff.rawBasis) ∧
        sBody.readU64 (lp + LegOff.entryK) = s4.readU64 (lp + LegOff.entryK)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
        let lp := Program.legPtrAt fSData j
        sBody.readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) ∧
        sBody.readU8 (lp + LegOff.side) = s4.readU8 (lp + LegOff.side) ∧
        sBody.readU64 (lp + LegOff.marketId) = s4.readU64 (lp + LegOff.marketId) ∧
        sBody.readU64 (lp + LegOff.rawBasis) = s4.readU64 (lp + LegOff.rawBasis) ∧
        sBody.readU64 (lp + LegOff.entryK) = s4.readU64 (lp + LegOff.entryK)) ∧
      sBody.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) ≠ 0 ∧
      sBody.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) ≠ 0 ∧
      (((sL == SIDE_FLAT) = true ∨
        (s4.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG ∧
         s4.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = s4.readU64 (mData + MktOff.kLong))) →
        svmLegLossAt mData fLData slotL sBody = 0) ∧
      (((sS == SIDE_FLAT) = true ∨
        (s4.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT ∧
         s4.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) = s4.readU64 (mData + MktOff.kShort))) →
        svmLegLossAt mData fSData slotS sBody = 0) := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hHdrL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s5, hSpr, hTail⟩
  have hSpr' := kernel_applyExecSpread_spec mData fLData fSData qty execPrice true s4 s5 hfL hfS hLS (hSp4.mono (by omega)) hSpr
  have hMSpr := hSpr'.1; have hStSpr := hSpr'.2.1; have hClamp := hSpr'.2.2.2.1
  rcases hSpr'.2.2.2.2 with ⟨spL, spS, hSpLe, hSpCapL, hSpCapS⟩
  have hSp5 : StackRoom s5 552 := hStSpr.room_after (need := 552) hSp4
  have hMkt45 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s5.readU64 (mData + o) = s4.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx))
        (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx))
  have hLockL45 : s5.readU64 (fLData + PflOff.totalLockedMm) = s4.readU64 (fLData + PflOff.totalLockedMm) :=
    hfL.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
      hr.elim (spanValid_field_disj hfL (by decide) (by decide) (by decide) hx)
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) h))
  have hLockS45 : s5.readU64 (fSData + PflOff.totalLockedMm) = s4.readU64 (fSData + PflOff.totalLockedMm) :=
    hfS.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
        (spanValid_field_disj hfS (by decide) (by decide) (by decide) hx)
  have hLegL45 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fLData j
      s5.readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) ∧
      s5.readU8 (lp + LegOff.side) = s4.readU8 (lp + LegOff.side) ∧
      s5.readU64 (lp + LegOff.marketId) = s4.readU64 (lp + LegOff.marketId) ∧
      s5.readU64 (lp + LegOff.rawBasis) = s4.readU64 (lp + LegOff.rawBasis) ∧
      s5.readU64 (lp + LegOff.entryK) = s4.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hfL hj hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)) (hfS.inSpan_sub (by decide) h))
  have hLegS45 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fSData j
      s5.readU8 (lp + LegOff.active) = s4.readU8 (lp + LegOff.active) ∧
      s5.readU8 (lp + LegOff.side) = s4.readU8 (lp + LegOff.side) ∧
      s5.readU64 (lp + LegOff.marketId) = s4.readU64 (lp + LegOff.marketId) ∧
      s5.readU64 (lp + LegOff.rawBasis) = s4.readU64 (lp + LegOff.rawBasis) ∧
      s5.readU64 (lp + LegOff.entryK) = s4.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hfS hj hMSpr fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h))
  have hTail := bind_loadU64_ok hTail; have hTail := bind_loadU64_ok hTail
  have hTail := bind_loadU64_ok hTail; have hTail := bind_loadU64_ok hTail; have hTail := bind_loadU64_ok hTail
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hTail with ⟨oiL', _, hTail⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hTail with ⟨oiS', _, hTail⟩
  have ⟨_, hTail⟩ := bind_require_ok hTail; have hTail := bind_loadU64_ok hTail
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨openNot, s6, hON, hTail⟩
  have ⟨_, _, hSp6, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ POS_SCALE openNot s5 s6 (hSp5.mono (by omega)).1 hON
  have hA56 : AccMemUnchanged s5 s6 := WritesWithin.mulDiv64Ceil_stack_frame _ _ POS_SCALE openNot s5 s6 (hSp5.mono (by omega)).1 hSp5.2 hON
  have hSt56 := StackStep.of_mulDiv (hSp5.mono (by omega)) hSp6
  have ⟨_, hTail⟩ := bind_require_ok hTail
  have hSp6r : StackRoom s6 544 := hSt56.room_after (need := 544) hSp5
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨rawAddL, s7, hRAL, hTail⟩
  have ⟨hA67, hSt67, _, hRALGe⟩ := postAdlRawAddU64_spec qty _ _ rawAddL s6 s7 (hSp6r.mono (by omega)) hRAL
  have hSp7r : StackRoom s7 536 := hSt67.room_after (need := 536) hSp6r
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨rawAddS, s8, hRAS, hTail⟩
  have ⟨hA78, hSt78, _, hRASGe⟩ := postAdlRawAddU64_spec qty _ _ rawAddS s7 s8 (hSp7r.mono (by omega)) hRAS
  have hSp8r : StackRoom s8 528 := hSt78.room_after (need := 528) hSp7r
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hTail with ⟨rL', _, hTail⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hTail with ⟨rS', _, hTail⟩
  have ⟨_, hTail⟩ := bind_require_ok hTail; have hTail := bind_loadU64_ok hTail
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨fee, s9, hFee, hTail⟩
  have ⟨hFeeEq, hA89, hSt89⟩ := computeMarginReq_spec qty _ _ fee s8 s9 (hSp8r.mono (by omega)) hFee
  have hSp9r : StackRoom s9 512 := hSt89.room_after (need := 512) hSp8r
  have hA59 : AccMemUnchanged s5 s9 := ((hA56.trans hA67).trans hA78).trans hA89
  rw [memEqOutside_acc_readU64_eq hm (by decide) ((hA56.trans hA67).trans hA78),
      hMkt45 MktOff.markPrice (by decide), hMkt45 MktOff.tradeFeeBps (by decide)] at hFeeEq
  rcases tradeCore_mode0_fee_helper hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp9r hTail with
    ⟨s10, hSp10r, hCapL9_10, hCapS9_10, hRew9_10, hMkt9_10, hLegL9_10, hLegS9_10, hTail⟩
  rcases tradeCore_optInit_helper hm hfL hIdxL hMFL (by decide) hTail with
    ⟨s10a, hM10a, hSp10a, hInitL, hNoInitL, _, _, _, hTail⟩
  rcases tradeCore_optInit_helper hm hfS hIdxS hMFS (by decide) hTail with
    ⟨s10b, hM10b, hSp10b, hInitS, hNoInitS, _, _, _, hTail⟩
  have hSp10br : StackRoom s10b 480 := by unfold StackRoom at hSp10r ⊢; rw [hSp10b, hSp10a]; exact hSp10r
  rcases tradeCore_mode0_oiAdl_helper hm hfL hfS hIdxL hIdxS hMFL hMFS hLS hSp10br (by omega) (by omega) hTail with
    ⟨s11, hSp11, hM10b_11, hRawLPos11, hRawSPos11, hSideL10b_11, hEKL10b_11, hSideS10b_11, hEKS10b_11, hTail⟩
  have hM10_11 : memEqOutside s11.mem s10.mem (MemStackOr (fun x =>
      inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
      inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
      inSpan (mData + MktOff.activeLegs) 8 x ∨
      inSpan (Program.legPtrAt fLData slotL) PflOff.legStride x ∨
      inSpan (Program.legPtrAt fSData slotS) PflOff.legStride x)) := fun x hx => by
    rw [hM10b_11 x (fun h => hx (h.elim Or.inl (fun h2 => Or.inr (by
          rcases h2 with h | h | h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))),
        hM10b x (fun h => hx (Or.inr (h.elim (fun ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))) (fun hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))),
        hM10a x (fun h => hx (Or.inr (h.elim (fun ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))) (fun hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))]
  rcases tradeCore_mode0_tail_helper hm hfL hfS hIdxL hIdxS hMFL hMFS hLS hSp11 hTail with
    ⟨sBody, hMemLog, hCapL11_B, hCapS11_B, hMkt11_B, hLegL11_B, hLegS11_B⟩
  have hMkt10_11 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s11.readU64 (mData + o) = s10.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 d7 =>
    hm.memEqOutside_readU64 hf' hM10_11 fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact spanValid_field_disj hm hf' (by decide) d5 hx h
      · exact spanValid_field_disj hm hf' (by decide) d6 hx h
      · exact spanValid_field_disj hm hf' (by decide) d7 hx h
      · exact not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h)) (hm.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h)) (hm.inSpan_sub hf' hx)
  have hMkt4_B : ∀ o : UInt64, o = MktOff.marketId ∨ o = MktOff.kLong ∨ o = MktOff.kShort →
      sBody.readU64 (mData + o) = s4.readU64 (mData + o) := fun o ho => by
    rcases ho with rfl | rfl | rfl
    · rw [hMkt11_B _ (by decide), hMkt10_11 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMkt9_10 _ (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA59, hMkt45 _ (by decide)]
    · rw [hMkt11_B _ (by decide), hMkt10_11 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMkt9_10 _ (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA59, hMkt45 _ (by decide)]
    · rw [hMkt11_B _ (by decide), hMkt10_11 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hMkt9_10 _ (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA59, hMkt45 _ (by decide)]
  have hCapL10_11 : svmPflTotalCap fLData s11 = svmPflTotalCap fLData s10 :=
    memEqOutside_totalCap_eq hfL hM10_11
      (fun x hx hr => by
        have hxF := hfL.inSpan_sub (by decide) hx
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hIdxL) h (hHdrL.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h)))
      (fun x hx hr => by
        have hxF := hfL.inSpan_sub (by decide) hx
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hIdxL) h (hHdrL.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h)))
  have hCapS10_11 : svmPflTotalCap fSData s11 = svmPflTotalCap fSData s10 :=
    memEqOutside_totalCap_eq hfS hM10_11
      (fun x hx hr => by
        have hxF := hfS.inSpan_sub (by decide) hx
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h)) hxF
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hIdxS) h (hHdrS.inSpan_sub (by decide) hx))
      (fun x hx hr => by
        have hxF := hfS.inSpan_sub (by decide) hx
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h)) hxF
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hIdxS) h (hHdrS.inSpan_sub (by decide) hx))
  have hOthL10_11 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      s11.readU8 (lp + LegOff.active) = s10.readU8 (lp + LegOff.active) ∧
      s11.readU8 (lp + LegOff.side) = s10.readU8 (lp + LegOff.side) ∧
      s11.readU64 (lp + LegOff.marketId) = s10.readU64 (lp + LegOff.marketId) ∧
      s11.readU64 (lp + LegOff.rawBasis) = s10.readU64 (lp + LegOff.rawBasis) ∧
      s11.readU64 (lp + LegOff.entryK) = s10.readU64 (lp + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hfL hj hM10_11 fun x hx hr => by
      have hxF := hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfL hj hIdxL hne) h hx
      · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h))
  have hOthS10_11 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      s11.readU8 (lp + LegOff.active) = s10.readU8 (lp + LegOff.active) ∧
      s11.readU8 (lp + LegOff.side) = s10.readU8 (lp + LegOff.side) ∧
      s11.readU64 (lp + LegOff.marketId) = s10.readU64 (lp + LegOff.marketId) ∧
      s11.readU64 (lp + LegOff.rawBasis) = s10.readU64 (lp + LegOff.rawBasis) ∧
      s11.readU64 (lp + LegOff.entryK) = s10.readU64 (lp + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hfS hj hM10_11 fun x hx hr => by
      have hxF := hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h)) hxF
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfS hj hIdxS hne) h hx
  have hLegL10a_10b := memEqOutside_leg_fields_eq hfL hIdxL (memEqOutside_weaken hM10b (fun _ h => Or.inr h)) fun x hx hr =>
    hr.elim (fun h => spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL hx)))
      (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL hx))
        (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h)))
  have hLegS10_10a := memEqOutside_leg_fields_eq hfS hIdxS (memEqOutside_weaken hM10a (fun _ h => Or.inr h)) fun x hx hr =>
    hr.elim (fun h => spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS hx)))
      (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h))
        (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS hx)))
  have hKS10a : s10a.readU64 (mData + MktOff.kShort) = s10.readU64 (mData + MktOff.kShort) :=
    DoStep.readU64_eq_of_mem_eq_outside (hNW_M MktOff.kShort (by decide)) hM10a fun x hx hr =>
      hr.elim (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)
        (fun h => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h)) (hm.inSpan_sub (by decide) hx))
  refine ⟨sBody, fee.toNat, spL, spS, hMemLog, fun hNe => hClamp rfl hNe, ?_, ?_,
    by have h1 := accMem_preserves_totalCap hfL hA59
       have hSpL' : svmPflTotalCap fLData s5 + spL = svmPflTotalCap fLData s4 + spS := by unfold svmPflTotalCap; rw [hLockL45]; omega
       omega,
    by have h1 := accMem_preserves_totalCap hfS hA59
       have hSpS' : svmPflTotalCap fSData s5 + spS = svmPflTotalCap fSData s4 + spL := by unfold svmPflTotalCap; rw [hLockS45]; omega
       omega,
    by rw [hMkt11_B _ (by decide), hMkt10_11 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           hRew9_10, memEqOutside_acc_readU64_eq hm (by decide) hA59, hMkt45 _ (by decide)],
    hMkt4_B,
    fun j hj hne => by
      have p0 := hLegL45 j hj; have p1 := accMem_preserves_leg_fields hfL hj hA59; have p2 := hLegL9_10 j hj
      have p3 := hOthL10_11 j hj hne; have p4 := hLegL11_B j hj
      exact ⟨p4.1.trans (p3.1.trans (p2.1.trans (p1.1.trans p0.1))), p4.2.1.trans (p3.2.1.trans (p2.2.1.trans (p1.2.1.trans p0.2.1))),
        p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1))),
        p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans (p1.2.2.2.1.trans p0.2.2.2.1))),
        p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans (p1.2.2.2.2.trans p0.2.2.2.2)))⟩,
    fun j hj hne => by
      have p0 := hLegS45 j hj; have p1 := accMem_preserves_leg_fields hfS hj hA59; have p2 := hLegS9_10 j hj
      have p3 := hOthS10_11 j hj hne; have p4 := hLegS11_B j hj
      exact ⟨p4.1.trans (p3.1.trans (p2.1.trans (p1.1.trans p0.1))), p4.2.1.trans (p3.2.1.trans (p2.2.1.trans (p1.2.1.trans p0.2.1))),
        p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans (p1.2.2.1.trans p0.2.2.1))),
        p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans (p1.2.2.2.1.trans p0.2.2.2.1))),
        p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans (p1.2.2.2.2.trans p0.2.2.2.2)))⟩,
    fun h0 => by
      have : (s11.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat = 0 := by rw [← (hLegL11_B slotL hIdxL).2.2.2.1, h0]; rfl
      omega,
    fun h0 => by
      have : (s11.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat = 0 := by rw [← (hLegS11_B slotS hIdxS).2.2.2.1, h0]; rfl
      omega,
    fun hCond => ?_, fun hCond => ?_⟩
  · unfold maxTradeFeeNat; simp only [show ((0 : UInt8) = 1) = False by decide, show ((0 : UInt8) = 4) = False by decide, ↓reduceIte]; omega
  · unfold maxTradeSpreadNat; simp only [show ((0 : UInt8) = 4) = False by decide, ↓reduceIte]; exact hSpLe
  · apply svmLegLossAt_zero_of_entryK_eq
    have hSEq := (hLegL11_B slotL hIdxL).2.1.trans (hSideL10b_11.trans hLegL10a_10b.2.1)
    have hEEq := (hLegL11_B slotL hIdxL).2.2.2.2.trans (hEKL10b_11.trans hLegL10a_10b.2.2.2.2)
    by_cases hFl : (sL == SIDE_FLAT) = true
    · have ⟨hSA, hEA⟩ := hInitL hFl
      rw [hSEq, hEEq, hSA, hEA]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hMkt4_B MktOff.kLong (Or.inr (Or.inl rfl)), hMkt9_10 MktOff.kLong (by decide) (by decide) (by decide),
          memEqOutside_acc_readU64_eq hm (by decide) hA59, hMkt45 MktOff.kLong (by decide)]
    · have ⟨hS4, hE4⟩ := hCond.elim (fun h => absurd h hFl) id
      rw [hSEq, hEEq, hNoInitL hFl, (hLegL9_10 slotL hIdxL).2.1, (accMem_preserves_leg_fields hfL hIdxL hA59).2.1,
          (hLegL45 slotL hIdxL).2.1, hS4,
          (hLegL9_10 slotL hIdxL).2.2.2.2, (accMem_preserves_leg_fields hfL hIdxL hA59).2.2.2.2,
          (hLegL45 slotL hIdxL).2.2.2.2, hE4]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hMkt4_B MktOff.kLong (Or.inr (Or.inl rfl))]
  · apply svmLegLossAt_zero_of_entryK_eq
    have hSEq := (hLegS11_B slotS hIdxS).2.1.trans hSideS10b_11
    have hEEq := (hLegS11_B slotS hIdxS).2.2.2.2.trans hEKS10b_11
    have hSNeL : (SIDE_SHORT == SIDE_LONG) = false := by decide
    by_cases hFl : (sS == SIDE_FLAT) = true
    · have ⟨hSB, hEB⟩ := hInitS hFl
      rw [hSEq, hEEq, hSB, hEB, hSNeL]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hMkt4_B MktOff.kShort (Or.inr (Or.inr rfl)), hKS10a,
          hMkt9_10 MktOff.kShort (by decide) (by decide) (by decide),
          memEqOutside_acc_readU64_eq hm (by decide) hA59, hMkt45 MktOff.kShort (by decide)]
    · have ⟨hS4, hE4⟩ := hCond.elim (fun h => absurd h hFl) id
      rw [hSEq, hEEq, hNoInitS hFl, hLegS10_10a.2.1, (hLegS9_10 slotS hIdxS).2.1, (accMem_preserves_leg_fields hfS hIdxS hA59).2.1,
          (hLegS45 slotS hIdxS).2.1, hS4,
          hLegS10_10a.2.2.2.2, (hLegS9_10 slotS hIdxS).2.2.2.2, (accMem_preserves_leg_fields hfS hIdxS hA59).2.2.2.2,
          (hLegS45 slotS hIdxS).2.2.2.2, hE4, hSNeL]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hMkt4_B MktOff.kShort (Or.inr (Or.inr rfl))]

/-- Mode 0 (`tradeCore`) exact capital/fee/spread/loss proof (cleanly factored). -/
private theorem tradeCore_mode0_cap_spec
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : UInt64} {sClk sOut : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpClk : StackRoom sClk 680)
    (hQtyPos : 0 < qty.toNat)
    (hMode0 : (do
      SolanaM.require (sClk.readU8 (mData + MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
      let __do_lift ← loadU8 mData MktOff.deficitMode
      SolanaM.require (__do_lift == 0) PErr.adlHaircutActive
      Program.checkOracleFresh mData curSlot
      let slotL ← Program.findOrAllocLegSlot fLData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
      let slotS ← Program.findOrAllocLegSlot fSData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
      let sL ← loadU8 (Program.legPtrAt fLData slotL) LegOff.side
      let sS ← loadU8 (Program.legPtrAt fSData slotS) LegOff.side
      SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG) PErr.invalidSide
      SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false false
      Program.applyExecSpread mData fLData fSData qty execPrice
      let oiL ← loadU64 mData MktOff.oiLong
      let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong
      let rS ← loadU64 mData MktOff.rawBasisShort
      let maxOi ← loadU64 mData MktOff.maxOi
      let oiL' ← checkedAdd64 oiL qty
      let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (decide (oiL' ≤ maxOi) && decide (oiS' ≤ maxOi)) PErr.oiLimitExceeded
      let markP ← loadU64 mData MktOff.markPrice
      let openNot ← Math.mulDiv64Ceil (if oiL' > oiS' then oiL' else oiS') markP POS_SCALE
      SolanaM.require (decide (openNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded
      let rawAddL ← Program.postAdlRawAddU64 qty oiL rL
      let rawAddS ← Program.postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL
      let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (decide (rL' ≤ MAX_RAW) && decide (rS' ≤ MAX_RAW) && decide (oiL' ≤ rL') && decide (oiS' ≤ rS')) PErr.oiLimitExceeded
      let __do_lift ← loadU64 mData MktOff.tradeFeeBps
      let fee ← Program.computeMarginReq qty markP __do_lift
      if fee > 0 then do
        let cL ← loadU64 fLData PflOff.capital
        let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cL ≥ fee) && decide (cS ≥ fee)) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee)
        storeU64 fSData PflOff.capital (cS - fee)
        let __do_lift ← checkedAdd64 fee fee
        Program.creditTradeFee dData mData __do_lift
        Program.updatePremiumEwma mData qty execPrice markP (if oiL' > oiS' then oiL' else oiS') fee
      else pure ()
      if (sL == SIDE_FLAT) = true then do
        storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_LONG
        let __do_lift ← loadU64 mData MktOff.kLong
        storeU64 (Program.legPtrAt fLData slotL) LegOff.entryK __do_lift
        Program.addU64At mData MktOff.activeLegs 1
      else pure ()
      if (sS == SIDE_FLAT) = true then do
        storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT
        let __do_lift ← loadU64 mData MktOff.kShort
        storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK __do_lift
        Program.addU64At mData MktOff.activeLegs 1
      else pure ()
      Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL
      Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
      storeU64 mData MktOff.oiLong oiL'
      storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'
      storeU64 mData MktOff.rawBasisShort rS'
      let __do_lift ← Program.deriveAdlU64 oiL' rL'
      storeU64 mData MktOff.adlLong __do_lift
      let __do_lift ← Program.deriveAdlU64 oiS' rS'
      storeU64 mData MktOff.adlShort __do_lift
      Program.syncLegMargins mData fLData slotL curSlot
      Program.syncLegMargins mData fSData slotS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      let __do_lift ← loadU64 mData MktOff.markPrice
      log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (0 : UInt8).toUInt64) qty execPrice __do_lift) sClk = .ok () sOut) :
    ∃ sBody, sOut.mem = sBody.mem ∧ TradeCoreCapPost mData fLData fSData 0 qty.toNat execPrice.toNat 0 sClk sBody := by
  have ⟨_, hMode0⟩ := bind_require_ok hMode0
  have hMode0 := bind_loadU8_ok hMode0; have ⟨_, hMode0⟩ := bind_require_ok hMode0
  rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hMode0 with ⟨_, _, hMode0⟩
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotL, s1, hFL, hMode0⟩
  have pFL := findOrAllocLegSlot_cap_pres hm hfL hMFL hFL
  have hSp1 : StackRoom s1 680 := by
    have ⟨_, hSpEq, _⟩ := findOrAllocLegSlot_spec fLData mktKeyPtr _ slotL sClk s1 hfL hFL
    unfold StackRoom at hSpClk ⊢; rw [hSpEq]; exact hSpClk
  have pS01 := disj_pfl_preserves_all hfS pFL.2.2.2.2.2.2.2.2 (fun x hx hr => spansDisj_contra hLS hr hx)
    (pFL.2.2.2.2.2.2.2.1 MktOff.marketId (by decide)) (pFL.2.2.2.2.2.2.2.1 MktOff.kLong (by decide)) (pFL.2.2.2.2.2.2.2.1 MktOff.kShort (by decide))
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotS, s2, hFS, hMode0⟩
  have pFS := findOrAllocLegSlot_cap_pres hm hfS hMFS hFS
  have hSp2 : StackRoom s2 680 := by
    have ⟨_, hSpEq, _⟩ := findOrAllocLegSlot_spec fSData mktKeyPtr _ slotS s1 s2 hfS hFS
    unfold StackRoom at hSp1 ⊢; rw [hSpEq]; exact hSp1
  have pL12 := disj_pfl_preserves_all hfL pFS.2.2.2.2.2.2.2.2 (fun x hx hr => spansDisj_contra hLS hx hr)
    (pFS.2.2.2.2.2.2.2.1 MktOff.marketId (by decide)) (pFS.2.2.2.2.2.2.2.1 MktOff.kLong (by decide)) (pFS.2.2.2.2.2.2.2.1 MktOff.kShort (by decide))
  have hMkt02 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s2.readU64 (mData + o) = sClk.readU64 (mData + o) :=
    fun o hf' => (pFS.2.2.2.2.2.2.2.1 o hf').trans (pFL.2.2.2.2.2.2.2.1 o hf')
  have hMode0 := bind_loadU8_ok hMode0; have hMode0 := bind_loadU8_ok hMode0
  have ⟨hReqSL, hMode0⟩ := bind_require_ok hMode0
  have ⟨hReqSS, hMode0⟩ := bind_require_ok hMode0
  simp only [Bool.or_eq_true, beq_iff_eq] at hReqSL hReqSS
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s3, hSetL, hMode0⟩
  have pSetL := settleAndRefreshLeg_cap_helper hd hm hfL pFL.1 hDM hDFL hMFL (hSp2.mono (by omega))
    (by rw [(pL12.2.2.2 slotL pFL.1).1]; exact pFL.2.1)
    (by rw [(pL12.2.2.2 slotL pFL.1).2.2.1, pFL.2.2.1, hMkt02 MktOff.marketId (by decide)]) hSetL
  have hSp3 : StackRoom s3 624 := pSetL.2.2.2.2.2.2.2.2.2.room_after (need := 624) hSp2
  have pS23 := disj_pfl_preserves_all hfS pSetL.2.2.2.2.2.2.2.2.1 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFS h hx
      · exact spansDisj_contra hMFS h hx
      · exact spansDisj_contra hLS h hx) pSetL.2.2.2.2.2.2.2.1.1 pSetL.2.2.2.2.2.2.2.1.2.1 pSetL.2.2.2.2.2.2.2.1.2.2.1
  rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s4, hSetS, hMode0⟩
  have pSetS := settleAndRefreshLeg_cap_helper hd hm hfS pFS.1 hDM hDFS hMFS (hSp3.mono (by omega))
    (by rw [(pS23.2.2.2 slotS pFS.1).1]; exact pFS.2.1)
    (by rw [(pS23.2.2.2 slotS pFS.1).2.2.1, pFS.2.2.1, pSetL.2.2.2.2.2.2.2.1.1, hMkt02 MktOff.marketId (by decide)]) hSetS
  have hSp4 : StackRoom s4 568 := pSetS.2.2.2.2.2.2.2.2.2.room_after (need := 568) hSp3
  have pL34 := disj_pfl_preserves_all hfL pSetS.2.2.2.2.2.2.2.2.1 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFL h hx
      · exact spansDisj_contra hMFL h hx
      · exact spansDisj_contra hLS hx h) pSetS.2.2.2.2.2.2.2.1.1 pSetS.2.2.2.2.2.2.2.1.2.1 pSetS.2.2.2.2.2.2.2.1.2.2.1
  let lossL := svmLegLossAt mData fLData slotL s2
  let lossS := svmLegLossAt mData fSData slotS s3
  rcases tradeCore_mode0_suffix_helper hd hm hfL hfS pFL.1 pFS.1 hDM hDFL hDFS hMFL hMFS hLS hSp4 hQtyPos hMode0 with
    ⟨sBody, fee, spL, spS, hSuf⟩
  have hMkt04_mp : s4.readU64 (mData + MktOff.markPrice) = sClk.readU64 (mData + MktOff.markPrice) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.1, hMkt02 MktOff.markPrice (by decide)]
  have hMkt04_bps : s4.readU64 (mData + MktOff.tradeFeeBps) = sClk.readU64 (mData + MktOff.tradeFeeBps) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.1, hMkt02 MktOff.tradeFeeBps (by decide)]
  have hMkt04_mmb : s4.readU64 (mData + MktOff.maxMoveBps) = sClk.readU64 (mData + MktOff.maxMoveBps) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.2.1, hMkt02 MktOff.maxMoveBps (by decide)]
  have hMkt04_rew : s4.readU64 (mData + MktOff.rewardAccrued) = sClk.readU64 (mData + MktOff.rewardAccrued) := by
    rw [pSetS.2.2.2.2.2.2.2.1.2.2.2.2.2.2, pSetL.2.2.2.2.2.2.2.1.2.2.2.2.2.2, hMkt02 MktOff.rewardAccrued (by decide)]
  have hOthL2_B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      sBody.readU8 (lp + LegOff.active) = s2.readU8 (lp + LegOff.active) ∧
      sBody.readU8 (lp + LegOff.side) = s2.readU8 (lp + LegOff.side) ∧
      sBody.readU64 (lp + LegOff.marketId) = s2.readU64 (lp + LegOff.marketId) ∧
      sBody.readU64 (lp + LegOff.rawBasis) = s2.readU64 (lp + LegOff.rawBasis) ∧
      sBody.readU64 (lp + LegOff.entryK) = s2.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := pSetL.2.2.2.2.2.2.1 j hj hne; have p2 := pL34.2.2.2 j hj; have p3 := hSuf.2.2.2.2.2.2.2.2.1 j hj hne
    exact ⟨p3.1.trans (p2.1.trans p1.1), p3.2.1.trans (p2.2.1.trans p1.2.1),
      p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1), p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1),
      p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)⟩
  have hOthS3_B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      sBody.readU8 (lp + LegOff.active) = s3.readU8 (lp + LegOff.active) ∧
      sBody.readU8 (lp + LegOff.side) = s3.readU8 (lp + LegOff.side) ∧
      sBody.readU64 (lp + LegOff.marketId) = s3.readU64 (lp + LegOff.marketId) ∧
      sBody.readU64 (lp + LegOff.rawBasis) = s3.readU64 (lp + LegOff.rawBasis) ∧
      sBody.readU64 (lp + LegOff.entryK) = s3.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := pSetS.2.2.2.2.2.2.1 j hj hne; have p2 := hSuf.2.2.2.2.2.2.2.2.2.1 j hj hne
    exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.1.trans p1.2.2.1, p2.2.2.2.1.trans p1.2.2.2.1, p2.2.2.2.2.trans p1.2.2.2.2⟩
  refine ⟨sBody, hSuf.1, hQtyPos, Or.inl rfl, fun _ hNe => ?_, fun hCl => ?_, fun hCl => ?_,
    lossL, lossS, fee, fee, spL, spS,
    by rw [← hMkt04_mp, ← hMkt04_bps]; exact hSuf.2.2.1,
    by rw [← hMkt04_mp, ← hMkt04_bps]; exact hSuf.2.2.1,
    by have := hSuf.2.2.2.2.2.2.1; rw [hMkt04_rew] at this; omega,
    by rw [← hMkt04_mp]; exact hSuf.2.2.2.1,
    by have := pFL.2.2.2.1; have := pL12.1; have := pSetL.1; have := pL34.1; have := hSuf.2.2.2.2.1; omega,
    by have := pS01.1; have := pFS.2.2.2.1; have := pS23.1; have := pSetS.1; have := hSuf.2.2.2.2.2.1; omega,
    fun _ => by rw [← pFL.2.2.2.2.2.1, ← pL12.2.2.1]; exact svmLegLossAt_le_sum pFL.1,
    fun _ => by rw [← pS01.2.2.1, ← pFS.2.2.2.2.2.1, ← pS23.2.2.1]; exact svmLegLossAt_le_sum pFS.1,
    fun hCl => ?_, fun hCl => ?_⟩
  · have hC := hSuf.2.1 (fun h => hNe (by rw [h]; rfl))
    rw [hMkt04_mp, hMkt04_mmb] at hC; exact hC
  · exact svmPflLegsClean_of_single_slot (pL12.2.1 (pFL.2.2.2.2.1 hCl))
      (fun j hj hne => by have p := hOthL2_B j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩) (fun _ hR => absurd hR hSuf.2.2.2.2.2.2.2.2.2.2.1)
  · exact svmPflLegsClean_of_single_slot (pS23.2.1 (pFS.2.2.2.2.1 (pS01.2.1 hCl)))
      (fun j hj hne => by have p := hOthS3_B j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩) (fun _ hR => absurd hR hSuf.2.2.2.2.2.2.2.2.2.2.2.1)
  · have hZ : svmLegLossAt mData fLData slotL sBody = 0 := hSuf.2.2.2.2.2.2.2.2.2.2.2.2.1 <| by
      by_cases hFl : (s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) == SIDE_FLAT) = true
      · exact Or.inl hFl
      · refine Or.inr ⟨?_, ?_⟩
        · have hIsL := hReqSL.elim (fun h => absurd (beq_iff_eq.mpr h) hFl) id
          rw [(pL34.2.2.2 slotL pFL.1).2.1, pSetL.2.2.2.1, hIsL]
        · have hNeFl : s2.readU8 (Program.legPtrAt fLData slotL + LegOff.side) ≠ SIDE_FLAT := fun h => hFl (beq_iff_eq.mpr h)
          have hIsL := hReqSL.elim (fun h => absurd h hNeFl) id
          have hRPos2 : 0 < (s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat := by
            by_cases h0 : (s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat = 0
            · exact absurd (pL12.2.1 (pFL.2.2.2.2.1 hCl) slotL pFL.1 (by rw [(pL12.2.2.2 slotL pFL.1).1]; exact pFL.2.1) (UInt64.toNat_inj.mp h0)) hNeFl
            · omega
          have hEK3 := pSetL.2.1 hNeFl hRPos2
          rw [(pL34.2.2.2 slotL pFL.1).2.2.2.2, hEK3, hIsL]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [pSetS.2.2.2.2.2.2.2.1.2.1, pSetL.2.2.2.2.2.2.2.1.2.1]
    have hEq := svmPflMktLossSum_single_slot_zero pFL.1 (fun j hj hne => by
      have p := hOthL2_B j hj hne
      exact svmLegLossAt_eq_of_fields
        (by rw [hSuf.2.2.2.2.2.2.2.1 _ (Or.inl rfl), pSetS.2.2.2.2.2.2.2.1.1, pSetL.2.2.2.2.2.2.2.1.1])
        (by rw [hSuf.2.2.2.2.2.2.2.1 _ (Or.inr (Or.inl rfl)), pSetS.2.2.2.2.2.2.2.1.2.1, pSetL.2.2.2.2.2.2.2.1.2.1])
        (by rw [hSuf.2.2.2.2.2.2.2.1 _ (Or.inr (Or.inr rfl)), pSetS.2.2.2.2.2.2.2.1.2.2.1, pSetL.2.2.2.2.2.2.2.1.2.2.1])
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hZ
    rw [pL12.2.2.1, pFL.2.2.2.2.2.1] at hEq; omega
  · have hZ : svmLegLossAt mData fSData slotS sBody = 0 := hSuf.2.2.2.2.2.2.2.2.2.2.2.2.2 <| by
      by_cases hFl : (s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) == SIDE_FLAT) = true
      · exact Or.inl hFl
      · refine Or.inr ⟨?_, ?_⟩
        · have hIsS2 := hReqSS.elim (fun h => absurd (beq_iff_eq.mpr h) hFl) id
          rw [pSetS.2.2.2.1, (pS23.2.2.2 slotS pFS.1).2.1, hIsS2]
        · have hNeFl2 : s2.readU8 (Program.legPtrAt fSData slotS + LegOff.side) ≠ SIDE_FLAT := fun h => hFl (beq_iff_eq.mpr h)
          have hIsS3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT :=
            (pS23.2.2.2 slotS pFS.1).2.1.trans (hReqSS.elim (fun h => absurd h hNeFl2) id)
          have hNeFl3 : s3.readU8 (Program.legPtrAt fSData slotS + LegOff.side) ≠ SIDE_FLAT := by rw [hIsS3]; decide
          have hRPos3 : 0 < (s3.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat := by
            by_cases h0 : (s3.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat = 0
            · exact absurd (pS23.2.1 (pFS.2.2.2.2.1 (pS01.2.1 hCl)) slotS pFS.1 (by rw [(pS23.2.2.2 slotS pFS.1).1]; exact pFS.2.1) (UInt64.toNat_inj.mp h0)) hNeFl3
            · omega
          have hEK4 := pSetS.2.1 hNeFl3 hRPos3
          have hSNeL : (SIDE_SHORT == SIDE_LONG) = false := by decide
          rw [hEK4, hIsS3, hSNeL]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [pSetS.2.2.2.2.2.2.2.1.2.2.1]
    have hEq := svmPflMktLossSum_single_slot_zero pFS.1 (fun j hj hne => by
      have p := hOthS3_B j hj hne
      exact svmLegLossAt_eq_of_fields
        (by rw [hSuf.2.2.2.2.2.2.2.1 _ (Or.inl rfl), pSetS.2.2.2.2.2.2.2.1.1])
        (by rw [hSuf.2.2.2.2.2.2.2.1 _ (Or.inr (Or.inl rfl)), pSetS.2.2.2.2.2.2.2.1.2.1])
        (by rw [hSuf.2.2.2.2.2.2.2.1 _ (Or.inr (Or.inr rfl)), pSetS.2.2.2.2.2.2.2.1.2.2.1])
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hZ
    rw [pS23.2.2.1, pFS.2.2.2.2.2.1, pS01.2.2.1] at hEq; omega

/-- Mode 1 (`tradeCore`) exact capital/fee/spread/loss proof (cleanly factored). -/
private theorem tradeCore_mode1_cap_spec
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : UInt64} {allowWideClose : UInt8} {sClk sOut : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpClk : StackRoom sClk 680)
    (hQtyPos : 0 < qty.toNat)
    (hMode1 : (do
      SolanaM.require (sClk.readU8 (mData + MktOff.status) == STATUS_ACTIVE || sClk.readU8 (mData + MktOff.status) == STATUS_WINDDOWN) PErr.invalidStatus
      let slotL ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
      let slotS ← Program.findLegLoop fSData (sClk.readU64 (mData + MktOff.marketId)) 0
      SolanaM.require (decide (slotL < MAX_LEGS) && decide (slotS < MAX_LEGS)) PErr.legNotFound
      Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotL + LegOff.market) PErr.marketMismatch
      Program.requireKeyEq mktKeyPtr (Program.legPtrAt fSData slotS + LegOff.market) PErr.marketMismatch
      let __do_lift ← loadU8 (Program.legPtrAt fLData slotL) LegOff.side
      let __do_lift_1 ← loadU8 (Program.legPtrAt fSData slotS) LegOff.side
      SolanaM.require (__do_lift == SIDE_LONG && __do_lift_1 == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false false
      let oiL ← loadU64 mData MktOff.oiLong
      let oiS ← loadU64 mData MktOff.oiShort
      let rLegL ← loadU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis
      let rLegS ← loadU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis
      let rMktL ← loadU64 mData MktOff.rawBasisLong
      let rMktS ← loadU64 mData MktOff.rawBasisShort
      SolanaM.require (decide (qty ≤ oiL) && decide (qty ≤ oiS) && decide (rLegL > 0) && decide (rLegS > 0) && decide (rMktL > 0) && decide (rMktS > 0)) PErr.invalidParams
      let capL ← if (oiL == rMktL) = true then pure (if rLegL < oiL then rLegL else oiL)
                 else do let q ← Math.mulDiv64Ceil rLegL oiL rMktL; pure (if q < oiL then q else oiL)
      let capS ← if (oiS == rMktS) = true then pure (if rLegS < oiS then rLegS else oiS)
                 else do let q ← Math.mulDiv64Ceil rLegS oiS rMktS; pure (if q < oiS then q else oiS)
      SolanaM.require (decide (qty ≤ capL) && decide (qty ≤ capS)) PErr.invalidParams
      let redL ← Program.proportionalRawRedU64 qty rLegL rMktL oiL
      let redS ← Program.proportionalRawRedU64 qty rLegS rMktS oiS
      SolanaM.require (decide (redL > 0) && decide (redS > 0) && decide (rLegL ≥ redL) && decide (rLegS ≥ redS) && decide (rMktL ≥ redL) && decide (rMktS ≥ redS)) PErr.invalidParams
      SolanaM.require (decide (oiL - qty ≤ rMktL - redL) && decide (oiS - qty ≤ rMktS - redS)) PErr.invalidParams
      storeU64 mData MktOff.oiLong (oiL - qty)
      storeU64 mData MktOff.oiShort (oiS - qty)
      storeU64 mData MktOff.rawBasisLong (rMktL - redL)
      storeU64 mData MktOff.rawBasisShort (rMktS - redS)
      let __do_lift ← Program.deriveAdlU64 (oiL - qty) (rMktL - redL)
      storeU64 mData MktOff.adlLong __do_lift
      let __do_lift ← Program.deriveAdlU64 (oiS - qty) (rMktS - redS)
      storeU64 mData MktOff.adlShort __do_lift
      storeU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis (rLegL - redL)
      storeU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis (rLegS - redS)
      if (rLegL - redL == 0) = true then do
        storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_FLAT
        Program.subU64At mData MktOff.activeLegs 1
      else pure ()
      if (rLegS - redS == 0) = true then do
        storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_FLAT
        Program.subU64At mData MktOff.activeLegs 1
      else pure ()
      Program.syncLegMargins mData fLData slotL curSlot
      Program.syncLegMargins mData fSData slotS curSlot
      Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
      let markP ← loadU64 mData MktOff.markPrice
      if (execPrice != 0 && execPrice != markP) = true then
        if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot
        else Program.requirePortfolioIm fLData freshCtx curSlot
      else pure ()
      Program.freeLegIfEmpty fLData slotL
      Program.freeLegIfEmpty fSData slotS
      let __do_lift ← loadU64 mData MktOff.markPrice
      log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (1 : UInt8).toUInt64) qty execPrice __do_lift) sClk = .ok () sOut) :
    ∃ sBody, sOut.mem = sBody.mem ∧ TradeCoreCapPost mData fLData fSData 1 qty.toNat execPrice.toNat allowWideClose sClk sBody := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hHdrL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have ⟨_, hMode1⟩ := bind_require_ok hMode1
  rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hMode1 with ⟨slotL, hFindL, hMode1⟩
  rcases bind_pureM_ok (findLegLoop_pure fSData _ 0) hMode1 with ⟨slotS, hFindS, hMode1⟩
  have ⟨hSlB, hMode1⟩ := bind_require_ok hMode1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSlB
  have hIdxL : slotL.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlB.1
  have hIdxS : slotS.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSlB.2
  have ⟨_, hActL0, hMidL0⟩ := findLegLoop_found fLData _ 0 slotL sClk sClk hFindL hIdxL
  have ⟨_, hActS0, hMidS0⟩ := findLegLoop_found fSData _ 0 slotS sClk sClk hFindS hIdxS
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode1 with ⟨_, _, hMode1⟩
  have hMode1 := bind_loadU8_ok hMode1; have hMode1 := bind_loadU8_ok hMode1
  have ⟨hSideB, hMode1⟩ := bind_require_ok hMode1
  simp only [Bool.and_eq_true, beq_iff_eq] at hSideB
  have hSideL0 : sClk.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := hSideB.1
  have hSideS0 : sClk.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := hSideB.2
  -- 1. settleAndRefreshLeg L & S
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfL, s1, hSetL, hMode1⟩
  have hSetL' := settleAndRefreshLeg_cap_helper hd hm hfL hIdxL hDM hDFL hMFL (hSpClk.mono (by omega)) hActL0 hMidL0 hSetL
  rcases hSetL' with ⟨hCapL01, hEKL01, hAL01, hSL01, hML01, hRL01, hOthL01, hMkt01, hMem01, hSt01⟩
  have hSp1 : StackRoom s1 624 := hSt01.room_after (need := 624) hSpClk
  have ⟨hCapS01, _, hSumS01, hLegS01⟩ :=
    disj_pfl_preserves_all hfS hMem01 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFS h hx
      · exact spansDisj_contra hMFS h hx
      · exact spansDisj_contra hLS h hx) hMkt01.1 hMkt01.2.1 hMkt01.2.2.1
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨sfS, s2, hSetS, hMode1⟩
  have ⟨hActS1, hSideS1, hMidS1, _, _⟩ := hLegS01 slotS hIdxS
  have hSetS' := settleAndRefreshLeg_cap_helper hd hm hfS hIdxS hDM hDFS hMFS (hSp1.mono (by omega))
    (by rw [hActS1]; exact hActS0) (by rw [hMidS1, hMidS0, hMkt01.1]) hSetS
  rcases hSetS' with ⟨hCapS12, hEKS12, hAS12, hSS12, hMS12, hRS12, hOthS12, hMkt12, hMem12, hSt12⟩
  have hSp2 : StackRoom s2 568 := hSt12.room_after (need := 568) hSp1
  have ⟨hCapL12, _, _, hLegL12⟩ :=
    disj_pfl_preserves_all hfL hMem12 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFL h hx
      · exact spansDisj_contra hMFL h hx
      · exact spansDisj_contra hLS hx h) hMkt12.1 hMkt12.2.1 hMkt12.2.2.1
  let lossL := svmLegLossAt mData fLData slotL sClk
  let lossS := svmLegLossAt mData fSData slotS s1
  have hLossLLe : lossL ≤ svmPflMktLossSum mData fLData sClk := svmLegLossAt_le_sum hIdxL
  have hLossSLe : lossS ≤ svmPflMktLossSum mData fSData sClk := by
    rw [← hSumS01]; exact svmLegLossAt_le_sum hIdxS
  -- 2. Reads + capL/capS + redL/redS: s2 -> s6 (`AccMemUnchanged`)
  have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
  have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
  have hMode1 := bind_loadU64_ok hMode1; have hMode1 := bind_loadU64_ok hMode1
  have ⟨hPosB, hMode1⟩ := bind_require_ok hMode1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPosB
  have hRLegLPos2 : 0 < (s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat := UInt64.lt_iff_toNat_lt.mp hPosB.1.1.1.2
  have hRLegSPos2 : 0 < (s2.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat := UInt64.lt_iff_toNat_lt.mp hPosB.1.1.2
  have hRLegLPos0 : 0 < (sClk.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis)).toNat := by
    have hEq := (hLegL12 slotL hIdxL).2.2.2.1.trans hRL01; rw [← hEq]; exact hRLegLPos2
  have hRLegSPos1 : 0 < (s1.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis)).toNat := by
    rw [← hRS12]; exact hRLegSPos2
  have hCap : ∀ (a b c : UInt64) (st : SvmState) (k : UInt64 → SolanaM Unit), StackRoom st 8 →
      (if (b == c) = true then pure (if a < b then a else b) >>= k
       else Math.mulDiv64Ceil a b c >>= fun q => pure (if q < b then q else b) >>= k) st = .ok () sOut →
      ∃ cap st1, AccMemUnchanged st st1 ∧ StackStep st st1 8 ∧ k cap st1 = .ok () sOut := fun a b c st k hsp hC => by
    rcases ite_sol_cases hC with hE | hM
    · rw [bind_ok_iff] at hE; rcases hE with ⟨cap, sa, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨_, hsa⟩; subst sa
      exact ⟨cap, st, AccMemUnchanged.refl st, StackStep.refl st 8, hk⟩
    · rw [bind_ok_iff] at hM; rcases hM with ⟨q, sa, hm1, hM⟩
      rw [bind_ok_iff] at hM; rcases hM with ⟨cap, sb, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨_, hsb⟩; subst sb
      have ⟨_, _, hSp', _⟩ := Math.mulDiv64Ceil_ok_spec a b c q st sa hsp.1 hm1
      exact ⟨cap, sa, WritesWithin.mulDiv64Ceil_stack_frame a b c q st sa hsp.1 hsp.2 hm1, StackStep.of_mulDiv hsp hSp', hk⟩
  rcases hCap _ _ _ s2 _ (hSp2.mono (by omega)) hMode1 with ⟨capL, s3, hA23, hSt23, hMode1⟩
  have hSp3 : StackRoom s3 560 := hSt23.room_after (need := 560) hSp2
  rcases hCap _ _ _ s3 _ (hSp3.mono (by omega)) hMode1 with ⟨capS, s4, hA34, hSt34, hMode1⟩
  have hSp4 : StackRoom s4 552 := hSt34.room_after (need := 552) hSp3
  have ⟨_, hMode1⟩ := bind_require_ok hMode1
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redL, s5, hRedL, hMode1⟩
  have ⟨hA45, hSt45, _⟩ := proportionalRawRedU64_spec qty _ _ _ redL s4 s5 (hSp4.mono (by omega)) hRedL
  have hSp5 : StackRoom s5 544 := hSt45.room_after (need := 544) hSp4
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redS, s6, hRedS, hMode1⟩
  have ⟨hA56, hSt56, _⟩ := proportionalRawRedU64_spec qty _ _ _ redS s5 s6 (hSp5.mono (by omega)) hRedS
  have hSp6 : StackRoom s6 536 := hSt56.room_after (need := 536) hSp5
  have hA26 : AccMemUnchanged s2 s6 := ((hA23.trans hA34).trans hA45).trans hA56
  have ⟨_, hMode1⟩ := bind_require_ok hMode1; have ⟨_, hMode1⟩ := bind_require_ok hMode1
  -- 3. OI/ADL/rawBasis/optional side=FLAT stores: s6 -> s8
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7a, w1, hMode1⟩; rw [storeU64_ok_iff] at w1
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7b, w2, hMode1⟩; rw [storeU64_ok_iff] at w2
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7c, w3, hMode1⟩; rw [storeU64_ok_iff] at w3
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7d, w4, hMode1⟩; rw [storeU64_ok_iff] at w4
  have hSp6d : StackRoom s7d 536 := by rw [w4, w3, w2, w1]; exact hSp6
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨adlL', s7e, hDL, hMode1⟩
  have ⟨_, hADL, hStDL⟩ := deriveAdlU64_spec _ _ adlL' s7d s7e (hSp6d.mono (by omega)) hDL
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7f, w5, hMode1⟩; rw [storeU64_ok_iff] at w5
  have hSp7f : StackRoom s7f 528 := by rw [w5]; exact hStDL.room_after (need := 528) hSp6d
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨adlS', s7g, hDS, hMode1⟩
  have ⟨_, hADS, hStDS⟩ := deriveAdlU64_spec _ _ adlS' s7f s7g (hSp7f.mono (by omega)) hDS
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7h, w6, hMode1⟩; rw [storeU64_ok_iff] at w6
  have hLpL := legPtrAt_spanValid hfL hIdxL; have hLpS := legPtrAt_spanValid hfS hIdxS
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7i, w7, hMode1⟩; rw [storeU64_ok_iff] at w7
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s7j, w8, hMode1⟩; rw [storeU64_ok_iff] at w8
  have hSp7j : StackRoom s7j 520 := by rw [w8, w7, w6]; exact hStDS.room_after (need := 520) hSp7f
  have hOptClr : ∀ (fX : Ptr) (slotX : UInt64) (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8)
      (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
      (cond : Bool) (st : SvmState) (rest : SolanaM Unit),
      (if cond = true then do storeU8 (Program.legPtrAt fX slotX) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1; rest else rest) st = .ok () sOut →
      ∃ st1, memEqOutside st1.mem st.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (Program.legPtrAt fX slotX) PflOff.legStride x) ∧
        st1.stackSp = st.stackSp ∧
        (cond = true → st1.readU8 (Program.legPtrAt fX slotX + LegOff.side) = SIDE_FLAT) ∧
        (cond ≠ true → st1 = st) ∧
        st1.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) = st.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) ∧
        st1.readU64 (Program.legPtrAt fX slotX + LegOff.entryK) = st.readU64 (Program.legPtrAt fX slotX + LegOff.entryK) ∧
        rest st1 = .ok () sOut := fun fX slotX hfX hIdxX hMFX cond st rest hStep => by
    by_cases hC : cond = true
    · simp only [hC, ↓reduceIte] at hStep
      have hLpX := legPtrAt_spanValid hfX hIdxX
      have hNWX := fun o hf' => (hLpX.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sa, wa, hStep⟩; rw [storeU8_ok_iff] at wa; subst sa
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sb, hSubA, hRest⟩
      have ⟨hMA, hSpA, _⟩ := subU64At_step hm (by decide) hSubA
      have hDisjMLp : ∀ x, inSpan (Program.legPtrAt fX slotX) PflOff.legStride x → ¬ inSpan (mData + MktOff.activeLegs) 8 x := fun x hx hA =>
        not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfX hIdxX hx)) (hm.inSpan_sub (by decide) hA)
      have hIn1 : inSpan (Program.legPtrAt fX slotX + LegOff.side) 1 (Program.legPtrAt fX slotX + LegOff.side) :=
        ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
      refine ⟨sb, fun x hx => ?_, hSpA, fun _ => ?_, fun h => absurd hC h, ?_, ?_, hRest⟩
      · rw [hMA x (fun h => hx (Or.inl h)), mem_writeU8_outside st _ x _ (fun h => hx (Or.inr (hLpX.inSpan_sub (by decide) h)))]
      · rw [DoStep.readU8_eq_of_mem_eq_outside hMA (hDisjMLp _ (hLpX.inSpan_sub (by decide) hIn1))]
        exact mem_writeU8_same st _ _
      · rw [DoStep.readU64_eq_of_mem_eq_outside (hNWX LegOff.rawBasis (by decide)) hMA (fun x hx => hDisjMLp x (hLpX.inSpan_sub (by decide) hx)),
            readU64_eq_of_memEqRange (hNWX LegOff.rawBasis (by decide)) fun x hx =>
              mem_writeU8_outside st _ x _ (spanValid_field_disj hLpX (by decide) (by decide) (by decide) hx)]
      · rw [DoStep.readU64_eq_of_mem_eq_outside (hNWX LegOff.entryK (by decide)) hMA (fun x hx => hDisjMLp x (hLpX.inSpan_sub (by decide) hx)),
            readU64_eq_of_memEqRange (hNWX LegOff.entryK (by decide)) fun x hx =>
              mem_writeU8_outside st _ x _ (spanValid_field_disj hLpX (by decide) (by decide) (by decide) hx)]
    · simp only [hC] at hStep
      exact ⟨st, memEqOutside_refl _ _, rfl, fun h => absurd h hC, fun _ => rfl, rfl, rfl, hStep⟩
  rcases hOptClr fLData slotL hfL hIdxL hMFL _ s7j _ hMode1 with ⟨s8a, hM8a, hSp8a, hClrL, hNoClrL, hRL8a, hEKL8a, hMode1⟩
  rcases hOptClr fSData slotS hfS hIdxS hMFS _ s8a _ hMode1 with ⟨s8, hM8b, hSp8b, hClrS, hNoClrS, hRS8b, hEKS8b, hMode1⟩
  have hSp8 : StackRoom s8 520 := by unfold StackRoom at hSp7j ⊢; rw [hSp8b, hSp8a]; exact hSp7j
  have hM6_8 : memEqOutside s8.mem s6.mem (MemStackOr (fun x =>
      inSpan (mData + MktOff.oiLong) 8 x ∨ inSpan (mData + MktOff.oiShort) 8 x ∨
      inSpan (mData + MktOff.rawBasisLong) 8 x ∨ inSpan (mData + MktOff.rawBasisShort) 8 x ∨
      inSpan (mData + MktOff.adlLong) 8 x ∨ inSpan (mData + MktOff.adlShort) 8 x ∨
      inSpan (mData + MktOff.activeLegs) 8 x ∨
      inSpan (Program.legPtrAt fLData slotL) PflOff.legStride x ∨
      inSpan (Program.legPtrAt fSData slotS) PflOff.legStride x)) := fun x hx => by
    rw [hM8b x (fun h => hx (Or.inr (h.elim (fun ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))) (fun hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))))))),
        hM8a x (fun h => hx (Or.inr (h.elim (fun ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))) (fun hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))),
        w8, mem_writeU64_outside_span s7i _ x _ (hLpS.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpS.inSpan_sub (by decide) h))))))))))),
        w7, mem_writeU64_outside_span s7h _ x _ (hLpL.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hLpL.inSpan_sub (by decide) h))))))))))),
        w6, mem_writeU64_outside_span s7g _ x _ (hNW_M MktOff.adlShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
        hADS x (fun h => hx (Or.inl h)),
        w5, mem_writeU64_outside_span s7e _ x _ (hNW_M MktOff.adlLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
        hADL x (fun h => hx (Or.inl h)),
        w4, mem_writeU64_outside_span s7c _ x _ (hNW_M MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        w3, mem_writeU64_outside_span s7b _ x _ (hNW_M MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        w2, mem_writeU64_outside_span s7a _ x _ (hNW_M MktOff.oiShort (by decide)) (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        w1, mem_writeU64_outside_span s6 _ x _ (hNW_M MktOff.oiLong (by decide)) (fun h => hx (Or.inr (Or.inl h)))]
  -- 4. syncLegMargins × 2 + applyExecSpread + optIm + freeLegIfEmpty × 2: s8 -> sBody
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s9, hSyL, hMode1⟩
  have ⟨hCapL89, hLegL89, hMkt89, hMemF89, hSt89⟩ := syncLegMargins_cap_helper hm hfL hIdxL hMFL (hSp8.mono (by omega)) hSyL
  have ⟨hCapS89, _, _, hLegS89⟩ := disj_pfl_preserves_all hfS hMemF89 (fun x hx hr => spansDisj_contra hLS hr hx)
    (hMkt89 MktOff.marketId (by decide)) (hMkt89 MktOff.kLong (by decide)) (hMkt89 MktOff.kShort (by decide))
  have hSp9 : StackRoom s9 480 := hSt89.room_after (need := 480) hSp8
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s10, hSyS, hMode1⟩
  have ⟨hCapS9_10, hLegS9_10, hMkt9_10, hMemF9_10, hSt9_10⟩ := syncLegMargins_cap_helper hm hfS hIdxS hMFS (hSp9.mono (by omega)) hSyS
  have ⟨hCapL9_10, _, _, hLegL9_10⟩ := disj_pfl_preserves_all hfL hMemF9_10 (fun x hx hr => spansDisj_contra hLS hx hr)
    (hMkt9_10 MktOff.marketId (by decide)) (hMkt9_10 MktOff.kLong (by decide)) (hMkt9_10 MktOff.kShort (by decide))
  have hSp10 : StackRoom s10 440 := hSt9_10.room_after (need := 440) hSp9
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s11, hSpr, hMode1⟩
  have ⟨hMSpr, hStSpr, _, hClamp, spS, spL, hSpLe, hSpCapS, hSpCapL⟩ :=
    kernel_applyExecSpread_spec mData fSData fLData qty execPrice (allowWideClose == 0) s10 s11 hfS hfL (spansDisjoint_symm hLS) (hSp10.mono (by omega)) hSpr
  have hSp11 : StackRoom s11 424 := hStSpr.room_after (need := 424) hSp10
  have hMkt10_11 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s11.readU64 (mData + o) = s10.readU64 (mData + o) := fun o hf' =>
    hm.memEqOutside_readU64 hf' hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx))
        (fun h => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx))
  have hLockL10_11 : s11.readU64 (fLData + PflOff.totalLockedMm) = s10.readU64 (fLData + PflOff.totalLockedMm) :=
    hfL.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) h))
        (spanValid_field_disj hfL (by decide) (by decide) (by decide) hx)
  have hLockS10_11 : s11.readU64 (fSData + PflOff.totalLockedMm) = s10.readU64 (fSData + PflOff.totalLockedMm) :=
    hfS.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
      hr.elim (spanValid_field_disj hfS (by decide) (by decide) (by decide) hx)
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
  have hLegL10_11 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fLData j
      s11.readU8 (lp + LegOff.active) = s10.readU8 (lp + LegOff.active) ∧
      s11.readU8 (lp + LegOff.side) = s10.readU8 (lp + LegOff.side) ∧
      s11.readU64 (lp + LegOff.marketId) = s10.readU64 (lp + LegOff.marketId) ∧
      s11.readU64 (lp + LegOff.rawBasis) = s10.readU64 (lp + LegOff.rawBasis) ∧
      s11.readU64 (lp + LegOff.entryK) = s10.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hfL hj hMSpr fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)) (hfS.inSpan_sub (by decide) h))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h))
  have hLegS10_11 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fSData j
      s11.readU8 (lp + LegOff.active) = s10.readU8 (lp + LegOff.active) ∧
      s11.readU8 (lp + LegOff.side) = s10.readU8 (lp + LegOff.side) ∧
      s11.readU64 (lp + LegOff.marketId) = s10.readU64 (lp + LegOff.marketId) ∧
      s11.readU64 (lp + LegOff.rawBasis) = s10.readU64 (lp + LegOff.rawBasis) ∧
      s11.readU64 (lp + LegOff.entryK) = s10.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hfS hj hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)))
  have hMode1 := bind_loadU64_ok hMode1
  have hOptIm : ∃ s12, AccMemUnchanged s11 s12 ∧
      (do
        Program.freeLegIfEmpty fLData slotL
        Program.freeLegIfEmpty fSData slotS
        let __do_lift ← loadU64 mData MktOff.markPrice
        log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (1 : UInt8).toUInt64) qty execPrice __do_lift) s12 = .ok () sOut := by
    rcases ite_sol_cases hMode1 with hIm | hSk
    · rcases ite_sol_cases hIm with hS | hL
      · rw [bind_ok_iff] at hS; rcases hS with ⟨_, s12, hi, ht⟩
        exact ⟨s12, (kernel_requirePortfolioIm_spec fSData freshCtx curSlot s11 s12 hfS (hSp11.mono (by omega)) hi).1, ht⟩
      · rw [bind_ok_iff] at hL; rcases hL with ⟨_, s12, hi, ht⟩
        exact ⟨s12, (kernel_requirePortfolioIm_spec fLData freshCtx curSlot s11 s12 hfL (hSp11.mono (by omega)) hi).1, ht⟩
    · exact ⟨s11, AccMemUnchanged.refl s11, hSk⟩
  rcases hOptIm with ⟨s12, hAcc11_12, hMode1⟩
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s13, hFrL, hMode1⟩
  rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, sBody, hFrS, hLog⟩
  have hLog := bind_loadU64_ok hLog
  have ⟨hMemLog, _⟩ := log64_spec _ _ _ _ _ sBody sOut hLog
  have ⟨hCapL12_13, hClL12_13, hZL12_13, hOthL12_13, hMkt12_13, hMemF12_13⟩ := freeLegIfEmpty_cap_helper hm hfL hIdxL hMFL hFrL
  have ⟨hCapS12_13, _, _, hLegS12_13⟩ := disj_pfl_preserves_all hfS hMemF12_13 (fun x hx hr => spansDisj_contra hLS hr hx)
    (hMkt12_13 MktOff.marketId (by decide)) (hMkt12_13 MktOff.kLong (by decide)) (hMkt12_13 MktOff.kShort (by decide))
  have ⟨hCapS13_B, hClS13_B, hZS13_B, hOthS13_B, hMkt13_B, hMemF13_B⟩ := freeLegIfEmpty_cap_helper hm hfS hIdxS hMFS hFrS
  have ⟨hCapL13_B, hClL13_B, _, hLegL13_B⟩ := disj_pfl_preserves_all hfL hMemF13_B (fun x hx hr => spansDisj_contra hLS hx hr)
    (hMkt13_B MktOff.marketId (by decide)) (hMkt13_B MktOff.kLong (by decide)) (hMkt13_B MktOff.kShort (by decide))
  -- Market field preservation s6 -> s8 -> s10 -> sBody
  have hMkt6_8 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.oiShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rawBasisShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlLong, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.adlShort, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s8.readU64 (mData + o) = s6.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 d5 d6 d7 =>
    hm.memEqOutside_readU64 hf' hM6_8 fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact spanValid_field_disj hm hf' (by decide) d5 hx h
      · exact spanValid_field_disj hm hf' (by decide) d6 hx h
      · exact spanValid_field_disj hm hf' (by decide) d7 hx h
      · exact not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h)) (hm.inSpan_sub hf' hx)
      · exact not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h)) (hm.inSpan_sub hf' hx)
  have hMkt0_10 : ∀ o : UInt64, o = MktOff.marketId ∨ o = MktOff.kLong ∨ o = MktOff.kShort ∨
      o = MktOff.markPrice ∨ o = MktOff.maxMoveBps ∨ o = MktOff.rewardAccrued →
      s10.readU64 (mData + o) = sClk.readU64 (mData + o) := fun o ho => by
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hMkt9_10 _ (by decide), hMkt89 _ (by decide), hMkt6_8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA26, hMkt12.1, hMkt01.1]
    · rw [hMkt9_10 _ (by decide), hMkt89 _ (by decide), hMkt6_8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA26, hMkt12.2.1, hMkt01.2.1]
    · rw [hMkt9_10 _ (by decide), hMkt89 _ (by decide), hMkt6_8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA26, hMkt12.2.2.1, hMkt01.2.2.1]
    · rw [hMkt9_10 _ (by decide), hMkt89 _ (by decide), hMkt6_8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA26, hMkt12.2.2.2.1, hMkt01.2.2.2.1]
    · rw [hMkt9_10 _ (by decide), hMkt89 _ (by decide), hMkt6_8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA26, hMkt12.2.2.2.2.2.1, hMkt01.2.2.2.2.2.1]
    · rw [hMkt9_10 _ (by decide), hMkt89 _ (by decide), hMkt6_8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA26, hMkt12.2.2.2.2.2.2, hMkt01.2.2.2.2.2.2]
  have hMkt0_B : ∀ o : UInt64, o = MktOff.marketId ∨ o = MktOff.kLong ∨ o = MktOff.kShort ∨ o = MktOff.rewardAccrued →
      sBody.readU64 (mData + o) = sClk.readU64 (mData + o) := fun o ho => by
    rcases ho with rfl | rfl | rfl | rfl
    · rw [hMkt13_B _ (by decide), hMkt12_13 _ (by decide), memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inl rfl)]
    · rw [hMkt13_B _ (by decide), hMkt12_13 _ (by decide), memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inr (Or.inl rfl))]
    · rw [hMkt13_B _ (by decide), hMkt12_13 _ (by decide), memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inr (Or.inr (Or.inl rfl)))]
    · rw [hMkt13_B _ (by decide), hMkt12_13 _ (by decide), memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  -- TotalCap s6 -> s8
  have hCapL6_8 : svmPflTotalCap fLData s8 = svmPflTotalCap fLData s6 :=
    memEqOutside_totalCap_eq hfL hM6_8
      (fun x hx hr => by
        have hxF := hfL.inSpan_sub (by decide) hx
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hIdxL) h (hHdrL.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h)))
      (fun x hx hr => by
        have hxF := hfL.inSpan_sub (by decide) hx
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hIdxL) h (hHdrL.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h)))
  have hCapS6_8 : svmPflTotalCap fSData s8 = svmPflTotalCap fSData s6 :=
    memEqOutside_totalCap_eq hfS hM6_8
      (fun x hx hr => by
        have hxF := hfS.inSpan_sub (by decide) hx
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h)) hxF
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hIdxS) h (hHdrS.inSpan_sub (by decide) hx))
      (fun x hx hr => by
        have hxF := hfS.inSpan_sub (by decide) hx
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h)) hxF
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hIdxS) h (hHdrS.inSpan_sub (by decide) hx))
  -- Other slots preserved sClk -> s12 (L) and s1 -> s13 (S)
  have hOthL6_8 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      s8.readU8 (lp + LegOff.active) = s6.readU8 (lp + LegOff.active) ∧
      s8.readU8 (lp + LegOff.side) = s6.readU8 (lp + LegOff.side) ∧
      s8.readU64 (lp + LegOff.marketId) = s6.readU64 (lp + LegOff.marketId) ∧
      s8.readU64 (lp + LegOff.rawBasis) = s6.readU64 (lp + LegOff.rawBasis) ∧
      s8.readU64 (lp + LegOff.entryK) = s6.readU64 (lp + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hfL hj hM6_8 fun x hx hr => by
      have hxF := hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfL hj hIdxL hne) h hx
      · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h))
  have hOthS6_8 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      s8.readU8 (lp + LegOff.active) = s6.readU8 (lp + LegOff.active) ∧
      s8.readU8 (lp + LegOff.side) = s6.readU8 (lp + LegOff.side) ∧
      s8.readU64 (lp + LegOff.marketId) = s6.readU64 (lp + LegOff.marketId) ∧
      s8.readU64 (lp + LegOff.rawBasis) = s6.readU64 (lp + LegOff.rawBasis) ∧
      s8.readU64 (lp + LegOff.entryK) = s6.readU64 (lp + LegOff.entryK) := fun j hj hne =>
    memEqOutside_leg_fields_eq hfS hj hM6_8 fun x hx hr => by
      have hxF := hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
      · exact spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h)) hxF
      · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfS hj hIdxS hne) h hx
  have hOthL0_12 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      let lp := Program.legPtrAt fLData j
      s12.readU8 (lp + LegOff.active) = sClk.readU8 (lp + LegOff.active) ∧
      s12.readU8 (lp + LegOff.side) = sClk.readU8 (lp + LegOff.side) ∧
      s12.readU64 (lp + LegOff.marketId) = sClk.readU64 (lp + LegOff.marketId) ∧
      s12.readU64 (lp + LegOff.rawBasis) = sClk.readU64 (lp + LegOff.rawBasis) ∧
      s12.readU64 (lp + LegOff.entryK) = sClk.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := hOthL01 j hj hne; have p2 := hLegL12 j hj; have p3 := accMem_preserves_leg_fields hfL hj hA26
    have p4 := hOthL6_8 j hj hne; have p5 := hLegL89 j hj; have p6 := hLegL9_10 j hj
    have p7 := hLegL10_11 j hj; have p8 := accMem_preserves_leg_fields hfL hj hAcc11_12
    exact ⟨by rw [p8.1, p7.1, p6.1, p5.1, p4.1, p3.1, p2.1, p1.1],
           by rw [p8.2.1, p7.2.1, p6.2.1, p5.2.1, p4.2.1, p3.2.1, p2.2.1, p1.2.1],
           by rw [p8.2.2.1, p7.2.2.1, p6.2.2.1, p5.2.2.1, p4.2.2.1, p3.2.2.1, p2.2.2.1, p1.2.2.1],
           by rw [p8.2.2.2.1, p7.2.2.2.1, p6.2.2.2.1, p5.2.2.2.1, p4.2.2.2.1, p3.2.2.2.1, p2.2.2.2.1, p1.2.2.2.1],
           by rw [p8.2.2.2.2, p7.2.2.2.2, p6.2.2.2.2, p5.2.2.2.2, p4.2.2.2.2, p3.2.2.2.2, p2.2.2.2.2, p1.2.2.2.2]⟩
  have hOthS1_13 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotS →
      let lp := Program.legPtrAt fSData j
      s13.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s13.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s13.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s13.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s13.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := hOthS12 j hj hne; have p2 := accMem_preserves_leg_fields hfS hj hA26
    have p3 := hOthS6_8 j hj hne; have p4 := hLegS89 j hj; have p5 := hLegS9_10 j hj
    have p6 := hLegS10_11 j hj; have p7 := accMem_preserves_leg_fields hfS hj hAcc11_12; have p8 := hLegS12_13 j hj
    exact ⟨by rw [p8.1, p7.1, p6.1, p5.1, p4.1, p3.1, p2.1, p1.1],
           by rw [p8.2.1, p7.2.1, p6.2.1, p5.2.1, p4.2.1, p3.2.1, p2.2.1, p1.2.1],
           by rw [p8.2.2.1, p7.2.2.1, p6.2.2.1, p5.2.2.1, p4.2.2.1, p3.2.2.1, p2.2.2.1, p1.2.2.1],
           by rw [p8.2.2.2.1, p7.2.2.2.1, p6.2.2.2.1, p5.2.2.2.1, p4.2.2.2.1, p3.2.2.2.1, p2.2.2.2.1, p1.2.2.2.1],
           by rw [p8.2.2.2.2, p7.2.2.2.2, p6.2.2.2.2, p5.2.2.2.2, p4.2.2.2.2, p3.2.2.2.2, p2.2.2.2.2, p1.2.2.2.2]⟩
  -- Slot L in s12 & Slot S in s13: clean AND svmLegLossAt = 0!
  have hM6_7j : memEqOutside s7h.mem s6.mem (MemStackOr (fun x => inSpan mData MktOff.size x)) := fun x hx => by
    rw [w6, mem_writeU64_outside_span s7g _ x _ (hNW_M MktOff.adlShort (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))),
        hADS x (fun h => hx (Or.inl h)),
        w5, mem_writeU64_outside_span s7e _ x _ (hNW_M MktOff.adlLong (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))),
        hADL x (fun h => hx (Or.inl h)),
        w4, mem_writeU64_outside_span s7c _ x _ (hNW_M MktOff.rawBasisShort (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))),
        w3, mem_writeU64_outside_span s7b _ x _ (hNW_M MktOff.rawBasisLong (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))),
        w2, mem_writeU64_outside_span s7a _ x _ (hNW_M MktOff.oiShort (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h))),
        w1, mem_writeU64_outside_span s6 _ x _ (hNW_M MktOff.oiLong (by decide)) (fun h => hx (Or.inr (hm.inSpan_sub (by decide) h)))]
  have hLegL6_7h := memEqOutside_leg_fields_eq hfL hIdxL hM6_7j fun x hx hr =>
    spansDisj_contra hMFL hr (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL hx))
  have hLegS6_7h := memEqOutside_leg_fields_eq hfS hIdxS hM6_7j fun x hx hr =>
    spansDisj_contra hMFS hr (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS hx))
  have hLegL8a_8 := memEqOutside_leg_fields_eq hfL hIdxL (memEqOutside_weaken hM8b (fun _ h => Or.inr h)) fun x hx hr =>
    hr.elim (fun h => spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL hx)))
      (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL hx))
        (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS h)))
  have hLegS7j_8a := memEqOutside_leg_fields_eq hfS hIdxS (memEqOutside_weaken hM8a (fun _ h => Or.inr h)) fun x hx hr =>
    hr.elim (fun h => spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS hx)))
      (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL h))
        (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS hx)))
  have hRL7j : s7j.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) = s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL := by
    have h1 : s7j.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) = s7i.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) := by
      rw [w8]
      exact readU64_eq_of_memEqRange (hLpL.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        mem_writeU64_outside_span s7i _ x _ (hLpS.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL (hLpL.inSpan_sub (by decide) hx)))
            (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS (hLpS.inSpan_sub (by decide) h))))
    rw [h1, w7, SvmState.readU64_writeU64_same]
  have hRS7j : s7j.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) = s2.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS := by
    rw [w8, SvmState.readU64_writeU64_same]
  have hSideL7j : s7j.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_LONG := by
    have hIn1 : inSpan (Program.legPtrAt fLData slotL + LegOff.side) 1 (Program.legPtrAt fLData slotL + LegOff.side) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    have h1 : s7j.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = s7i.readU8 (Program.legPtrAt fLData slotL + LegOff.side) := by
      rw [w8]
      exact mem_writeU64_outside_span s7i _ _ _ (hLpS.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL (hLpL.inSpan_sub (by decide) hIn1)))
          (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS (hLpS.inSpan_sub (by decide) h))))
    have h2 : s7i.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = s7h.readU8 (Program.legPtrAt fLData slotL + LegOff.side) := by
      rw [w7]
      exact mem_writeU64_outside_span s7h _ _ _ (hLpL.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
        (spanValid_field_disj hLpL (by decide) (by decide) (by decide) hIn1)
    rw [h1, h2]
    exact hLegL6_7h.2.1.trans ((accMem_preserves_leg_fields hfL hIdxL hA26).2.1.trans ((hLegL12 slotL hIdxL).2.1.trans (hSL01.trans hSideL0)))
  have hEKL7j : s7j.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = sClk.readU64 (mData + MktOff.kLong) := by
    have h1 : s7j.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = s7i.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) := by
      rw [w8]
      exact readU64_eq_of_memEqRange (hLpL.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        mem_writeU64_outside_span s7i _ x _ (hLpS.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL (hLpL.inSpan_sub (by decide) hx)))
            (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS (hLpS.inSpan_sub (by decide) h))))
    have h2 : s7i.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) = s7h.readU64 (Program.legPtrAt fLData slotL + LegOff.entryK) := by
      rw [w7]
      exact readU64_eq_of_memEqRange (hLpL.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        mem_writeU64_outside_span s7h _ x _ (hLpL.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          (spanValid_field_disj hLpL (by decide) (by decide) (by decide) hx)
    rw [h1, h2]
    have hEK1 := hEKL01 (by rw [hSideL0]; decide) hRLegLPos0
    rw [hSideL0] at hEK1; simp only [beq_self_eq_true, ↓reduceIte] at hEK1
    exact hLegL6_7h.2.2.2.2.trans ((accMem_preserves_leg_fields hfL hIdxL hA26).2.2.2.2.trans ((hLegL12 slotL hIdxL).2.2.2.2.trans hEK1))
  have hSideS7j : s7j.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_SHORT := by
    have hIn1 : inSpan (Program.legPtrAt fSData slotS + LegOff.side) 1 (Program.legPtrAt fSData slotS + LegOff.side) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    have h1 : s7j.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = s7i.readU8 (Program.legPtrAt fSData slotS + LegOff.side) := by
      rw [w8]
      exact mem_writeU64_outside_span s7i _ _ _ (hLpS.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
        (spanValid_field_disj hLpS (by decide) (by decide) (by decide) hIn1)
    have h2 : s7i.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = s7h.readU8 (Program.legPtrAt fSData slotS + LegOff.side) := by
      rw [w7]
      exact mem_writeU64_outside_span s7h _ _ _ (hLpL.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL (hLpL.inSpan_sub (by decide) h)))
          (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS (hLpS.inSpan_sub (by decide) hIn1))))
    rw [h1, h2]
    exact hLegS6_7h.2.1.trans ((accMem_preserves_leg_fields hfS hIdxS hA26).2.1.trans (hSS12.trans (hSideS1.trans hSideS0)))
  have hEKS7j : s7j.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) = s1.readU64 (mData + MktOff.kShort) := by
    have h1 : s7j.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) = s7i.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) := by
      rw [w8]
      exact readU64_eq_of_memEqRange (hLpS.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        mem_writeU64_outside_span s7i _ x _ (hLpS.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          (spanValid_field_disj hLpS (by decide) (by decide) (by decide) hx)
    have h2 : s7i.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) = s7h.readU64 (Program.legPtrAt fSData slotS + LegOff.entryK) := by
      rw [w7]
      exact readU64_eq_of_memEqRange (hLpS.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        mem_writeU64_outside_span s7h _ x _ (hLpL.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxL (hLpL.inSpan_sub (by decide) h)))
            (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxS (hLpS.inSpan_sub (by decide) hx))))
    rw [h1, h2]
    have hEK2 := hEKS12 (by rw [hSideS1, hSideS0]; decide) hRLegSPos1
    have hSNeL : (SIDE_SHORT == SIDE_LONG) = false := by decide
    rw [hSideS1, hSideS0, hSNeL] at hEK2; simp only [Bool.false_eq_true, ↓reduceIte] at hEK2
    exact hLegS6_7h.2.2.2.2.trans ((accMem_preserves_leg_fields hfS hIdxS hA26).2.2.2.2.trans hEK2)
  have hSlotLClean12 : s12.readU8 (Program.legPtrAt fLData slotL + LegOff.active) ≠ 0 →
      s12.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) = 0 →
      s12.readU8 (Program.legPtrAt fLData slotL + LegOff.side) = SIDE_FLAT := fun _ hR0 => by
    have hREq := (accMem_preserves_leg_fields hfL hIdxL hAcc11_12).2.2.2.1.trans
      ((hLegL10_11 slotL hIdxL).2.2.2.1.trans ((hLegL9_10 slotL hIdxL).2.2.2.1.trans
        ((hLegL89 slotL hIdxL).2.2.2.1.trans (hLegL8a_8.2.2.2.1.trans (hRL8a.trans hRL7j)))))
    have hSEq := (accMem_preserves_leg_fields hfL hIdxL hAcc11_12).2.1.trans
      ((hLegL10_11 slotL hIdxL).2.1.trans ((hLegL9_10 slotL hIdxL).2.1.trans
        ((hLegL89 slotL hIdxL).2.1.trans hLegL8a_8.2.1)))
    rw [hSEq]; exact hClrL (beq_iff_eq.mpr (by rw [← hREq]; exact hR0))
  have hSlotSClean13 : s13.readU8 (Program.legPtrAt fSData slotS + LegOff.active) ≠ 0 →
      s13.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) = 0 →
      s13.readU8 (Program.legPtrAt fSData slotS + LegOff.side) = SIDE_FLAT := fun _ hR0 => by
    have hREq := (hLegS12_13 slotS hIdxS).2.2.2.1.trans ((accMem_preserves_leg_fields hfS hIdxS hAcc11_12).2.2.2.1.trans
      ((hLegS10_11 slotS hIdxS).2.2.2.1.trans ((hLegS9_10 slotS hIdxS).2.2.2.1.trans
        ((hLegS89 slotS hIdxS).2.2.2.1.trans (hRS8b.trans (hLegS7j_8a.2.2.2.1.trans hRS7j))))))
    have hSEq := (hLegS12_13 slotS hIdxS).2.1.trans ((accMem_preserves_leg_fields hfS hIdxS hAcc11_12).2.1.trans
      ((hLegS10_11 slotS hIdxS).2.1.trans ((hLegS9_10 slotS hIdxS).2.1.trans (hLegS89 slotS hIdxS).2.1)))
    rw [hSEq]; exact hClrS (beq_iff_eq.mpr (by rw [← hREq]; exact hR0))
  have hLossLZero12 : svmLegLossAt mData fLData slotL s12 = 0 := by
    have hSEq := (accMem_preserves_leg_fields hfL hIdxL hAcc11_12).2.1.trans
      ((hLegL10_11 slotL hIdxL).2.1.trans ((hLegL9_10 slotL hIdxL).2.1.trans
        ((hLegL89 slotL hIdxL).2.1.trans hLegL8a_8.2.1)))
    have hEEq := (accMem_preserves_leg_fields hfL hIdxL hAcc11_12).2.2.2.2.trans
      ((hLegL10_11 slotL hIdxL).2.2.2.2.trans ((hLegL9_10 slotL hIdxL).2.2.2.2.trans
        ((hLegL89 slotL hIdxL).2.2.2.2.trans (hLegL8a_8.2.2.2.2.trans (hEKL8a.trans hEKL7j)))))
    by_cases hC : (s2.readU64 (Program.legPtrAt fLData slotL + LegOff.rawBasis) - redL == 0) = true
    · exact svmLegLossAt_zero_of_side_flat (hSEq.trans (hClrL hC))
    · apply svmLegLossAt_zero_of_entryK_eq
      rw [hSEq, hEEq, hNoClrL hC, hSideL7j]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inr (Or.inl rfl))]
  have hLossSZero13 : svmLegLossAt mData fSData slotS s13 = 0 := by
    have hSEq := (hLegS12_13 slotS hIdxS).2.1.trans ((accMem_preserves_leg_fields hfS hIdxS hAcc11_12).2.1.trans
      ((hLegS10_11 slotS hIdxS).2.1.trans ((hLegS9_10 slotS hIdxS).2.1.trans (hLegS89 slotS hIdxS).2.1)))
    have hEEq := (hLegS12_13 slotS hIdxS).2.2.2.2.trans ((accMem_preserves_leg_fields hfS hIdxS hAcc11_12).2.2.2.2.trans
      ((hLegS10_11 slotS hIdxS).2.2.2.2.trans ((hLegS9_10 slotS hIdxS).2.2.2.2.trans
        ((hLegS89 slotS hIdxS).2.2.2.2.trans (hEKS8b.trans (hLegS7j_8a.2.2.2.2.trans hEKS7j))))))
    by_cases hC : (s2.readU64 (Program.legPtrAt fSData slotS + LegOff.rawBasis) - redS == 0) = true
    · exact svmLegLossAt_zero_of_side_flat (hSEq.trans (hClrS hC))
    · apply svmLegLossAt_zero_of_entryK_eq
      have hSNeL : (SIDE_SHORT == SIDE_LONG) = false := by decide
      rw [hSEq, hEEq, hNoClrS hC, hLegS7j_8a.2.1, hSideS7j, hSNeL]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hMkt12_13 _ (by decide), memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide),
          hMkt0_10 _ (Or.inr (Or.inr (Or.inl rfl))), hMkt01.2.2.1]
  have hCapL_tot : svmPflTotalCap fLData sClk ≤ svmPflTotalCap fLData sBody + lossL + 0 + spL := by
    have h1 := (accMem_preserves_totalCap hfL hAcc11_12).symm.trans (hCapL12_13.symm.trans hCapL13_B.symm)
    have h2 : svmPflTotalCap fLData s10 = svmPflTotalCap fLData s1 :=
      hCapL9_10.trans (hCapL89.trans (hCapL6_8.trans ((accMem_preserves_totalCap hfL hA26).trans hCapL12)))
    have hSpL' : svmPflTotalCap fLData s11 + spL = svmPflTotalCap fLData s10 + spS := by
      unfold svmPflTotalCap; rw [hLockL10_11]; omega
    omega
  have hCapS_tot : svmPflTotalCap fSData sClk ≤ svmPflTotalCap fSData sBody + lossS + 0 + spS := by
    have h1 := (accMem_preserves_totalCap hfS hAcc11_12).symm.trans (hCapS12_13.symm.trans hCapS13_B.symm)
    have h2 : svmPflTotalCap fSData s10 = svmPflTotalCap fSData s2 :=
      hCapS9_10.trans (hCapS89.trans (hCapS6_8.trans (accMem_preserves_totalCap hfS hA26)))
    have hSpS' : svmPflTotalCap fSData s11 + spS = svmPflTotalCap fSData s10 + spL := by
      unfold svmPflTotalCap; rw [hLockS10_11]; omega
    omega
  refine ⟨sBody, hMemLog, hQtyPos, Or.inr (Or.inl rfl), fun hCond hNe => ?_, fun hCl => ?_, fun hCl => ?_,
    lossL, lossS, 0, 0, spL, spS, Nat.zero_le _, Nat.zero_le _,
    by rw [hMkt0_B MktOff.rewardAccrued (Or.inr (Or.inr (Or.inr rfl)))]; omega, ?_,
    hCapL_tot, hCapS_tot, fun _ => hLossLLe, fun _ => hLossSLe, fun _ => ?_, fun _ => ?_⟩
  · have hA0 : allowWideClose = 0 := by
      rcases hCond with (h | h | h) | ⟨_, h0⟩
      · cases h
      · cases h
      · cases h
      · exact h0
    have hNeU : execPrice ≠ 0 := fun h => hNe (by rw [h]; rfl)
    have hC := hClamp (beq_iff_eq.mpr hA0) hNeU
    rw [hMkt0_10 MktOff.markPrice (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        hMkt0_10 MktOff.maxMoveBps (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))] at hC
    exact hC
  · exact hClL13_B (hClL12_13 (svmPflLegsClean_of_single_slot hCl
      (fun j hj hne => by have p := hOthL0_12 j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩) hSlotLClean12))
  · exact hClS13_B (svmPflLegsClean_of_single_slot (by
      intro i hi hA hR; have p := hLegS01 i hi
      rw [p.2.1]; exact hCl i hi (by rw [← p.1]; exact hA) (by rw [← p.2.2.2.1]; exact hR))
      (fun j hj hne => by have p := hOthS1_13 j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩) hSlotSClean13)
  · unfold maxTradeSpreadNat; simp only [show ((1 : UInt8) = 4) = False by decide, ↓reduceIte, Nat.add_zero]
    rw [hMkt0_10 MktOff.markPrice (Or.inr (Or.inr (Or.inr (Or.inl rfl))))] at hSpLe; omega
  · have hSum12 : lossL + svmPflMktLossSum mData fLData s12 = svmPflMktLossSum mData fLData sClk :=
      svmPflMktLossSum_single_slot_zero hIdxL (fun j hj hne => by
        have p := hOthL0_12 j hj hne
        exact svmLegLossAt_eq_of_fields
          (by rw [memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inl rfl)])
          (by rw [memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inr (Or.inl rfl))])
          (by rw [memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inr (Or.inr (Or.inl rfl)))])
          p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hLossLZero12
    have hSum12_13 : svmPflMktLossSum mData fLData s13 = svmPflMktLossSum mData fLData s12 :=
      svmPflMktLossSum_eq_of_slots fun j hj => by
        by_cases hEq : j = slotL
        · subst hEq; rw [hZL12_13 hLossLZero12, hLossLZero12]
        · have p := hOthL12_13 j hj hEq
          exact svmLegLossAt_eq_of_fields (hMkt12_13 _ (by decide)) (hMkt12_13 _ (by decide)) (hMkt12_13 _ (by decide))
            p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    have hSum13_B : svmPflMktLossSum mData fLData sBody = svmPflMktLossSum mData fLData s13 :=
      svmPflMktLossSum_eq_of_slots fun j hj => by
        have p := hLegL13_B j hj
        exact svmLegLossAt_eq_of_fields (hMkt13_B _ (by decide)) (hMkt13_B _ (by decide)) (hMkt13_B _ (by decide))
          p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    omega
  · have hSum13 : lossS + svmPflMktLossSum mData fSData s13 = svmPflMktLossSum mData fSData s1 :=
      svmPflMktLossSum_single_slot_zero hIdxS (fun j hj hne => by
        have p := hOthS1_13 j hj hne
        exact svmLegLossAt_eq_of_fields
          (by rw [hMkt12_13 _ (by decide), memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inl rfl), hMkt01.1])
          (by rw [hMkt12_13 _ (by decide), memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inr (Or.inl rfl)), hMkt01.2.1])
          (by rw [hMkt12_13 _ (by decide), memEqOutside_acc_readU64_eq hm (by decide) hAcc11_12, hMkt10_11 _ (by decide), hMkt0_10 _ (Or.inr (Or.inr (Or.inl rfl))), hMkt01.2.2.1])
          p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hLossSZero13
    have hSum13_B : svmPflMktLossSum mData fSData sBody = svmPflMktLossSum mData fSData s13 :=
      svmPflMktLossSum_eq_of_slots fun j hj => by
        by_cases hEq : j = slotS
        · subst hEq; rw [hZS13_B hLossSZero13, hLossSZero13]
        · have p := hOthS13_B j hj hEq
          exact svmLegLossAt_eq_of_fields (hMkt13_B _ (by decide)) (hMkt13_B _ (by decide)) (hMkt13_B _ (by decide))
            p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    omega

/-- Helper: Mode 2/3 optional buyer fee deduction + `creditTradeFee` + `updatePremiumEwma`. -/
private theorem tradeCore_mode23_fee_helper
    {dData mData fLData fSData qty execPrice markP oiSide fee : UInt64} {s9 sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp9 : StackRoom s9 480)
    (hStep : (if fee > 0 then do
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
        let __r ← Program.updatePremiumEwma mData qty execPrice markP oiSide fee
        jp __r
      else jp ()) s9 = .ok () sOut) :
    ∃ s10, StackRoom s10 456 ∧
      svmPflTotalCap fLData s10 = svmPflTotalCap fLData s9 ∧
      svmPflTotalCap fSData s10 + fee.toNat = svmPflTotalCap fSData s9 ∧
      (s10.readU64 (mData + MktOff.rewardAccrued)).toNat = (s9.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
        ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.premiumEwma, size := 8 } = true →
        s10.readU64 (mData + o) = s9.readU64 (mData + o)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fLData j
        s10.readU8 (lp + LegOff.active) = s9.readU8 (lp + LegOff.active) ∧
        s10.readU8 (lp + LegOff.side) = s9.readU8 (lp + LegOff.side) ∧
        s10.readU64 (lp + LegOff.marketId) = s9.readU64 (lp + LegOff.marketId) ∧
        s10.readU64 (lp + LegOff.rawBasis) = s9.readU64 (lp + LegOff.rawBasis) ∧
        s10.readU64 (lp + LegOff.entryK) = s9.readU64 (lp + LegOff.entryK)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fSData j
        s10.readU8 (lp + LegOff.active) = s9.readU8 (lp + LegOff.active) ∧
        s10.readU8 (lp + LegOff.side) = s9.readU8 (lp + LegOff.side) ∧
        s10.readU64 (lp + LegOff.marketId) = s9.readU64 (lp + LegOff.marketId) ∧
        s10.readU64 (lp + LegOff.rawBasis) = s9.readU64 (lp + LegOff.rawBasis) ∧
        s10.readU64 (lp + LegOff.entryK) = s9.readU64 (lp + LegOff.entryK)) ∧
      jp () s10 = .ok () sOut := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_S := fun o hf' => (hfS.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  by_cases hFPos : fee > 0
  · simp only [hFPos, ↓reduceIte] at hStep
    have hStep := bind_loadU64_ok hStep
    have ⟨hReqF, hStep⟩ := bind_require_ok hStep
    have hCSGe : fee.toNat ≤ (s9.readU64 (fSData + PflOff.capital)).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReqF)
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sa, hStS, hStep⟩; rw [storeU64_ok_iff] at hStS
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sb, hCred, hStep⟩
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, s10, hEwma, hTail⟩
    have ⟨hMCr, hSpCr, _, _, _, _, hRewCr, _⟩ := kernel_creditTradeFee_spec dData mData fee sa sb hd hm hDM hCred
    have hSpB : StackRoom sb 480 := by unfold StackRoom at hSp9 ⊢; rw [hSpCr, hStS]; exact hSp9
    have ⟨hMEw, hStEw⟩ := kernel_updatePremiumEwma_spec mData qty execPrice markP oiSide fee sb s10 hm (hSpB.mono (by omega)) hEwma
    have hM9_10 : memEqOutside s10.mem s9.mem (MemStackOr (fun x =>
        inSpan (fSData + PflOff.capital) 8 x ∨ CreditTradeFeeFootprint dData mData x ∨ inSpan (mData + MktOff.premiumEwma) 8 x)) := fun x hx => by
      rw [hMEw x (fun h => hx (h.elim Or.inl (fun h2 => Or.inr (Or.inr (Or.inr h2))))),
          hMCr x (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
          hStS, mem_writeU64_outside_span s9 _ x _ (hNW_S PflOff.capital (by decide)) (fun h => hx (Or.inr (Or.inl h)))]
    have hCS10 : s10.readU64 (fSData + PflOff.capital) = s9.readU64 (fSData + PflOff.capital) - fee := by
      rw [hfS.memEqOutside_readU64 (by decide) hMEw (fun x hx hr => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) hx) (hm.inSpan_sub (by decide) hr)),
          DoStep.readU64_eq_of_mem_eq_outside (hNW_S PflOff.capital (by decide)) hMCr (fun x hx hr => by
            rcases hr with h | h | h
            · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
            · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
            · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)),
          hStS, SvmState.readU64_writeU64_same]
    have hLS10 : s10.readU64 (fSData + PflOff.totalLockedMm) = s9.readU64 (fSData + PflOff.totalLockedMm) :=
      hfS.memEqOutside_readU64 (by decide) hM9_10 fun x hx hr => by
        rcases hr with h | (h | h | h) | h
        · exact spanValid_field_disj hfS (by decide) (by decide) (by decide) hx h
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx)
    have hRew10 : (s10.readU64 (mData + MktOff.rewardAccrued)).toNat = (s9.readU64 (mData + MktOff.rewardAccrued)).toNat + fee.toNat := by
      have hEqEw : s10.readU64 (mData + MktOff.rewardAccrued) = sb.readU64 (mData + MktOff.rewardAccrued) :=
        hm.memEqOutside_readU64 (by decide) hMEw (fun x hx hr => spanValid_field_disj hm (by decide) (by decide) (by decide) hx hr)
      have hEqSa : sa.readU64 (mData + MktOff.rewardAccrued) = s9.readU64 (mData + MktOff.rewardAccrued) := by
        rw [hStS]
        exact readU64_eq_of_memEqRange (hNW_M MktOff.rewardAccrued (by decide)) fun x hx =>
          mem_writeU64_outside_span s9 _ x _ (hNW_S PflOff.capital (by decide))
            (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub (by decide) hx))
      rw [hEqEw, hRewCr, hEqSa]
    refine ⟨s10, hStEw.room_after (need := 456) hSpB,
      memEqOutside_totalCap_eq hfL hM9_10
        (fun x hx hr => by
          have hxF := hfL.inSpan_sub (by decide) hx
          rcases hr with h | (h | h | h) | h
          · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) h)
          · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
          · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
          · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
          · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF)
        (fun x hx hr => by
          have hxF := hfL.inSpan_sub (by decide) hx
          rcases hr with h | (h | h | h) | h
          · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) h)
          · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
          · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
          · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
          · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF),
      by unfold svmPflTotalCap; rw [hCS10, hLS10, u64_sub_toNat_noWrap hCSGe]; omega,
      hRew10,
      fun o hf' d1 d2 => hm.memEqOutside_readU64 hf' hM9_10 fun x hx hr => by
        rcases hr with h | (h | h | h) | h
        · exact not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx)
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
        · exact spanValid_field_disj hm hf' (by decide) d1 hx h
        · exact spanValid_field_disj hm hf' (by decide) d2 hx h,
      fun j hj => memEqOutside_leg_fields_eq hfL hj hM9_10 fun x hx hr => by
        have hxF := hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)
        rcases hr with h | (h | h | h) | h
        · exact spansDisj_contra hLS hxF (hfS.inSpan_sub (by decide) h)
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hDFL (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) hxF,
      fun j hj => memEqOutside_leg_fields_eq hfS hj hM9_10 fun x hx hr => by
        have hxF := hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)
        rcases hr with h | (h | h | h) | h
        · exact not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h)
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hDFS (hd.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF
        · exact spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) hxF,
      hTail⟩
  · simp only [hFPos, ↓reduceIte] at hStep
    have hF0 : fee.toNat = 0 := by
      have hGe : ¬ (0 < fee.toNat) := fun h => hFPos (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    exact ⟨s9, hSp9.mono (by omega), rfl, by omega, by omega,
      fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, hStep⟩

/-- Helper: Mode 2/3 `syncLegMargins S + requirePortfolioIm S + optional requirePortfolioIm L` (`s11 → s14`). -/
private theorem tradeCore_mode23_syncIm_helper
    {mData fLData fSData slotBuy freshCtx curSlot execPrice markP : UInt64} {mode : UInt8}
    {s11 sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxBuy : slotBuy.toNat < 8)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp11 : StackRoom s11 456)
    (hStep : (do
        Program.syncLegMargins mData fSData slotBuy curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
        if (execPrice != 0 && execPrice != markP) = true then
          if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then do
            let __r ← Program.requirePortfolioIm fLData freshCtx curSlot
            jp __r
          else jp ()
        else jp ()) s11 = .ok () sOut) :
    ∃ s14, svmPflTotalCap fLData s14 = svmPflTotalCap fLData s11 ∧
      svmPflTotalCap fSData s14 = svmPflTotalCap fSData s11 ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s14.readU64 (mData + o) = s11.readU64 (mData + o)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fLData j
        s14.readU8 (lp + LegOff.active) = s11.readU8 (lp + LegOff.active) ∧
        s14.readU8 (lp + LegOff.side) = s11.readU8 (lp + LegOff.side) ∧
        s14.readU64 (lp + LegOff.marketId) = s11.readU64 (lp + LegOff.marketId) ∧
        s14.readU64 (lp + LegOff.rawBasis) = s11.readU64 (lp + LegOff.rawBasis) ∧
        s14.readU64 (lp + LegOff.entryK) = s11.readU64 (lp + LegOff.entryK)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fSData j
        s14.readU8 (lp + LegOff.active) = s11.readU8 (lp + LegOff.active) ∧
        s14.readU8 (lp + LegOff.side) = s11.readU8 (lp + LegOff.side) ∧
        s14.readU64 (lp + LegOff.marketId) = s11.readU64 (lp + LegOff.marketId) ∧
        s14.readU64 (lp + LegOff.rawBasis) = s11.readU64 (lp + LegOff.rawBasis) ∧
        s14.readU64 (lp + LegOff.entryK) = s11.readU64 (lp + LegOff.entryK)) ∧
      jp () s14 = .ok () sOut := by
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s12, hSyS, hStep⟩
  have ⟨hCapS11_12, hLegS11_12, hMkt11_12, hMemF11_12, hSt11_12⟩ :=
    syncLegMargins_cap_helper hm hfS hIdxBuy hMFS (hSp11.mono (by omega)) hSyS
  have ⟨hCapL11_12, _, _, hLegL11_12⟩ := disj_pfl_preserves_all hfL hMemF11_12 (fun x hx hr => spansDisj_contra hLS hx hr)
    (hMkt11_12 MktOff.marketId (by decide)) (hMkt11_12 MktOff.kLong (by decide)) (hMkt11_12 MktOff.kShort (by decide))
  have hSp12 : StackRoom s12 416 := hSt11_12.room_after (need := 416) hSp11
  rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, s13, hImS, hStep⟩
  have ⟨hAcc12_13, hSt12_13, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s12 s13 hfS (hSp12.mono (by omega)) hImS
  have hSp13 : StackRoom s13 224 := hSt12_13.room_after (need := 224) hSp12
  have hOptImL : ∃ s14, AccMemUnchanged s13 s14 ∧ jp () s14 = .ok () sOut := by
    rcases ite_sol_cases hStep with h1 | h0
    · rcases ite_sol_cases h1 with hI | h0'
      · rw [bind_ok_iff] at hI; rcases hI with ⟨⟨⟩, s14, hi, ht⟩
        exact ⟨s14, (kernel_requirePortfolioIm_spec fLData freshCtx curSlot s13 s14 hfL (hSp13.mono (by omega)) hi).1, ht⟩
      · exact ⟨s13, AccMemUnchanged.refl s13, h0'⟩
    · exact ⟨s13, AccMemUnchanged.refl s13, h0⟩
  rcases hOptImL with ⟨s14, hAcc13_14, hRest⟩
  have hAcc12_14 : AccMemUnchanged s12 s14 := hAcc12_13.trans hAcc13_14
  refine ⟨s14,
    (accMem_preserves_totalCap hfL hAcc12_14).trans hCapL11_12,
    (accMem_preserves_totalCap hfS hAcc12_14).trans hCapS11_12,
    fun o hf' => (memEqOutside_acc_readU64_eq hm hf' hAcc12_14).trans (hMkt11_12 o hf'),
    fun j hj => by
      have p1 := hLegL11_12 j hj; have p2 := accMem_preserves_leg_fields hfL hj hAcc12_14
      exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.1.trans p1.2.2.1, p2.2.2.2.1.trans p1.2.2.2.1, p2.2.2.2.2.trans p1.2.2.2.2⟩,
    fun j hj => by
      have p1 := hLegS11_12 j hj; have p2 := accMem_preserves_leg_fields hfS hj hAcc12_14
      exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.1.trans p1.2.2.1, p2.2.2.2.1.trans p1.2.2.2.1, p2.2.2.2.2.trans p1.2.2.2.2⟩,
    hRest⟩

/-- Helper: peel optional `checkOracleFresh` without duplicating the continuation `do` block. -/
private theorem tradeCore_optFresh_helper
    {mData curSlot : UInt64} {cond : Bool} {s sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hStep : (if cond = true then Program.checkOracleFresh mData curSlot >>= jp else jp ()) s = .ok () sOut) :
    jp () s = .ok () sOut := by
  rcases ite_sol_cases hStep with hA | hW
  · rcases bind_pureM_ok (checkOracleFresh_pure mData curSlot) hA with ⟨⟨⟩, _, ht⟩; exact ht
  · exact hW

/-- Helper: Mode 2/3 optional flat-leg clear (`if newRaw == 0 then side := FLAT; activeLegs -= 1`). -/
private theorem tradeCore_optClr_helper
    {mData fX slotX : UInt64} {cond : Bool} {st sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hm : MktPtrValid mData) (hfX : PflPtrValid fX) (hIdxX : slotX.toNat < 8)
    (hMFX : spansDisjoint mData MktOff.size fX PflOff.size)
    (hStep : (if cond = true then do
        storeU8 (Program.legPtrAt fX slotX) LegOff.side SIDE_FLAT
        let __r ← Program.subU64At mData MktOff.activeLegs 1
        jp __r
      else jp ()) st = .ok () sOut) :
    ∃ st1, memEqOutside st1.mem st.mem (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (Program.legPtrAt fX slotX) PflOff.legStride x) ∧
      st1.stackSp = st.stackSp ∧
      (cond = true → st1.readU8 (Program.legPtrAt fX slotX + LegOff.side) = SIDE_FLAT) ∧
      (cond ≠ true → st1 = st) ∧
      st1.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) = st.readU64 (Program.legPtrAt fX slotX + LegOff.rawBasis) ∧
      st1.readU64 (Program.legPtrAt fX slotX + LegOff.entryK) = st.readU64 (Program.legPtrAt fX slotX + LegOff.entryK) ∧
      jp () st1 = .ok () sOut := by
  by_cases hC : cond = true
  · simp only [hC, ↓reduceIte] at hStep
    have hLpX := legPtrAt_spanValid hfX hIdxX
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sa, wa, hStep⟩; rw [storeU8_ok_iff] at wa
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, sb, hSubA, hRest⟩
    have ⟨hMA, hSpA, _⟩ := subU64At_step hm (by decide) hSubA
    have hDisjMLp : ∀ x, inSpan (Program.legPtrAt fX slotX) PflOff.legStride x → ¬ inSpan (mData + MktOff.activeLegs) 8 x := fun x hx hA =>
      not_inSpan_of_spansDisjoint hMFX (hfX.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfX hIdxX hx)) (hm.inSpan_sub (by decide) hA)
    have hIn1 : inSpan (Program.legPtrAt fX slotX + LegOff.side) 1 (Program.legPtrAt fX slotX + LegOff.side) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    refine ⟨sb, fun x hx => ?_, by rw [hSpA, wa]; rfl, fun _ => ?_, fun h => absurd hC h, ?_, ?_, hRest⟩
    · rw [hMA x (fun h => hx (Or.inl h)), wa, mem_writeU8_outside st _ x _ (fun h => hx (Or.inr (hLpX.inSpan_sub (by decide) h)))]
    · rw [DoStep.readU8_eq_of_mem_eq_outside hMA (hDisjMLp _ (hLpX.inSpan_sub (by decide) hIn1)), wa]
      exact mem_writeU8_same st _ _
    · rw [DoStep.readU64_eq_of_mem_eq_outside (hLpX.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 hMA
            (fun x hx => hDisjMLp x (hLpX.inSpan_sub (by decide) hx)), wa]
      exact readU64_eq_of_memEqRange (hLpX.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        mem_writeU8_outside st _ x _ (spanValid_field_disj hLpX (by decide) (by decide) (by decide) hx)
    · rw [DoStep.readU64_eq_of_mem_eq_outside (hLpX.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 hMA
            (fun x hx => hDisjMLp x (hLpX.inSpan_sub (by decide) hx)), wa]
      exact readU64_eq_of_memEqRange (hLpX.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        mem_writeU8_outside st _ x _ (spanValid_field_disj hLpX (by decide) (by decide) (by decide) hx)
  · simp only [hC] at hStep
    exact ⟨st, memEqOutside_refl _ _, rfl, fun h => absurd h hC, fun _ => rfl, rfl, rfl, hStep⟩

/-- Helper: Mode 2/3 directional `applyExecSpread` (`s7 → s8`). -/
private theorem tradeCore_mode23_spread_helper
    {mData fLData fSData qty execPrice : UInt64} {mode : UInt8} {s7 sOut : SvmState} {jp : PUnit → SolanaM Unit}
    (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp7 : StackRoom s7 512)
    (hStep : (if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice >>= jp
       else Program.applyExecSpread mData fLData fSData qty execPrice >>= jp) s7 = .ok () sOut) :
    ∃ s8, StackRoom s8 496 ∧
      (execPrice ≠ 0 → natAbsDiff execPrice.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat ≤
        mulDivNat (s7.readU64 (mData + MktOff.markPrice)).toNat (s7.readU64 (mData + MktOff.maxMoveBps)).toNat BPS_DEN.toNat) ∧
      (∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s8.readU64 (mData + o) = s7.readU64 (mData + o)) ∧
      s8.readU64 (fLData + PflOff.totalLockedMm) = s7.readU64 (fLData + PflOff.totalLockedMm) ∧
      s8.readU64 (fSData + PflOff.totalLockedMm) = s7.readU64 (fSData + PflOff.totalLockedMm) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fLData j
        s8.readU8 (lp + LegOff.active) = s7.readU8 (lp + LegOff.active) ∧
        s8.readU8 (lp + LegOff.side) = s7.readU8 (lp + LegOff.side) ∧
        s8.readU64 (lp + LegOff.marketId) = s7.readU64 (lp + LegOff.marketId) ∧
        s8.readU64 (lp + LegOff.rawBasis) = s7.readU64 (lp + LegOff.rawBasis) ∧
        s8.readU64 (lp + LegOff.entryK) = s7.readU64 (lp + LegOff.entryK)) ∧
      (∀ j : UInt64, j.toNat < 8 →
        let lp := Program.legPtrAt fSData j
        s8.readU8 (lp + LegOff.active) = s7.readU8 (lp + LegOff.active) ∧
        s8.readU8 (lp + LegOff.side) = s7.readU8 (lp + LegOff.side) ∧
        s8.readU64 (lp + LegOff.marketId) = s7.readU64 (lp + LegOff.marketId) ∧
        s8.readU64 (lp + LegOff.rawBasis) = s7.readU64 (lp + LegOff.rawBasis) ∧
        s8.readU64 (lp + LegOff.entryK) = s7.readU64 (lp + LegOff.entryK)) ∧
      (∃ spL spS : Nat,
        spL + spS ≤ (if execPrice.toNat = 0 ∨ execPrice.toNat = (s7.readU64 (mData + MktOff.markPrice)).toNat then 0
          else mulDivCeilNat qty.toNat (natAbsDiff execPrice.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat) POS_SCALE.toNat) ∧
        (s8.readU64 (fLData + PflOff.capital)).toNat + spL = (s7.readU64 (fLData + PflOff.capital)).toNat + spS ∧
        (s8.readU64 (fSData + PflOff.capital)).toNat + spS = (s7.readU64 (fSData + PflOff.capital)).toNat + spL) ∧
      jp () s8 = .ok () sOut := by
  have hHdrL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hCore : ∃ s8, memEqOutside s8.mem s7.mem (MemStackOr (ApplySpreadFootprint fLData fSData)) ∧ StackStep s7 s8 16 ∧
      (execPrice ≠ 0 → natAbsDiff execPrice.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat ≤
        mulDivNat (s7.readU64 (mData + MktOff.markPrice)).toNat (s7.readU64 (mData + MktOff.maxMoveBps)).toNat BPS_DEN.toNat) ∧
      (∃ spL spS : Nat,
        spL + spS ≤ (if execPrice.toNat = 0 ∨ execPrice.toNat = (s7.readU64 (mData + MktOff.markPrice)).toNat then 0
          else mulDivCeilNat qty.toNat (natAbsDiff execPrice.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat) POS_SCALE.toNat) ∧
        (s8.readU64 (fLData + PflOff.capital)).toNat + spL = (s7.readU64 (fLData + PflOff.capital)).toNat + spS ∧
        (s8.readU64 (fSData + PflOff.capital)).toNat + spS = (s7.readU64 (fSData + PflOff.capital)).toNat + spL) ∧
      jp () s8 = .ok () sOut := by
    by_cases hm2 : (mode == 2) = true
    · simp only [hm2, ↓reduceIte] at hStep
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, s8, hSpr, hRest⟩
      have ⟨hM, hSt, _, hCl, spS, spL, hLe, hCS, hCL⟩ :=
        kernel_applyExecSpread_spec mData fSData fLData qty execPrice true s7 s8 hfS hfL (spansDisjoint_symm hLS) (hSp7.mono (by omega)) hSpr
      exact ⟨s8, memEqOutside_weaken hM (fun _ h => h.elim Or.inl (fun h2 => Or.inr (h2.elim Or.inr Or.inl))), hSt,
        fun hne => hCl rfl hne, ⟨spL, spS, by omega, hCL, hCS⟩, hRest⟩
    · simp only [hm2, Bool.false_eq_true, ↓reduceIte] at hStep
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨⟨⟩, s8, hSpr, hRest⟩
      have ⟨hM, hSt, _, hCl, spL, spS, hLe, hCL, hCS⟩ :=
        kernel_applyExecSpread_spec mData fLData fSData qty execPrice true s7 s8 hfL hfS hLS (hSp7.mono (by omega)) hSpr
      exact ⟨s8, hM, hSt, fun hne => hCl rfl hne, ⟨spL, spS, hLe, hCL, hCS⟩, hRest⟩
  rcases hCore with ⟨s8, hMSpr, hStSpr, hClamp, hSp, hRest⟩
  exact ⟨s8, hStSpr.room_after (need := 496) hSp7, hClamp,
    fun o hf' => hm.memEqOutside_readU64 hf' hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx))
        (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) h) (hm.inSpan_sub hf' hx)),
    hfL.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
      hr.elim (spanValid_field_disj hfL (by decide) (by decide) (by decide) hx)
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) h)),
    hfS.memEqOutside_readU64 (by decide) hMSpr fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
        (spanValid_field_disj hfS (by decide) (by decide) (by decide) hx),
    fun j hj => memEqOutside_leg_fields_eq hfL hj hMSpr fun x hx hr =>
      hr.elim (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hj) hx (hHdrL.inSpan_sub (by decide) h))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)) (hfS.inSpan_sub (by decide) h)),
    fun j hj => memEqOutside_leg_fields_eq hfS hj hMSpr fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hj) hx (hHdrS.inSpan_sub (by decide) h)),
    hSp, hRest⟩

/-- Helper: Mode 2/3 suffix `s7 → sBody` (spread, fee, optInit, rawBasis add, syncIm, freeLegIfEmpty, log64). -/
private theorem tradeCore_mode23_suffix_helper
    {dData mData fLData fSData slotSell slotBuy oiSide rawXfer qty execPrice freshCtx curSlot mid0 : UInt64}
    {mode sBuy : UInt8} {s7 sOut : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hIdxSell : slotSell.toNat < 8) (hIdxBuy : slotBuy.toNat < 8)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp7 : StackRoom s7 512)
    (hModeEq : mode = 2 ∨ mode = 3)
    (hRawXferPos : 0 < rawXfer.toNat)
    (hTail : (do
      if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice
      else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice
      let __do_lift ← loadU64 mData MktOff.tradeFeeBps
      let fee ← Program.computeMarginReq qty markP __do_lift
      if fee > 0 then do
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
        Program.updatePremiumEwma mData qty execPrice markP oiSide fee
      else pure ()
      if (sBuy == SIDE_FLAT) = true then do
        storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT)
        let __do_lift ← loadU64 mData (if (mode == 2) = true then MktOff.kLong else MktOff.kShort)
        storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK __do_lift
        Program.addU64At mData MktOff.activeLegs 1
      else pure ()
      Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
      Program.syncLegMargins mData fSData slotBuy curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if (execPrice != 0 && execPrice != markP) = true then
        if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
          Program.requirePortfolioIm fLData freshCtx curSlot
        else pure ()
      else pure ()
      Program.freeLegIfEmpty fLData slotSell
      let __do_lift ← loadU64 mData MktOff.markPrice
      log64 EvtTag.trade ((mid0 <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) s7 = .ok () sOut) :
    ∃ sBody spL spS fee, sOut.mem = sBody.mem ∧
      fee ≤ maxTradeFeeNat mode qty.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat (s7.readU64 (mData + MktOff.tradeFeeBps)).toNat ∧
      (execPrice ≠ 0 → natAbsDiff execPrice.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat ≤
        mulDivNat (s7.readU64 (mData + MktOff.markPrice)).toNat (s7.readU64 (mData + MktOff.maxMoveBps)).toNat BPS_DEN.toNat) ∧
      spL + spS ≤ maxTradeSpreadNat mode qty.toNat execPrice.toNat (s7.readU64 (mData + MktOff.markPrice)).toNat ∧
      (sBody.readU64 (mData + MktOff.rewardAccrued)).toNat = (s7.readU64 (mData + MktOff.rewardAccrued)).toNat + fee ∧
      svmPflTotalCap fLData sBody + spL = svmPflTotalCap fLData s7 + spS ∧
      svmPflTotalCap fSData sBody + fee + spS = svmPflTotalCap fSData s7 + spL ∧
      (∀ o : UInt64, o = MktOff.marketId ∨ o = MktOff.kLong ∨ o = MktOff.kShort →
        sBody.readU64 (mData + o) = s7.readU64 (mData + o)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotSell →
        let lp := Program.legPtrAt fLData j
        sBody.readU8 (lp + LegOff.active) = s7.readU8 (lp + LegOff.active) ∧
        sBody.readU8 (lp + LegOff.side) = s7.readU8 (lp + LegOff.side) ∧
        sBody.readU64 (lp + LegOff.marketId) = s7.readU64 (lp + LegOff.marketId) ∧
        sBody.readU64 (lp + LegOff.rawBasis) = s7.readU64 (lp + LegOff.rawBasis) ∧
        sBody.readU64 (lp + LegOff.entryK) = s7.readU64 (lp + LegOff.entryK)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotBuy →
        let lp := Program.legPtrAt fSData j
        sBody.readU8 (lp + LegOff.active) = s7.readU8 (lp + LegOff.active) ∧
        sBody.readU8 (lp + LegOff.side) = s7.readU8 (lp + LegOff.side) ∧
        sBody.readU64 (lp + LegOff.marketId) = s7.readU64 (lp + LegOff.marketId) ∧
        sBody.readU64 (lp + LegOff.rawBasis) = s7.readU64 (lp + LegOff.rawBasis) ∧
        sBody.readU64 (lp + LegOff.entryK) = s7.readU64 (lp + LegOff.entryK)) ∧
      (SvmPflLegsClean fLData s7 → SvmPflLegsClean fLData sBody) ∧
      (svmLegLossAt mData fLData slotSell s7 = 0 → svmLegLossAt mData fLData slotSell sBody = 0) ∧
      sBody.readU64 (Program.legPtrAt fSData slotBuy + LegOff.rawBasis) ≠ 0 ∧
      (((sBuy == SIDE_FLAT) = true ∨
        (s7.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) ∧
         s7.readU64 (Program.legPtrAt fSData slotBuy + LegOff.entryK) = s7.readU64 (mData + (if (mode == 2) = true then MktOff.kLong else MktOff.kShort)))) →
        svmLegLossAt mData fSData slotBuy sBody = 0) := by
  have hHdrS : SpanValid fSData PflOff.headerSize :=
    ⟨hfS.1, by have := hfS.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have hLpBuy := legPtrAt_spanValid hfS hIdxBuy
  let targetSide : UInt8 := if (mode == 2) = true then SIDE_LONG else SIDE_SHORT
  let kOff : UInt64 := if (mode == 2) = true then MktOff.kLong else MktOff.kShort
  have hTgtK : (if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) = kOff := by
    dsimp only [targetSide, kOff]; split <;> rfl
  rcases tradeCore_mode23_spread_helper hm hfL hfS hMFL hMFS hLS hSp7 hTail with
    ⟨s8, hSp8, hClamp, hMkt78, hLockL78, hLockS78, hLegL78, hLegS78, ⟨spL, spS, hSpLe, hSpCapL, hSpCapS⟩, hTail⟩
  have hTail := bind_loadU64_ok hTail; have hTail := bind_loadU64_ok hTail
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨fee, s9, hFee, hTail⟩
  have ⟨hFeeEq, hA89, hSt89⟩ := computeMarginReq_spec qty _ _ fee s8 s9 (hSp8.mono (by omega)) hFee
  have hSp9 : StackRoom s9 480 := hSt89.room_after (need := 480) hSp8
  rw [hMkt78 MktOff.markPrice (by decide), hMkt78 MktOff.tradeFeeBps (by decide)] at hFeeEq
  rcases tradeCore_mode23_fee_helper hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp9 hTail with
    ⟨s10, hSp10, hCapL9_10, hCapS9_10, hRew9_10, hMkt9_10, hLegL9_10, hLegS9_10, hTail⟩
  have hkFit : kOff.toNat + 8 ≤ MktOff.size.toNat := by dsimp only [kOff]; split <;> decide
  rcases tradeCore_optInit_helper hm hfS hIdxBuy hMFS hkFit hTail with
    ⟨s11a, hM10_11a, hSp10_11a, hInitS, hNoInitS, _, _, _, hTail⟩
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s11, hAddRS, hTail⟩
  have ⟨hM11a_11, hSp11a_11, hRRS11⟩ := addU64At_step hLpBuy (by decide) hAddRS
  have hM10_11 : memEqOutside s11.mem s10.mem (MemStackOr (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (Program.legPtrAt fSData slotBuy) PflOff.legStride x)) := fun x hx => by
    rw [hM11a_11 x (fun h => hx (Or.inr (Or.inr (hLpBuy.inSpan_sub (by decide) h)))),
        hM10_11a x (fun h => hx (Or.inr h))]
  have hSp11 : StackRoom s11 456 := by unfold StackRoom at hSp10 ⊢; rw [hSp11a_11, hSp10_11a]; exact hSp10
  rcases tradeCore_mode23_syncIm_helper hm hfL hfS hIdxBuy hMFS hLS hSp11 hTail with
    ⟨s14, hCapL11_14, hCapS11_14, hMkt11_14, hLegL11_14, hLegS11_14, hTail⟩
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sBody, hFrL, hLog⟩
  have hLog := bind_loadU64_ok hLog
  have ⟨hMemLog, _⟩ := log64_spec _ _ _ _ _ sBody sOut hLog
  have ⟨hCapL14_B, hClL14_B, hZL14_B, hOthL14_B, hMkt14_B, hMemF14_B⟩ := freeLegIfEmpty_cap_helper hm hfL hIdxSell hMFL hFrL
  have ⟨hCapS14_B, _, _, hLegS14_B⟩ := disj_pfl_preserves_all hfS hMemF14_B (fun x hx hr => spansDisj_contra hLS hr hx)
    (hMkt14_B MktOff.marketId (by decide)) (hMkt14_B MktOff.kLong (by decide)) (hMkt14_B MktOff.kShort (by decide))
  have hMkt10_11 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s11.readU64 (mData + o) = s10.readU64 (mData + o) := fun o hf' d1 =>
    hm.memEqOutside_readU64 hf' hM10_11 fun x hx hr =>
      hr.elim (spanValid_field_disj hm hf' (by decide) d1 hx)
        (fun h => not_inSpan_of_spansDisjoint hMFS (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxBuy h)) (hm.inSpan_sub hf' hx))
  have hMkt7_14 : ∀ o : UInt64, o = MktOff.marketId ∨ o = MktOff.kLong ∨ o = MktOff.kShort →
      s14.readU64 (mData + o) = s7.readU64 (mData + o) := fun o ho => by
    rcases ho with rfl | rfl | rfl
    · rw [hMkt11_14 _ (by decide), hMkt10_11 _ (by decide) (by decide), hMkt9_10 _ (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA89, hMkt78 _ (by decide)]
    · rw [hMkt11_14 _ (by decide), hMkt10_11 _ (by decide) (by decide), hMkt9_10 _ (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA89, hMkt78 _ (by decide)]
    · rw [hMkt11_14 _ (by decide), hMkt10_11 _ (by decide) (by decide), hMkt9_10 _ (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA89, hMkt78 _ (by decide)]
  have hCapL10_11 : svmPflTotalCap fLData s11 = svmPflTotalCap fLData s10 :=
    memEqOutside_totalCap_eq hfL hM10_11
      (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxBuy h))))
      (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) hx) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxBuy h))))
  have hCapS10_11 : svmPflTotalCap fSData s11 = svmPflTotalCap fSData s10 :=
    memEqOutside_totalCap_eq hfS hM10_11
      (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hIdxBuy) h (hHdrS.inSpan_sub (by decide) hx)))
      (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfS hIdxBuy) h (hHdrS.inSpan_sub (by decide) hx)))
  have hLegL7_14 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fLData j
      s14.readU8 (lp + LegOff.active) = s7.readU8 (lp + LegOff.active) ∧
      s14.readU8 (lp + LegOff.side) = s7.readU8 (lp + LegOff.side) ∧
      s14.readU64 (lp + LegOff.marketId) = s7.readU64 (lp + LegOff.marketId) ∧
      s14.readU64 (lp + LegOff.rawBasis) = s7.readU64 (lp + LegOff.rawBasis) ∧
      s14.readU64 (lp + LegOff.entryK) = s7.readU64 (lp + LegOff.entryK) := fun j hj => by
    have p1 := hLegL78 j hj; have p2 := accMem_preserves_leg_fields hfL hj hA89; have p3 := hLegL9_10 j hj
    have p4 := memEqOutside_leg_fields_eq hfL hj hM10_11 fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hIdxBuy h)))
    have p5 := hLegL11_14 j hj
    exact ⟨p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1))), p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1))),
      p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1))), p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1))),
      p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)))⟩
  have hMNot1 : mode ≠ 1 := by rcases hModeEq with rfl | rfl <;> decide
  have hMNot4 : mode ≠ 4 := by rcases hModeEq with rfl | rfl <;> decide
  refine ⟨sBody, spL, spS, fee.toNat, hMemLog,
    by unfold maxTradeFeeNat; simp only [hMNot1, hMNot4, ↓reduceIte]; omega,
    hClamp,
    by unfold maxTradeSpreadNat; simp only [hMNot4, ↓reduceIte]; exact hSpLe,
    by rw [hMkt14_B _ (by decide), hMkt11_14 _ (by decide), hMkt10_11 _ (by decide) (by decide), hRew9_10,
           memEqOutside_acc_readU64_eq hm (by decide) hA89, hMkt78 _ (by decide)],
    by have h1 : svmPflTotalCap fLData sBody = svmPflTotalCap fLData s8 :=
         hCapL14_B.trans (hCapL11_14.trans (hCapL10_11.trans (hCapL9_10.trans (accMem_preserves_totalCap hfL hA89))))
       have hSpL' : svmPflTotalCap fLData s8 + spL = svmPflTotalCap fLData s7 + spS := by unfold svmPflTotalCap; rw [hLockL78]; omega
       omega,
    by have h1 : svmPflTotalCap fSData sBody = svmPflTotalCap fSData s10 := hCapS14_B.trans (hCapS11_14.trans hCapS10_11)
       have h2 := accMem_preserves_totalCap hfS hA89
       have hSpS' : svmPflTotalCap fSData s8 + spS = svmPflTotalCap fSData s7 + spL := by unfold svmPflTotalCap; rw [hLockS78]; omega
       omega,
    fun o ho => by
      rcases ho with rfl | rfl | rfl
      · rw [hMkt14_B _ (by decide), hMkt7_14 _ (Or.inl rfl)]
      · rw [hMkt14_B _ (by decide), hMkt7_14 _ (Or.inr (Or.inl rfl))]
      · rw [hMkt14_B _ (by decide), hMkt7_14 _ (Or.inr (Or.inr rfl))],
    fun j hj hne => by
      have p1 := hLegL7_14 j hj; have p2 := hOthL14_B j hj hne
      exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.1.trans p1.2.2.1, p2.2.2.2.1.trans p1.2.2.2.1, p2.2.2.2.2.trans p1.2.2.2.2⟩,
    fun j hj hne => by
      have p1 := hLegS78 j hj; have p2 := accMem_preserves_leg_fields hfS hj hA89; have p3 := hLegS9_10 j hj
      have p4 := memEqOutside_leg_fields_eq hfS hj hM10_11 fun x hx hr =>
        hr.elim (fun h => spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)))
          (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfS hj hIdxBuy hne) h hx)
      have p5 := hLegS11_14 j hj; have p6 := hLegS14_B j hj
      exact ⟨p6.1.trans (p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1)))),
        p6.2.1.trans (p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1)))),
        p6.2.2.1.trans (p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1)))),
        p6.2.2.2.1.trans (p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1)))),
        p6.2.2.2.2.trans (p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2))))⟩,
    fun hCl => hClL14_B (fun j hj hA hR => by have p := hLegL7_14 j hj; rw [p.2.1]; exact hCl j hj (p.1 ▸ hA) (p.2.2.2.1 ▸ hR)),
    fun hZ7 => hZL14_B (by
      have p := hLegL7_14 slotSell hIdxSell
      rw [svmLegLossAt_eq_of_fields (hMkt7_14 _ (Or.inl rfl)) (hMkt7_14 _ (Or.inr (Or.inl rfl))) (hMkt7_14 _ (Or.inr (Or.inr rfl)))
            p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2]; exact hZ7),
    fun h0 => by
      have hEq := (hLegS14_B slotBuy hIdxBuy).2.2.2.1.trans (hLegS11_14 slotBuy hIdxBuy).2.2.2.1
      have : (s11.readU64 (Program.legPtrAt fSData slotBuy + LegOff.rawBasis)).toNat = 0 := by rw [← hEq, h0]; rfl
      omega,
    fun hCond => ?_⟩
  apply svmLegLossAt_zero_of_entryK_eq
  have hIn1 : inSpan (Program.legPtrAt fSData slotBuy + LegOff.side) 1 (Program.legPtrAt fSData slotBuy + LegOff.side) :=
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  have hSide11a_11 : s11.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = s11a.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) :=
    DoStep.readU8_eq_of_mem_eq_outside hM11a_11 (spanValid_field_disj hLpBuy (by decide) (by decide) (by decide) hIn1)
  have hEK11a_11 : s11.readU64 (Program.legPtrAt fSData slotBuy + LegOff.entryK) = s11a.readU64 (Program.legPtrAt fSData slotBuy + LegOff.entryK) :=
    DoStep.readU64_eq_of_mem_eq_outside (hLpBuy.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 hM11a_11
      (fun x hx hr => spanValid_field_disj hLpBuy (by decide) (by decide) (by decide) hx hr)
  have hSEq := (hLegS14_B slotBuy hIdxBuy).2.1.trans ((hLegS11_14 slotBuy hIdxBuy).2.1.trans hSide11a_11)
  have hEEq := (hLegS14_B slotBuy hIdxBuy).2.2.2.2.trans ((hLegS11_14 slotBuy hIdxBuy).2.2.2.2.trans hEK11a_11)
  have hkB : sBody.readU64 (mData + kOff) = s7.readU64 (mData + kOff) := by
    dsimp only [kOff]; split
    · rw [hMkt14_B _ (by decide), hMkt7_14 MktOff.kLong (Or.inr (Or.inl rfl))]
    · rw [hMkt14_B _ (by decide), hMkt7_14 MktOff.kShort (Or.inr (Or.inr rfl))]
  by_cases hFl : (sBuy == SIDE_FLAT) = true
  · have ⟨hSA, hEA⟩ := hInitS hFl
    rw [hSEq, hEEq, hSA, hEA, hTgtK, hkB]
    dsimp only [kOff]; split
    · rw [hMkt9_10 _ (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA89, hMkt78 _ (by decide)]
    · rw [hMkt9_10 _ (by decide) (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA89, hMkt78 _ (by decide)]
  · have ⟨hS7, hE7⟩ := hCond.elim (fun h => absurd h hFl) id
    rw [hSEq, hEEq, hNoInitS hFl, (hLegS9_10 slotBuy hIdxBuy).2.1, (accMem_preserves_leg_fields hfS hIdxBuy hA89).2.1,
        (hLegS78 slotBuy hIdxBuy).2.1, hS7, (hLegS9_10 slotBuy hIdxBuy).2.2.2.2,
        (accMem_preserves_leg_fields hfS hIdxBuy hA89).2.2.2.2, (hLegS78 slotBuy hIdxBuy).2.2.2.2, hE7, hTgtK, hkB]

/-- Mode 2 / 3 (`tradeCore` hand-off) exact capital/fee/spread/loss proof (cleanly factored). -/
private theorem tradeCore_mode23_cap_spec
    {dData mData fLData fSData mktKeyPtr qty execPrice freshCtx curSlot : UInt64} {mode allowWideClose : UInt8} {sClk sOut : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSpClk : StackRoom sClk 680)
    (hQtyPos : 0 < qty.toNat)
    (hModeEq : mode = 2 ∨ mode = 3)
    (hMode23 : (do
      SolanaM.require (sClk.readU8 (mData + MktOff.status) == STATUS_ACTIVE || sClk.readU8 (mData + MktOff.status) == STATUS_WINDDOWN) PErr.invalidStatus
      if (sClk.readU8 (mData + MktOff.status) == STATUS_ACTIVE) = true then Program.checkOracleFresh mData curSlot else pure ()
      let oiSide ← loadU64 mData (if (mode == 2) = true then MktOff.oiLong else MktOff.oiShort)
      let rMktSide ← loadU64 mData (if (mode == 2) = true then MktOff.rawBasisLong else MktOff.rawBasisShort)
      SolanaM.require (decide (oiSide > 0) && decide (qty ≤ oiSide)) PErr.invalidParams
      let slotSell ← Program.findLegLoop fLData (sClk.readU64 (mData + MktOff.marketId)) 0
      SolanaM.require (decide (slotSell < MAX_LEGS)) PErr.legNotFound
      Program.requireKeyEq mktKeyPtr (Program.legPtrAt fLData slotSell + LegOff.market) PErr.marketMismatch
      let __do_lift ← loadU8 (Program.legPtrAt fLData slotSell) LegOff.side
      SolanaM.require (__do_lift == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
      let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr (sClk.readU64 (mData + MktOff.marketId))
      let sBuy ← loadU8 (Program.legPtrAt fSData slotBuy) LegOff.side
      SolanaM.require (sBuy == SIDE_FLAT || sBuy == if (mode == 2) = true then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false false
      let rSell ← loadU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis
      SolanaM.require (decide (rSell > 0) && decide (rMktSide > 0)) PErr.invalidParams
      let capSell ← if (oiSide == rMktSide) = true then pure (if rSell < oiSide then rSell else oiSide)
                    else do let q ← Math.mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
      SolanaM.require (decide (qty ≤ capSell)) PErr.invalidParams
      let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
      SolanaM.require (decide (rawXfer > 0) && decide (rSell ≥ rawXfer)) PErr.invalidParams
      storeU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis (rSell - rawXfer)
      if (rSell - rawXfer == 0) = true then do
        storeU8 (Program.legPtrAt fLData slotSell) LegOff.side SIDE_FLAT
        Program.subU64At mData MktOff.activeLegs 1
      else pure ()
      Program.syncLegMargins mData fLData slotSell curSlot
      if (mode == 2) = true then Program.applyExecSpread mData fSData fLData qty execPrice
      else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice
      let __do_lift ← loadU64 mData MktOff.tradeFeeBps
      let fee ← Program.computeMarginReq qty markP __do_lift
      if fee > 0 then do
        let cBuy ← loadU64 fSData PflOff.capital
        SolanaM.require (decide (cBuy ≥ fee)) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee)
        Program.creditTradeFee dData mData fee
        Program.updatePremiumEwma mData qty execPrice markP oiSide fee
      else pure ()
      if (sBuy == SIDE_FLAT) = true then do
        storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if (mode == 2) = true then SIDE_LONG else SIDE_SHORT)
        let __do_lift ← loadU64 mData (if (mode == 2) = true then MktOff.kLong else MktOff.kShort)
        storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK __do_lift
        Program.addU64At mData MktOff.activeLegs 1
      else pure ()
      Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
      Program.syncLegMargins mData fSData slotBuy curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if (execPrice != 0 && execPrice != markP) = true then
        if ((mode == 2 && decide (execPrice < markP)) || (mode == 3 && decide (execPrice > markP))) = true then
          Program.requirePortfolioIm fLData freshCtx curSlot
        else pure ()
      else pure ()
      Program.freeLegIfEmpty fLData slotSell
      let __do_lift ← loadU64 mData MktOff.markPrice
      log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) sClk = .ok () sOut) :
    ∃ sBody, sOut.mem = sBody.mem ∧ TradeCoreCapPost mData fLData fSData mode qty.toNat execPrice.toNat allowWideClose sClk sBody := by
  have hHdrL : SpanValid fLData PflOff.headerSize :=
    ⟨hfL.1, by have := hfL.2; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega⟩
  have ⟨_, hMode23⟩ := bind_require_ok hMode23
  have hMode23 := tradeCore_optFresh_helper hMode23
  have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
  have ⟨_, hMode23⟩ := bind_require_ok hMode23
  rcases bind_pureM_ok (findLegLoop_pure fLData _ 0) hMode23 with ⟨slotSell, hFindSell, hMode23⟩
  have ⟨hSlB, hMode23⟩ := bind_require_ok hMode23
  have hIdxSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  have ⟨_, hActSell0, hMidSell0⟩ := findLegLoop_found fLData _ 0 slotSell sClk sClk hFindSell hIdxSell
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hMode23 with ⟨_, _, hMode23⟩
  have hMode23 := bind_loadU8_ok hMode23; have ⟨hSideSellB, hMode23⟩ := bind_require_ok hMode23
  let targetSide : UInt8 := if (mode == 2) = true then SIDE_LONG else SIDE_SHORT
  let kOff : UInt64 := if (mode == 2) = true then MktOff.kLong else MktOff.kShort
  have hTgtNeFl : targetSide ≠ SIDE_FLAT := by dsimp only [targetSide]; split <;> decide
  have hTgtK : (if targetSide == SIDE_LONG then MktOff.kLong else MktOff.kShort) = kOff := by
    dsimp only [targetSide, kOff]; split <;> rfl
  have hSideSell0 : sClk.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide := beq_iff_eq.mp hSideSellB
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨slotBuy, s1, hAlloc, hMode23⟩
  have ⟨hIdxBuy, hActBuy1, hMidBuy1, hCapS01, hClS01, hSumS01, _, hMkt01, hMemF01⟩ :=
    findOrAllocLegSlot_cap_pres hm hfS hMFS hAlloc
  have hSp1 : StackRoom s1 680 := by
    have ⟨_, hSpEq, _⟩ := findOrAllocLegSlot_spec fSData mktKeyPtr _ slotBuy sClk s1 hfS hAlloc
    unfold StackRoom at hSpClk ⊢; rw [hSpEq]; exact hSpClk
  have ⟨hCapL01, hClL01, hSumL01, hLegL01⟩ :=
    disj_pfl_preserves_all hfL hMemF01 (fun x hx hr => spansDisj_contra hLS hx hr)
      (hMkt01 MktOff.marketId (by decide)) (hMkt01 MktOff.kLong (by decide)) (hMkt01 MktOff.kShort (by decide))
  have hMode23 := bind_loadU8_ok hMode23; have ⟨hSideBuyB, hMode23⟩ := bind_require_ok hMode23
  simp only [Bool.or_eq_true, beq_iff_eq] at hSideBuyB
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s2, hSetL, hMode23⟩
  have ⟨hActSell1, hSideSell1, hMidSell1, _, _⟩ := hLegL01 slotSell hIdxSell
  have ⟨hCapL12, hEKL12, _, hSL12, _, hRL12, hOthL12, hMkt12, hMem12, hSt12⟩ :=
    settleAndRefreshLeg_cap_helper hd hm hfL hIdxSell hDM hDFL hMFL (hSp1.mono (by omega))
      (by rw [hActSell1]; exact hActSell0) (by rw [hMidSell1, hMidSell0, hMkt01 MktOff.marketId (by decide)]) hSetL
  have hSp2 : StackRoom s2 624 := hSt12.room_after (need := 624) hSp1
  have ⟨hCapS12, hClS12, hSumS12, hLegS12⟩ :=
    disj_pfl_preserves_all hfS hMem12 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFS h hx
      · exact spansDisj_contra hMFS h hx
      · exact spansDisj_contra hLS h hx) hMkt12.1 hMkt12.2.1 hMkt12.2.2.1
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s3, hSetS, hMode23⟩
  have ⟨hActBuy2, _, hMidBuy2, _, _⟩ := hLegS12 slotBuy hIdxBuy
  have ⟨hCapS23, hEKS23, _, hSS23, _, _, hOthS23, hMkt23, hMem23, hSt23⟩ :=
    settleAndRefreshLeg_cap_helper hd hm hfS hIdxBuy hDM hDFS hMFS (hSp2.mono (by omega))
      (by rw [hActBuy2]; exact hActBuy1) (by rw [hMidBuy2, hMidBuy1, hMkt12.1, hMkt01 MktOff.marketId (by decide)]) hSetS
  have hSp3 : StackRoom s3 568 := hSt23.room_after (need := 568) hSp2
  have ⟨hCapL23, _, _, hLegL23⟩ :=
    disj_pfl_preserves_all hfL hMem23 (fun x hx hr => by
      rcases hr with h | h | h
      · exact spansDisj_contra hDFL h hx
      · exact spansDisj_contra hMFL h hx
      · exact spansDisj_contra hLS hx h) hMkt23.1 hMkt23.2.1 hMkt23.2.2.1
  let lossL := svmLegLossAt mData fLData slotSell s1
  let lossS := svmLegLossAt mData fSData slotBuy s2
  have hMode23 := bind_loadU64_ok hMode23
  have ⟨hRSellPosB, hMode23⟩ := bind_require_ok hMode23
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRSellPosB
  have hRSellPos1 : 0 < (s1.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis)).toNat := by
    rw [← hRL12, ← (hLegL23 slotSell hIdxSell).2.2.2.1]; exact UInt64.lt_iff_toNat_lt.mp hRSellPosB.1
  have hCap : ∀ (a b c : UInt64) (st : SvmState) (k : UInt64 → SolanaM Unit), StackRoom st 8 →
      (if (b == c) = true then pure (if a < b then a else b) >>= k
       else Math.mulDiv64Ceil a b c >>= fun q => pure (if q < b then q else b) >>= k) st = .ok () sOut →
      ∃ cap st1, AccMemUnchanged st st1 ∧ StackStep st st1 8 ∧ k cap st1 = .ok () sOut := fun a b c st k hsp hC => by
    rcases ite_sol_cases hC with hE | hM
    · rw [bind_ok_iff] at hE; rcases hE with ⟨cap, sa, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨_, hsa⟩; subst sa
      exact ⟨cap, st, AccMemUnchanged.refl st, StackStep.refl st 8, hk⟩
    · rw [bind_ok_iff] at hM; rcases hM with ⟨q, sa, hm1, hM⟩
      rw [bind_ok_iff] at hM; rcases hM with ⟨cap, sb, hp, hk⟩; rw [pure_ok_iff] at hp; rcases hp with ⟨_, hsb⟩; subst sb
      have ⟨_, _, hSp', _⟩ := Math.mulDiv64Ceil_ok_spec a b c q st sa hsp.1 hm1
      exact ⟨cap, sa, WritesWithin.mulDiv64Ceil_stack_frame a b c q st sa hsp.1 hsp.2 hm1, StackStep.of_mulDiv hsp hSp', hk⟩
  rcases hCap _ _ _ s3 _ (hSp3.mono (by omega)) hMode23 with ⟨_, s4, hA34, hSt34, hMode23⟩
  have ⟨_, hMode23⟩ := bind_require_ok hMode23
  have hSp4 : StackRoom s4 560 := hSt34.room_after (need := 560) hSp3
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨rawXfer, s5, hRed, hMode23⟩
  have ⟨hA45, hSt45, _⟩ := proportionalRawRedU64_spec qty _ _ _ rawXfer s4 s5 (hSp4.mono (by omega)) hRed
  have hA35 : AccMemUnchanged s3 s5 := hA34.trans hA45
  have hSp5 : StackRoom s5 552 := hSt45.room_after (need := 552) hSp4
  have ⟨hRawXferB, hMode23⟩ := bind_require_ok hMode23
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRawXferB
  have hRawXferPos : 0 < rawXfer.toNat := UInt64.lt_iff_toNat_lt.mp hRawXferB.1
  have hLpSell := legPtrAt_spanValid hfL hIdxSell
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s6a, wSell, hMode23⟩; rw [storeU64_ok_iff] at wSell
  rcases tradeCore_optClr_helper hm hfL hIdxSell hMFL hMode23 with ⟨s6, hM6a6, hSp6a6, hClrL, hNoClrL, hRL6, hEKL6, hMode23⟩
  have hM56 : memEqOutside s6.mem s5.mem (MemStackOr (fun x => inSpan (mData + MktOff.activeLegs) 8 x ∨ inSpan (Program.legPtrAt fLData slotSell) PflOff.legStride x)) := fun x hx => by
    rw [hM6a6 x (fun h => hx (Or.inr h)), wSell,
        mem_writeU64_outside_span s5 _ x _ (hLpSell.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          (fun h => hx (Or.inr (Or.inr (hLpSell.inSpan_sub (by decide) h))))]
  have hSp6 : StackRoom s6 552 := by unfold StackRoom at hSp5 ⊢; rw [hSp6a6, wSell]; exact hSp5
  rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s7, hSyL, hMode23⟩
  have ⟨hCapL67, hLegL67, hMkt67, hMemF67, hSt67⟩ := syncLegMargins_cap_helper hm hfL hIdxSell hMFL (hSp6.mono (by omega)) hSyL
  have ⟨hCapS67, _, _, hLegS67⟩ := disj_pfl_preserves_all hfS hMemF67 (fun x hx hr => spansDisj_contra hLS hr hx)
    (hMkt67 MktOff.marketId (by decide)) (hMkt67 MktOff.kLong (by decide)) (hMkt67 MktOff.kShort (by decide))
  have hSp7 : StackRoom s7 512 := hSt67.room_after (need := 512) hSp6
  rcases tradeCore_mode23_suffix_helper hd hm hfL hfS hIdxSell hIdxBuy hDM hDFL hDFS hMFL hMFS hLS hSp7 hModeEq hRawXferPos hMode23 with
    ⟨sBody, spL, spS, fee, hMemLog, hFeeLe, hClamp, hSpLe, hRew7_B, hCapL7_B, hCapS7_B,
     hMkt7_B, hOthL7_B, hOthS7_B, hClL7_B, hZL7_B, hRawSPos, hLossSB⟩
  have hMkt56 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.activeLegs, size := 8 } = true →
      s6.readU64 (mData + o) = s5.readU64 (mData + o) := fun o hf' d1 =>
    hm.memEqOutside_readU64 hf' hM56 fun x hx hr =>
      hr.elim (spanValid_field_disj hm hf' (by decide) d1 hx)
        (fun h => not_inSpan_of_spansDisjoint hMFL (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxSell h)) (hm.inSpan_sub hf' hx))
  have hMkt0_7 : ∀ o : UInt64, o = MktOff.marketId ∨ o = MktOff.kLong ∨ o = MktOff.kShort ∨
      o = MktOff.markPrice ∨ o = MktOff.tradeFeeBps ∨ o = MktOff.maxMoveBps ∨ o = MktOff.rewardAccrued →
      s7.readU64 (mData + o) = sClk.readU64 (mData + o) := fun o ho => by
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hMkt67 _ (by decide), hMkt56 _ (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA35, hMkt23.1, hMkt12.1, hMkt01 _ (by decide)]
    · rw [hMkt67 _ (by decide), hMkt56 _ (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA35, hMkt23.2.1, hMkt12.2.1, hMkt01 _ (by decide)]
    · rw [hMkt67 _ (by decide), hMkt56 _ (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA35, hMkt23.2.2.1, hMkt12.2.2.1, hMkt01 _ (by decide)]
    · rw [hMkt67 _ (by decide), hMkt56 _ (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA35, hMkt23.2.2.2.1, hMkt12.2.2.2.1, hMkt01 _ (by decide)]
    · rw [hMkt67 _ (by decide), hMkt56 _ (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA35, hMkt23.2.2.2.2.1, hMkt12.2.2.2.2.1, hMkt01 _ (by decide)]
    · rw [hMkt67 _ (by decide), hMkt56 _ (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA35, hMkt23.2.2.2.2.2.1, hMkt12.2.2.2.2.2.1, hMkt01 _ (by decide)]
    · rw [hMkt67 _ (by decide), hMkt56 _ (by decide) (by decide), memEqOutside_acc_readU64_eq hm (by decide) hA35, hMkt23.2.2.2.2.2.2, hMkt12.2.2.2.2.2.2, hMkt01 _ (by decide)]
  rw [hMkt0_7 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hMkt0_7 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))] at hFeeLe
  rw [hMkt0_7 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))] at hSpLe
  rw [hMkt0_7 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))] at hRew7_B
  have hCapL56 : svmPflTotalCap fLData s6 = svmPflTotalCap fLData s5 :=
    memEqOutside_totalCap_eq hfL hM56
      (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hIdxSell) h (hHdrL.inSpan_sub (by decide) hx)))
      (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) hx))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_hdr hfL hIdxSell) h (hHdrL.inSpan_sub (by decide) hx)))
  have hCapS56 : svmPflTotalCap fSData s6 = svmPflTotalCap fSData s5 :=
    memEqOutside_totalCap_eq hfS hM56
      (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxSell h)) (hfS.inSpan_sub (by decide) hx)))
      (fun x hx hr => hr.elim (fun h => spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) hx))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxSell h)) (hfS.inSpan_sub (by decide) hx)))
  have hLegS56 : ∀ j : UInt64, j.toNat < 8 →
      let lp := Program.legPtrAt fSData j
      s6.readU8 (lp + LegOff.active) = s5.readU8 (lp + LegOff.active) ∧
      s6.readU8 (lp + LegOff.side) = s5.readU8 (lp + LegOff.side) ∧
      s6.readU64 (lp + LegOff.marketId) = s5.readU64 (lp + LegOff.marketId) ∧
      s6.readU64 (lp + LegOff.rawBasis) = s5.readU64 (lp + LegOff.rawBasis) ∧
      s6.readU64 (lp + LegOff.entryK) = s5.readU64 (lp + LegOff.entryK) := fun j hj =>
    memEqOutside_leg_fields_eq hfS hj hM56 fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hMFS (hm.inSpan_sub (by decide) h) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)))
        (fun h => spansDisj_contra hLS (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hIdxSell h)) (hfS.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfS hj hx)))
  have hOthL1_7 : ∀ j : UInt64, j.toNat < 8 → j ≠ slotSell →
      let lp := Program.legPtrAt fLData j
      s7.readU8 (lp + LegOff.active) = s1.readU8 (lp + LegOff.active) ∧
      s7.readU8 (lp + LegOff.side) = s1.readU8 (lp + LegOff.side) ∧
      s7.readU64 (lp + LegOff.marketId) = s1.readU64 (lp + LegOff.marketId) ∧
      s7.readU64 (lp + LegOff.rawBasis) = s1.readU64 (lp + LegOff.rawBasis) ∧
      s7.readU64 (lp + LegOff.entryK) = s1.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := hOthL12 j hj hne; have p2 := hLegL23 j hj; have p3 := accMem_preserves_leg_fields hfL hj hA35
    have p4 := memEqOutside_leg_fields_eq hfL hj hM56 fun x hx hr =>
      hr.elim (fun h => spansDisj_contra hMFL (hm.inSpan_sub (by decide) h) (hfL.inSpan_sub (by decide) (legPtrAt_inSpan_legs hfL hj hx)))
        (fun h => not_inSpan_of_spansDisjoint (legPtrAt_disj_slots hfL hj hIdxSell hne) h hx)
    have p5 := hLegL67 j hj
    exact ⟨p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1))), p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1))),
      p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1))), p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1))),
      p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)))⟩
  have hOthS2_B : ∀ j : UInt64, j.toNat < 8 → j ≠ slotBuy →
      let lp := Program.legPtrAt fSData j
      sBody.readU8 (lp + LegOff.active) = s2.readU8 (lp + LegOff.active) ∧
      sBody.readU8 (lp + LegOff.side) = s2.readU8 (lp + LegOff.side) ∧
      sBody.readU64 (lp + LegOff.marketId) = s2.readU64 (lp + LegOff.marketId) ∧
      sBody.readU64 (lp + LegOff.rawBasis) = s2.readU64 (lp + LegOff.rawBasis) ∧
      sBody.readU64 (lp + LegOff.entryK) = s2.readU64 (lp + LegOff.entryK) := fun j hj hne => by
    have p1 := hOthS23 j hj hne; have p2 := accMem_preserves_leg_fields hfS hj hA35; have p3 := hLegS56 j hj
    have p4 := hLegS67 j hj; have p5 := hOthS7_B j hj hne
    exact ⟨p5.1.trans (p4.1.trans (p3.1.trans (p2.1.trans p1.1))), p5.2.1.trans (p4.2.1.trans (p3.2.1.trans (p2.2.1.trans p1.2.1))),
      p5.2.2.1.trans (p4.2.2.1.trans (p3.2.2.1.trans (p2.2.2.1.trans p1.2.2.1))), p5.2.2.2.1.trans (p4.2.2.2.1.trans (p3.2.2.2.1.trans (p2.2.2.2.1.trans p1.2.2.2.1))),
      p5.2.2.2.2.trans (p4.2.2.2.2.trans (p3.2.2.2.2.trans (p2.2.2.2.2.trans p1.2.2.2.2)))⟩
  have hSideL6a : s6a.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = targetSide := by
    have hIn1 : inSpan (Program.legPtrAt fLData slotSell + LegOff.side) 1 (Program.legPtrAt fLData slotSell + LegOff.side) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    have h1 : s6a.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) = s5.readU8 (Program.legPtrAt fLData slotSell + LegOff.side) := by
      rw [wSell]
      exact mem_writeU64_outside_span s5 _ _ _ (hLpSell.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
        (spanValid_field_disj hLpSell (by decide) (by decide) (by decide) hIn1)
    rw [h1]
    exact (accMem_preserves_leg_fields hfL hIdxSell hA35).2.1.trans ((hLegL23 slotSell hIdxSell).2.1.trans (hSL12.trans (hSideSell1.trans hSideSell0)))
  have hEKL6a : s6a.readU64 (Program.legPtrAt fLData slotSell + LegOff.entryK) = s1.readU64 (mData + kOff) := by
    have h1 : s6a.readU64 (Program.legPtrAt fLData slotSell + LegOff.entryK) = s5.readU64 (Program.legPtrAt fLData slotSell + LegOff.entryK) := by
      rw [wSell]
      exact readU64_eq_of_memEqRange (hLpSell.off_noWrap (off := LegOff.entryK) (w := 8) (by decide) (by decide)).2.1 fun x hx =>
        mem_writeU64_outside_span s5 _ x _ (hLpSell.off_noWrap (off := LegOff.rawBasis) (w := 8) (by decide) (by decide)).2.1
          (spanValid_field_disj hLpSell (by decide) (by decide) (by decide) hx)
    rw [h1]
    have hEK2 := hEKL12 (by rw [hSideSell1, hSideSell0]; exact hTgtNeFl) hRSellPos1
    rw [hSideSell1, hSideSell0, hTgtK] at hEK2
    exact (accMem_preserves_leg_fields hfL hIdxSell hA35).2.2.2.2.trans ((hLegL23 slotSell hIdxSell).2.2.2.2.trans hEK2)
  have hLossLZero7 : svmLegLossAt mData fLData slotSell s7 = 0 := by
    by_cases hC : (s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer == 0) = true
    · exact svmLegLossAt_zero_of_side_flat ((hLegL67 slotSell hIdxSell).2.1.trans (hClrL hC))
    · apply svmLegLossAt_zero_of_entryK_eq
      rw [(hLegL67 slotSell hIdxSell).2.1, (hLegL67 slotSell hIdxSell).2.2.2.2, hEKL6, hEKL6a, hNoClrL hC, hSideL6a, hTgtK]
      dsimp only [kOff]; split
      · rw [hMkt0_7 MktOff.kLong (Or.inr (Or.inl rfl)), hMkt01 MktOff.kLong (by decide)]
      · rw [hMkt0_7 MktOff.kShort (Or.inr (Or.inr (Or.inl rfl))), hMkt01 MktOff.kShort (by decide)]
  refine ⟨sBody, hMemLog, hQtyPos, hModeEq.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))),
    fun _ hNe => ?_, fun hCl => ?_, fun hCl => ?_,
    lossL, lossS, 0, fee, spL, spS, Nat.zero_le _, hFeeLe, by omega, hSpLe,
    by have := accMem_preserves_totalCap hfL hA35; omega,
    by have := accMem_preserves_totalCap hfS hA35; omega,
    fun _ => by rw [← hSumL01]; exact svmLegLossAt_le_sum hIdxSell,
    fun _ => by rw [← hSumS01, ← hSumS12]; exact svmLegLossAt_le_sum hIdxBuy,
    fun _ => ?_, fun hCl => ?_⟩
  · have hC := hClamp (fun h => hNe (by rw [h]; rfl))
    rw [hMkt0_7 MktOff.markPrice (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        hMkt0_7 MktOff.maxMoveBps (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))] at hC; exact hC
  · exact hClL7_B (svmPflLegsClean_of_single_slot (hClL01 hCl)
      (fun j hj hne => by have p := hOthL1_7 j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR0 => by
        have hRS6a : s6a.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) =
            s3.readU64 (Program.legPtrAt fLData slotSell + LegOff.rawBasis) - rawXfer := by rw [wSell, SvmState.readU64_writeU64_same]
        have hREq := (hLegL67 slotSell hIdxSell).2.2.2.1.trans (hRL6.trans hRS6a)
        rw [(hLegL67 slotSell hIdxSell).2.1]; exact hClrL (beq_iff_eq.mpr (by rw [← hREq]; exact hR0))))
  · exact svmPflLegsClean_of_single_slot (hClS12 (hClS01 hCl))
      (fun j hj hne => by have p := hOthS2_B j hj hne; exact ⟨p.1, p.2.1, p.2.2.2.1⟩)
      (fun _ hR => absurd hR hRawSPos)
  · have hSumB := svmPflMktLossSum_single_slot_zero hIdxSell (fun j hj hne => by
      have p1 := hOthL1_7 j hj hne; have p2 := hOthL7_B j hj hne
      exact svmLegLossAt_eq_of_fields
        (by rw [hMkt7_B _ (Or.inl rfl), hMkt0_7 _ (Or.inl rfl), hMkt01 _ (by decide)])
        (by rw [hMkt7_B _ (Or.inr (Or.inl rfl)), hMkt0_7 _ (Or.inr (Or.inl rfl)), hMkt01 _ (by decide)])
        (by rw [hMkt7_B _ (Or.inr (Or.inr rfl)), hMkt0_7 _ (Or.inr (Or.inr (Or.inl rfl))), hMkt01 _ (by decide)])
        (p2.1.trans p1.1) (p2.2.1.trans p1.2.1) (p2.2.2.1.trans p1.2.2.1) (p2.2.2.2.1.trans p1.2.2.2.1) (p2.2.2.2.2.trans p1.2.2.2.2))
      (hZL7_B hLossLZero7)
    omega
  · have hZ : svmLegLossAt mData fSData slotBuy sBody = 0 := hLossSB <| by
      by_cases hFl : (s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) == SIDE_FLAT) = true
      · exact Or.inl hFl
      · have hNeFl1 : s1.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) ≠ SIDE_FLAT := fun h => hFl (beq_iff_eq.mpr h)
        have hTgtEq : (if mode = 2 then SIDE_LONG else SIDE_SHORT) = targetSide := by
          dsimp only [targetSide]; by_cases hm2 : mode = 2 <;> simp [hm2]
        have hSideS2 : s2.readU8 (Program.legPtrAt fSData slotBuy + LegOff.side) = targetSide :=
          (hLegS12 slotBuy hIdxBuy).2.1.trans (hSideBuyB.elim (fun h => absurd h hNeFl1) (fun h => h.trans hTgtEq))
        have hRPos2 : 0 < (s2.readU64 (Program.legPtrAt fSData slotBuy + LegOff.rawBasis)).toNat := by
          by_cases h0 : (s2.readU64 (Program.legPtrAt fSData slotBuy + LegOff.rawBasis)).toNat = 0
          · exact absurd (hSideS2.symm.trans (hClS12 (hClS01 hCl) slotBuy hIdxBuy (by rw [hActBuy2]; exact hActBuy1) (UInt64.toNat_inj.mp h0))) hTgtNeFl
          · omega
        have hEK3 := hEKS23 (by rw [hSideS2]; exact hTgtNeFl) hRPos2
        rw [hSideS2, hTgtK] at hEK3
        refine Or.inr ⟨?_, ?_⟩
        · rw [(hLegS67 slotBuy hIdxBuy).2.1, (hLegS56 slotBuy hIdxBuy).2.1, (accMem_preserves_leg_fields hfS hIdxBuy hA35).2.1, hSS23, hSideS2]
        · rw [(hLegS67 slotBuy hIdxBuy).2.2.2.2, (hLegS56 slotBuy hIdxBuy).2.2.2.2, (accMem_preserves_leg_fields hfS hIdxBuy hA35).2.2.2.2, hEK3]
          dsimp only [kOff]; split
          · rw [hMkt0_7 MktOff.kLong (Or.inr (Or.inl rfl)), hMkt12.2.1, hMkt01 MktOff.kLong (by decide)]
          · rw [hMkt0_7 MktOff.kShort (Or.inr (Or.inr (Or.inl rfl))), hMkt12.2.2.1, hMkt01 MktOff.kShort (by decide)]
    have hSumB := svmPflMktLossSum_single_slot_zero hIdxBuy (fun j hj hne => by
      have p := hOthS2_B j hj hne
      exact svmLegLossAt_eq_of_fields
        (by rw [hMkt7_B _ (Or.inl rfl), hMkt0_7 _ (Or.inl rfl), hMkt12.1, hMkt01 _ (by decide)])
        (by rw [hMkt7_B _ (Or.inr (Or.inl rfl)), hMkt0_7 _ (Or.inr (Or.inl rfl)), hMkt12.2.1, hMkt01 _ (by decide)])
        (by rw [hMkt7_B _ (Or.inr (Or.inr rfl)), hMkt0_7 _ (Or.inr (Or.inr (Or.inl rfl))), hMkt12.2.2.1, hMkt01 _ (by decide)])
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) hZ
    omega

/-- **Item 2 Standalone Capital/Fee/Spread/Loss Spec for `Program.tradeCore`** (`mode ∈ {0,1,2,3}`). -/
theorem kernel_tradeCore_cap_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 720)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCoreCapPost mData fLData fSData
      (s.readU8 (argsPtr + 8))
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' := by
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hQtyB, hok⟩ := bind_require_ok hok
  have hQtyPos : 0 < (s.readU64 (argsPtr + 16)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQtyB)
  have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s sClk (hSp.mono (by omega)) hClk
  have hSpClk : StackRoom sClk 680 := hStClk.room_after (need := 680) hSp
  have hok := bind_loadU64_ok hok
  have hSt0Eq : sClk.readU8 (mData + MktOff.status) = s.readU8 (mData + MktOff.status) :=
    memEqOutside_acc_readU8_eq hm (by decide) hAccClk
  -- Helper: wrap `s → sClk → sBody → s'` via `AccMemUnchanged` (`getClockSlot`) and `log64`!
  have hLift : ∀ {m : UInt8} {aw : UInt8} {sBody : SvmState},
      TradeCoreCapPost mData fLData fSData m (s.readU64 (argsPtr + 16)).toNat (s.readU64 (argsPtr + 24)).toNat aw sClk sBody →
      s'.mem = sBody.mem →
      TradeCoreCapPost mData fLData fSData m (s.readU64 (argsPtr + 16)).toNat (s.readU64 (argsPtr + 24)).toNat aw s s' := by
    intro m aw sBody hCap hMemEq
    have hRd64Eq : ∀ p, s'.readU64 p = sBody.readU64 p := fun p => by
      unfold SvmState.readU64 SvmState.readU32; simp [hMemEq]
    have hRd8Eq : ∀ p, s'.readU8 p = sBody.readU8 p := fun p => by unfold SvmState.readU8; simp [hMemEq]
    have hCapL' : svmPflTotalCap fLData s' = svmPflTotalCap fLData sBody := by unfold svmPflTotalCap; rw [hRd64Eq, hRd64Eq]
    have hCapS' : svmPflTotalCap fSData s' = svmPflTotalCap fSData sBody := by unfold svmPflTotalCap; rw [hRd64Eq, hRd64Eq]
    have hSumL' : svmPflMktLossSum mData fLData s' = svmPflMktLossSum mData fLData sBody :=
      svmPflMktLossSum_eq_of_slots fun j _ => svmLegLossAt_eq_of_fields (hRd64Eq _) (hRd64Eq _) (hRd64Eq _) (hRd8Eq _) (hRd8Eq _) (hRd64Eq _) (hRd64Eq _) (hRd64Eq _)
    have hSumS' : svmPflMktLossSum mData fSData s' = svmPflMktLossSum mData fSData sBody :=
      svmPflMktLossSum_eq_of_slots fun j _ => svmLegLossAt_eq_of_fields (hRd64Eq _) (hRd64Eq _) (hRd64Eq _) (hRd8Eq _) (hRd8Eq _) (hRd64Eq _) (hRd64Eq _) (hRd64Eq _)
    have hCl' : ∀ fX, SvmPflLegsClean fX sBody → SvmPflLegsClean fX s' := fun fX h i hi hA hR => by
      rw [hRd8Eq]; exact h i hi (by rw [← hRd8Eq]; exact hA) (by rw [← hRd64Eq]; exact hR)
    unfold TradeCoreCapPost at hCap ⊢
    rw [memEqOutside_acc_readU64_eq hm (by decide) hAccClk,
        memEqOutside_acc_readU64_eq hm (by decide) hAccClk,
        memEqOutside_acc_readU64_eq hm (by decide) hAccClk] at hCap
    rcases hCap with ⟨hq, hm', hcl, hClL, hClS, sL, sS, fL, fS, spL, spS, hfL', hfS', hRew, hSp', hCL, hCS, hLeL, hLeS, hTelL, hTelS⟩
    refine ⟨hq, hm', hcl, fun h => hCl' fLData (hClL (accMem_preserves_clean hfL hAccClk h)),
      fun h => hCl' fSData (hClS (accMem_preserves_clean hfS hAccClk h)),
      sL, sS, fL, fS, spL, spS, hfL', hfS', ?_, hSp', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hRd64Eq]; rw [memEqOutside_acc_readU64_eq hm (by decide) hAccClk] at hRew; exact hRew
    · rw [hCapL']; rw [accMem_preserves_totalCap hfL hAccClk] at hCL; exact hCL
    · rw [hCapS']; rw [accMem_preserves_totalCap hfS hAccClk] at hCS; exact hCS
    · intro h; rw [← accMem_preserves_lossSum hm hfL hAccClk]
      exact hLeL (h.elim Or.inl (fun h2 => Or.inr (accMem_preserves_clean hfL hAccClk h2)))
    · intro h; rw [← accMem_preserves_lossSum hm hfS hAccClk]
      exact hLeS (h.elim Or.inl (fun h2 => Or.inr (accMem_preserves_clean hfS hAccClk h2)))
    · intro h; rw [hSumL', ← accMem_preserves_lossSum hm hfL hAccClk]
      exact hTelL (accMem_preserves_clean hfL hAccClk h)
    · intro h; rw [hSumS', ← accMem_preserves_lossSum hm hfS hAccClk]
      exact hTelS (accMem_preserves_clean hfS hAccClk h)
  by_cases hM0 : (s.readU8 (argsPtr + 8) == 0) = true
  · have hEq0 : s.readU8 (argsPtr + 8) = 0 := beq_iff_eq.mp hM0
    simp only [hM0, ↓reduceIte] at hok
    rw [hEq0, ← hSt0Eq] at hok
    rcases tradeCore_mode0_cap_spec hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSpClk hQtyPos hok with ⟨sBody, hMemLog, hC⟩
    rw [hEq0]
    have hC' : TradeCoreCapPost mData fLData fSData 0 (s.readU64 (argsPtr + 16)).toNat
        (s.readU64 (argsPtr + 24)).toNat (s.readU8 (argsPtr + 9)) sClk sBody := by
      rcases hC with ⟨hq, hm', hcl, hRest⟩
      exact ⟨hq, hm', fun _ hNe => hcl (Or.inl (Or.inl rfl)) hNe, hRest⟩
    exact hLift hC' hMemLog
  · simp only [hM0, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hM1 : (s.readU8 (argsPtr + 8) == 1) = true
    · have hEq1 : s.readU8 (argsPtr + 8) = 1 := beq_iff_eq.mp hM1
      simp only [hM1, ↓reduceIte] at hok
      rw [hEq1, ← hSt0Eq] at hok
      rcases tradeCore_mode1_cap_spec hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSpClk hQtyPos hok with ⟨sBody, hMemLog, hC⟩
      rw [hEq1]; exact hLift hC hMemLog
    · simp only [hM1, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hM23 : (s.readU8 (argsPtr + 8) == 2 || s.readU8 (argsPtr + 8) == 3) = true
      · simp only [hM23, ↓reduceIte] at hok
        rw [← hSt0Eq] at hok
        simp only [Bool.or_eq_true, beq_iff_eq] at hM23
        rcases tradeCore_mode23_cap_spec hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSpClk hQtyPos hM23 hok with ⟨sBody, hMemLog, hC⟩
        exact hLift hC hMemLog
      · simp only [hM23, Bool.false_eq_true, ↓reduceIte] at hok
        rw [bind_ok_iff] at hok; rcases hok with ⟨_, _, hf, _⟩
        unfold SolanaM.fail at hf; cases hf

/-- Helper: reading low byte of a `writeU64 p v` yields `v.toUInt8` when `p + 8 ≤ 2^64`. -/
private theorem readU8_writeU64_same (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 p v).readU8 p = v.toUInt8 := by
  have hNe : ∀ k : UInt64, 0 < k.toNat → k.toNat < 8 → p + k ≠ p := fun k hk1 hk2 heq => by
    have hAdd : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    have hNat := congrArg UInt64.toNat heq; rw [hAdd] at hNat; omega
  have hNe41 : p + 4 + 1 ≠ p := by
    have : p + 4 + 1 = p + 5 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 5 (by decide) (by decide)
  have hNe42 : p + 4 + 2 ≠ p := by
    have : p + 4 + 2 = p + 6 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 6 (by decide) (by decide)
  have hNe421 : p + 4 + 2 + 1 ≠ p := by
    have : p + 4 + 2 + 1 = p + 7 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    rw [this]; exact hNe 7 (by decide) (by decide)
  have hNe21 : p + 2 + 1 ≠ p := by
    have : p + 2 + 1 = p + 3 := by rw [UInt64.add_assoc]; rfl
    rw [this]; exact hNe 3 (by decide) (by decide)
  unfold SvmState.readU8 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [beq_eq_false_iff_ne.mpr (hNe 1 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 2 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr (hNe 4 (by decide) (by decide)).symm,
    beq_eq_false_iff_ne.mpr hNe41.symm, beq_eq_false_iff_ne.mpr hNe42.symm,
    beq_eq_false_iff_ne.mpr hNe421.symm, beq_eq_false_iff_ne.mpr hNe21.symm,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  change ((v.toNat % 2 ^ 32) % 2 ^ 16) % 2 ^ 8 = v.toNat % 2 ^ 8
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 16), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)]

/-- Helper: reading `mData.{marketId, kLong, kShort, markPrice, tradeFeeBps, maxMoveBps}` is preserved by
    `TradeCoreCorePost` (via `TradeCoreFootprint.preserves_mkt_readU64`). -/
private theorem tradeCoreCorePost_preserves_mkt_cfg {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hCore : TradeCoreCorePost dData mData fLData fSData n s s') :
    s'.readU64 (mData + MktOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
    s'.readU64 (mData + MktOff.kLong) = s.readU64 (mData + MktOff.kLong) ∧
    s'.readU64 (mData + MktOff.kShort) = s.readU64 (mData + MktOff.kShort) ∧
    s'.readU64 (mData + MktOff.markPrice) = s.readU64 (mData + MktOff.markPrice) ∧
    s'.readU64 (mData + MktOff.tradeFeeBps) = s.readU64 (mData + MktOff.tradeFeeBps) ∧
    s'.readU64 (mData + MktOff.maxMoveBps) = s.readU64 (mData + MktOff.maxMoveBps) :=
  ⟨TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.1,
   TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.1,
   TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.1,
   TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.1,
   TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.1,
   TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hCore.1⟩

/-- Stack-local `writeU64` within `[subArgs, subArgs + 40)` preserves account memory. -/
private theorem netted_stackStore64 (subArgs off v : UInt64) (st : SvmState)
    (hSub : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat) (hFit : off.toNat + 8 ≤ 40) :
    AccMemUnchanged st (st.writeU64 (subArgs + off) v) := fun x hx => by
  have hHi := STACK_MEM_HI.toNat_lt
  have hAdd : (subArgs + off).toNat = subArgs.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hNW : (subArgs + off).toNat + 8 ≤ 2 ^ 64 := by omega
  exact mem_writeU64_outside_span st (subArgs + off) x v hNW fun hin =>
    hx (by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)

/-- Stack-local `writeU8` within `[subArgs, subArgs + 40)` preserves account memory. -/
private theorem netted_stackStore8 (subArgs off : UInt64) (v : UInt8) (st : SvmState)
    (hSub : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat) (hFit : off.toNat + 1 ≤ 40) :
    AccMemUnchanged st (st.writeU8 (subArgs + off) v) := fun x hx => by
  have hHi := STACK_MEM_HI.toNat_lt
  have hAdd : (subArgs + off).toNat = subArgs.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact mem_writeU8_outside st (subArgs + off) x v fun hin =>
    hx (by unfold inSpan at hin; have : (1 : UInt64).toNat = 1 := rfl; omega)

/-- Stack-local `writeU64` at `subArgs + o` (`o + 8 ≤ 24`) preserves `readU64 (subArgs + 24)`. -/
private theorem netted_writeDisj24 (subArgs : UInt64) (hSub : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (st : SvmState) (o v : UInt64) (ho : o.toNat + 8 ≤ 24) :
    (st.writeU64 (subArgs + o) v).readU64 (subArgs + 24) = st.readU64 (subArgs + 24) := by
  have hHi := STACK_MEM_HI.toNat_lt
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAdd24 : (subArgs + 24).toNat = subArgs.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hAddO : (subArgs + o).toNat = subArgs.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  exact readU64_eq_of_memEqRange (by omega) fun x hx =>
    mem_writeU64_outside_span st _ x v (by omega) fun h => by
      unfold inSpan at hx h; omega

/-- Stack-local `writeU8` at `subArgs + 9` preserves `readU64 (subArgs + 24)`. -/
private theorem netted_write8Disj24 (subArgs : UInt64) (hSub : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (st : SvmState) (v : UInt8) :
    (st.writeU8 (subArgs + 9) v).readU64 (subArgs + 24) = st.readU64 (subArgs + 24) := by
  have hHi := STACK_MEM_HI.toNat_lt
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hAdd24 : (subArgs + 24).toNat = subArgs.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hAdd9 : (subArgs + 9).toNat = subArgs.toNat + 9 := u64_add_toNat_noWrap (by omega)
  exact readU64_eq_of_memEqRange (by omega) fun x hx =>
    mem_writeU8_outside st _ x v fun h => by
      unfold inSpan at hx h; omega

/-- Per-phase capital/fee/spread/loss summary for Mode 4 (`tradeNettedCore`) composition. -/
private def NettedPhaseSummary (mData fBuyer fSeller : Ptr) (execPrice : UInt64) (allowWide : UInt8)
    (markP feeBps maxMoveBps : Nat) (st1 st2 : SvmState) (q : Nat) (isFeePhase isWide1 : Bool) : Prop :=
  (0 < q → (isWide1 = false ∨ allowWide = 0) → execPrice.toNat ≠ 0 →
    natAbsDiff execPrice.toNat markP ≤ mulDivNat markP maxMoveBps BPS_DEN.toNat) ∧
  (SvmPflLegsClean fBuyer st1 → SvmPflLegsClean fBuyer st2) ∧
  (SvmPflLegsClean fSeller st1 → SvmPflLegsClean fSeller st2) ∧
  (st1.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (st2.readU64 (mData + MktOff.rewardAccrued)).toNat ∧
  ∃ lB lS fB fS spB spS : Nat,
    fB ≤ (if isFeePhase then marginReqNat q markP feeBps else 0) ∧
    fS ≤ (if isFeePhase then marginReqNat q markP feeBps else 0) ∧
    fB + fS = (st2.readU64 (mData + MktOff.rewardAccrued)).toNat - (st1.readU64 (mData + MktOff.rewardAccrued)).toNat ∧
    spB + spS ≤ (if q = 0 ∨ execPrice.toNat = 0 ∨ execPrice.toNat = markP then 0
      else mulDivCeilNat q (natAbsDiff execPrice.toNat markP) POS_SCALE.toNat) ∧
    svmPflTotalCap fBuyer st1 ≤ svmPflTotalCap fBuyer st2 + lB + fB + spB ∧
    svmPflTotalCap fSeller st1 ≤ svmPflTotalCap fSeller st2 + lS + fS + spS ∧
    (SvmPflLegsClean fBuyer st1 → lB + svmPflMktLossSum mData fBuyer st2 ≤ svmPflMktLossSum mData fBuyer st1) ∧
    (SvmPflLegsClean fSeller st1 → lS + svmPflMktLossSum mData fSeller st2 ≤ svmPflMktLossSum mData fSeller st1)

private theorem netted_phase_zero (mData fBuyer fSeller execPrice : UInt64) (allowWide : UInt8)
    (markP feeBps maxMoveBps : Nat) (st : SvmState) (fp w1 : Bool) :
    NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st st 0 fp w1 :=
  ⟨fun h0 => absurd h0 (by omega), id, id, Nat.le_refl _,
   0, 0, 0, 0, 0, 0, Nat.zero_le _, Nat.zero_le _, by omega, Nat.zero_le _, by omega, by omega,
   fun _ => by omega, fun _ => by omega⟩

private theorem netted_phase_acc {mData fBuyer fSeller execPrice : UInt64} {allowWide : UInt8}
    {markP feeBps maxMoveBps q : Nat} {fp w1 : Bool} {st1 st2 : SvmState}
    (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hAcc : AccMemUnchanged st1 st2)
    (hP : NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st1 st1 q fp w1) :
    NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st1 st2 q fp w1 := by
  rcases hP with ⟨hcl, _, _, _, lB, lS, fB, fS, spB, spS, hfB', hfS', hRew, hSp', hCB, hCS, hTB, hTS⟩
  have hRewEq : st2.readU64 (mData + MktOff.rewardAccrued) = st1.readU64 (mData + MktOff.rewardAccrued) :=
    memEqOutside_acc_readU64_eq hm (by decide) hAcc
  refine ⟨hcl, accMem_preserves_clean hfB hAcc, accMem_preserves_clean hfS hAcc, by rw [hRewEq]; exact Nat.le_refl _,
    lB, lS, fB, fS, spB, spS, hfB', hfS', by rw [hRewEq]; exact hRew, hSp',
    by rw [accMem_preserves_totalCap hfB hAcc]; exact hCB,
    by rw [accMem_preserves_totalCap hfS hAcc]; exact hCS,
    fun h => by rw [accMem_preserves_lossSum hm hfB hAcc]; exact hTB h,
    fun h => by rw [accMem_preserves_lossSum hm hfS hAcc]; exact hTS h⟩

private theorem netted_phase_preAcc {mData fBuyer fSeller execPrice : UInt64} {allowWide : UInt8}
    {markP feeBps maxMoveBps q : Nat} {fp w1 : Bool} {st0 st1 st2 : SvmState}
    (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hAcc : AccMemUnchanged st0 st1)
    (hP : NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st1 st2 q fp w1) :
    NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st0 st2 q fp w1 := by
  rcases hP with ⟨hcl, hClB, hClS, hRewM, lB, lS, fB, fS, spB, spS, hfB', hfS', hRew, hSp', hCB, hCS, hTB, hTS⟩
  have hRewEq : st1.readU64 (mData + MktOff.rewardAccrued) = st0.readU64 (mData + MktOff.rewardAccrued) :=
    memEqOutside_acc_readU64_eq hm (by decide) hAcc
  refine ⟨hcl, fun h => hClB (accMem_preserves_clean hfB hAcc h),
    fun h => hClS (accMem_preserves_clean hfS hAcc h), by rw [← hRewEq]; exact hRewM,
    lB, lS, fB, fS, spB, spS, hfB', hfS', by rw [← hRewEq]; exact hRew, hSp',
    by rw [← accMem_preserves_totalCap hfB hAcc]; exact hCB,
    by rw [← accMem_preserves_totalCap hfS hAcc]; exact hCS,
    fun h => by rw [← accMem_preserves_lossSum hm hfB hAcc]; exact hTB (accMem_preserves_clean hfB hAcc h),
    fun h => by rw [← accMem_preserves_lossSum hm hfS hAcc]; exact hTS (accMem_preserves_clean hfS hAcc h)⟩

private theorem netted_cap_to_phase {mData fBuyer fSeller execPrice : UInt64} {allowWide m aw : UInt8}
    {markP feeBps maxMoveBps q : Nat} {fp w1 : Bool} {st1 st2 : SvmState}
    (hCfg : m = 1 ∧ fp = false ∧ w1 = true ∧ aw = allowWide ∨ (m = 0 ∨ m = 2 ∨ m = 3) ∧ fp = true ∧ w1 = false)
    (hMP : (st1.readU64 (mData + MktOff.markPrice)).toNat = markP)
    (hFB : (st1.readU64 (mData + MktOff.tradeFeeBps)).toNat = feeBps)
    (hMM : (st1.readU64 (mData + MktOff.maxMoveBps)).toNat = maxMoveBps)
    (hRewM : (st1.readU64 (mData + MktOff.rewardAccrued)).toNat ≤ (st2.readU64 (mData + MktOff.rewardAccrued)).toNat)
    (hCap : TradeCoreCapPost mData fBuyer fSeller m q execPrice.toNat aw st1 st2) :
    NettedPhaseSummary mData fBuyer fSeller execPrice allowWide markP feeBps maxMoveBps st1 st2 q fp w1 := by
  unfold TradeCoreCapPost at hCap; rw [hMP, hFB, hMM] at hCap
  rcases hCap with ⟨hq, _, hcl, hClB, hClS, lB, lS, fB, fS, spB, spS, hfB', hfS', hRew, hSp', hCB, hCS, _, _, hTB, hTS⟩
  have hMNot4 : m ≠ 4 := by rcases hCfg with ⟨rfl, _⟩ | ⟨rfl | rfl | rfl, _⟩ <;> decide
  unfold maxTradeSpreadNat at hSp'; simp only [hMNot4, ↓reduceIte] at hSp'
  refine ⟨fun _ hW hNe => ?_, hClB, hClS, hRewM, lB, lS, fB, fS, spB, spS, ?_, ?_, hRew, ?_, hCB, hCS, hTB, hTS⟩
  · rcases hCfg with ⟨rfl, _, rfl, rfl⟩ | ⟨h023, _, _⟩
    · rcases hW with hF | hAw0
      · cases hF
      · exact hcl (Or.inr ⟨Or.inl rfl, hAw0⟩) hNe
    · exact hcl (Or.inl h023) hNe
  · rcases hCfg with ⟨rfl, rfl, _⟩ | ⟨h023, rfl, _⟩
    · unfold maxTradeFeeNat at hfB'; simp only [↓reduceIte] at hfB' ⊢; exact hfB'
    · have hMNot1 : m ≠ 1 := by rcases h023 with rfl | rfl | rfl <;> decide
      unfold maxTradeFeeNat at hfB'; simp only [hMNot1, hMNot4, ↓reduceIte] at hfB' ⊢; exact hfB'
  · rcases hCfg with ⟨rfl, rfl, _⟩ | ⟨h023, rfl, _⟩
    · unfold maxTradeFeeNat at hfS'; simp only [↓reduceIte] at hfS' ⊢; exact hfS'
    · have hMNot1 : m ≠ 1 := by rcases h023 with rfl | rfl | rfl <;> decide
      unfold maxTradeFeeNat at hfS'; simp only [hMNot1, hMNot4, ↓reduceIte] at hfS' ⊢; exact hfS'
  · by_cases h0 : q = 0
    · omega
    · simp only [h0, false_or]; exact hSp'

private theorem netted_combine_phases {mData fBuyer fSeller qty execPrice : UInt64} {allowWide : UInt8}
    {s s3 sA sB s' : SvmState} {q1 q2 q3 : Nat}
    (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hQtyPos : 0 < qty.toNat) (hA03 : AccMemUnchanged s s3)
    (hSum : q1 + q2 + q3 = qty.toNat)
    (h1 : NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
      (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat (s.readU64 (mData + MktOff.maxMoveBps)).toNat s3 sA q1 false true)
    (h2 : NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
      (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat (s.readU64 (mData + MktOff.maxMoveBps)).toNat sA sB q2 true false)
    (h3 : NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
      (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat (s.readU64 (mData + MktOff.maxMoveBps)).toNat sB s' q3 true false) :
    TradeCoreCapPost mData fBuyer fSeller 4 qty.toNat execPrice.toNat allowWide s s' := by
  have h1' := netted_phase_preAcc hm hfB hfS hA03 h1
  rcases h1' with ⟨hcl1, hClB1, hClS1, hRM1, lB1, lS1, fB1, fS1, spB1, spS1, hfB1, hfS1, hR1, hSp1, hCB1, hCS1, hTB1, hTS1⟩
  rcases h2 with ⟨hcl2, hClB2, hClS2, hRM2, lB2, lS2, fB2, fS2, spB2, spS2, hfB2, hfS2, hR2, hSp2, hCB2, hCS2, hTB2, hTS2⟩
  rcases h3 with ⟨hcl3, hClB3, hClS3, hRM3, lB3, lS3, fB3, fS3, spB3, spS3, hfB3, hfS3, hR3, hSp3, hCB3, hCS3, hTB3, hTS3⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hfB1 hfS1
  simp only [↓reduceIte] at hfB2 hfS2 hfB3 hfS3
  refine ⟨hQtyPos, Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun hCond hNe => ?_,
    fun h => hClB3 (hClB2 (hClB1 h)), fun h => hClS3 (hClS2 (hClS1 h)),
    lB1 + lB2 + lB3, lS1 + lS2 + lS3, fB1 + fB2 + fB3, fS1 + fS2 + fS3, spB1 + spB2 + spB3, spS1 + spS2 + spS3,
    ?_, ?_, by omega, ?_, by omega, by omega, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hAw0 : allowWide = 0 := by
      rcases hCond with (h | h | h) | ⟨_, h0⟩
      · cases h
      · cases h
      · cases h
      · exact h0
    by_cases hq1 : 0 < q1
    · exact hcl1 hq1 (Or.inr hAw0) hNe
    · by_cases hq2 : 0 < q2
      · exact hcl2 hq2 (Or.inl rfl) hNe
      · exact hcl3 (by omega) (Or.inl rfl) hNe
  · exact Nat.le_trans (by omega : fB1 + fB2 + fB3 ≤
        marginReqNat q2 (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat +
        marginReqNat q3 (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat)
      (marginReqNat_add_le_mode4 (markPrice := (s.readU64 (mData + MktOff.markPrice)).toNat)
        (bps := (s.readU64 (mData + MktOff.tradeFeeBps)).toNat) (by omega : q2 + q3 ≤ qty.toNat))
  · exact Nat.le_trans (by omega : fS1 + fS2 + fS3 ≤
        marginReqNat q2 (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat +
        marginReqNat q3 (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat)
      (marginReqNat_add_le_mode4 (markPrice := (s.readU64 (mData + MktOff.markPrice)).toNat)
        (bps := (s.readU64 (mData + MktOff.tradeFeeBps)).toNat) (by omega : q2 + q3 ≤ qty.toNat))
  · have hTri := maxTradeSpreadNat_tri_le (execPrice := execPrice.toNat) (markPrice := (s.readU64 (mData + MktOff.markPrice)).toNat) (by omega : q1 + q2 + q3 ≤ qty.toNat)
    have hBnd : ∀ (m : UInt8) (q : Nat), m ≠ 4 →
        (if q = 0 ∨ execPrice.toNat = 0 ∨ execPrice.toNat = (s.readU64 (mData + MktOff.markPrice)).toNat then 0
         else mulDivCeilNat q (natAbsDiff execPrice.toNat (s.readU64 (mData + MktOff.markPrice)).toNat) POS_SCALE.toNat) ≤
        maxTradeSpreadNat m q execPrice.toNat (s.readU64 (mData + MktOff.markPrice)).toNat := fun m q hm4 => by
      unfold maxTradeSpreadNat; simp only [hm4, ↓reduceIte]
      by_cases hE : execPrice.toNat = 0 ∨ execPrice.toNat = (s.readU64 (mData + MktOff.markPrice)).toNat
      · simp [hE]
      · by_cases hq : q = 0 <;> simp [hE, hq]
    have h1b := hBnd 1 q1 (by decide); have h2b := hBnd 2 q2 (by decide); have h3b := hBnd 0 q3 (by decide)
    omega
  · have hClean : SvmPflLegsClean fBuyer s := h.elim (fun hne => absurd rfl hne) id
    have t1 := hTB1 hClean; have t2 := hTB2 (hClB1 hClean); have t3 := hTB3 (hClB2 (hClB1 hClean)); omega
  · have hClean : SvmPflLegsClean fSeller s := h.elim (fun hne => absurd rfl hne) id
    have t1 := hTS1 hClean; have t2 := hTS2 (hClS1 hClean); have t3 := hTS3 (hClS2 (hClS1 hClean)); omega
  · have t1 := hTB1 h; have t2 := hTB2 (hClB1 h); have t3 := hTB3 (hClB2 (hClB1 h)); omega
  · have t1 := hTS1 h; have t2 := hTS2 (hClS1 h); have t3 := hTS3 (hClS2 (hClS1 h)); omega

/-- Mode 4 Phase 3 helper (`if rem2 > 0 then mode 0 tradeCore else pure ()`). -/
private theorem netted_phase3_cap
    {dData mData fBuyer fSeller subArgs execPrice rem2 : UInt64} {allowWide : UInt8} {s st s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSubBound : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hPst : TradeCoreCorePost dData mData fBuyer fSeller 1512 s st)
    (hSpSt : StackRoom st 720)
    (hExSt : st.readU64 (subArgs + 24) = execPrice)
    (hStep : (if rem2 > 0 then do
        storeU64 subArgs 8 0
        storeU64 subArgs 16 rem2
        Program.tradeCore dData mData fBuyer fSeller subArgs
      else pure ()) st = .ok () s') :
    NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
      (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat
      (s.readU64 (mData + MktOff.maxMoveBps)).toNat st s' rem2.toNat true false := by
  have hHi := STACK_MEM_HI.toNat_lt
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  by_cases hPos : rem2 > 0
  · simp only [hPos, ↓reduceIte] at hStep
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sa, hW1, hStep⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sb, hW2, hTC⟩; rw [storeU64_ok_iff] at hW2
    have hAw : AccMemUnchanged st sb := by
      have h1 : AccMemUnchanged st sa := by rw [hW1]; exact netted_stackStore64 subArgs 8 0 st hSubBound (by decide)
      have h2 : AccMemUnchanged sa sb := by rw [hW2]; exact netted_stackStore64 subArgs 16 rem2 sa hSubBound (by decide)
      exact h1.trans h2
    have hStW : StackStep st sb 0 := by
      have hSpEq : sb.stackSp = st.stackSp := by rw [hW2, hW1]; rfl
      unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hP0b := hPst.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPst.2.2.2.2.2.1 hPst.2.2.2.2.2.2.1 hAw hStW)
    have hCore := kernel_tradeCore_core_spec dData mData fBuyer fSeller subArgs sb s'
      hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (hStW.room_after (need := 720) hSpSt) hP0b.2.2.2.2.2.1 hP0b.2.2.2.2.2.2.1 hTC
    have hCap := kernel_tradeCore_cap_spec dData mData fBuyer fSeller subArgs sb s'
      hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (hStW.room_after (need := 720) hSpSt) hTC
    have hAdd16 : (subArgs + 16).toNat = subArgs.toNat + 16 := u64_add_toNat_noWrap (by omega)
    have hAdd8 : (subArgs + 8).toNat = subArgs.toNat + 8 := u64_add_toNat_noWrap (by omega)
    have hM8 : sb.readU8 (subArgs + 8) = 0 := by
      have hOut : sb.readU8 (subArgs + 8) = sa.readU8 (subArgs + 8) := by
        rw [hW2]; exact mem_writeU64_outside_span sa _ _ _ (by omega) fun h => by unfold inSpan at h; omega
      rw [hOut, hW1, readU8_writeU64_same _ _ _ (by omega)]; rfl
    have hQ16 : sb.readU64 (subArgs + 16) = rem2 := by rw [hW2, SvmState.readU64_writeU64_same]
    have hE24 : sb.readU64 (subArgs + 24) = execPrice := by
      rw [hW2, netted_writeDisj24 subArgs hSubBound _ 16 rem2 (by decide), hW1, netted_writeDisj24 subArgs hSubBound _ 8 0 (by decide), hExSt]
    rw [hM8, hQ16, hE24] at hCap
    have hCfg := tradeCoreCorePost_preserves_mkt_cfg hd hm hfB hfS hDM hMFB hMFS hP0b
    exact netted_phase_preAcc hm hfB hfS hAw (netted_cap_to_phase (Or.inr ⟨Or.inl rfl, rfl, rfl⟩)
      (by rw [hCfg.2.2.2.1]) (by rw [hCfg.2.2.2.2.1]) (by rw [hCfg.2.2.2.2.2]) hCore.2.2.2.1.2.2.2.2.2.1 hCap)
  · simp only [hPos, ↓reduceIte, pure_ok_iff] at hStep; rcases hStep with ⟨_, hs'⟩; subst s'
    have hR0 : rem2.toNat = 0 := by have : ¬ (0 < rem2.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
    rw [hR0]; exact netted_phase_zero mData fBuyer fSeller execPrice allowWide _ _ _ st true false

/-- Mode 4 Phase 2 + Phase 3 helper (optional Mode 2/3 hand-off followed by optional Mode 0). -/
private theorem netted_phase23_cap
    {dData mData fBuyer fSeller subArgs execPrice rem1 : UInt64} {allowWide : UInt8} {s st s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSubBound : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hPst : TradeCoreCorePost dData mData fBuyer fSeller 776 s st)
    (hSpSt : StackRoom st 1456)
    (hSpLe : st.stackSp.toNat ≤ subArgs.toNat)
    (hExSt : st.readU64 (subArgs + 24) = execPrice)
    (hStep : (if rem1 > 0 then do
        let remS ← Program.legCloseCapU64 mData fSeller (s.readU64 (mData + MktOff.marketId)) SIDE_LONG
        let remB ← Program.legCloseCapU64 mData fBuyer (s.readU64 (mData + MktOff.marketId)) SIDE_SHORT
        if remS > 0 then do
          storeU64 subArgs 8 2
          storeU64 subArgs 16 (if rem1 < remS then rem1 else remS)
          Program.tradeCore dData mData fSeller fBuyer subArgs
          if rem1 - (if rem1 < remS then rem1 else remS) > 0 then do
            storeU64 subArgs 8 0
            storeU64 subArgs 16 (rem1 - (if rem1 < remS then rem1 else remS))
            Program.tradeCore dData mData fBuyer fSeller subArgs
          else pure ()
        else if remB > 0 then do
          storeU64 subArgs 8 3
          storeU64 subArgs 16 (if rem1 < remB then rem1 else remB)
          Program.tradeCore dData mData fBuyer fSeller subArgs
          if rem1 - (if rem1 < remB then rem1 else remB) > 0 then do
            storeU64 subArgs 8 0
            storeU64 subArgs 16 (rem1 - (if rem1 < remB then rem1 else remB))
            Program.tradeCore dData mData fBuyer fSeller subArgs
          else pure ()
        else if rem1 > 0 then do
          storeU64 subArgs 8 0
          storeU64 subArgs 16 rem1
          Program.tradeCore dData mData fBuyer fSeller subArgs
        else pure ()
      else if rem1 > 0 then do
        storeU64 subArgs 8 0
        storeU64 subArgs 16 rem1
        Program.tradeCore dData mData fBuyer fSeller subArgs
      else pure ()) st = .ok () s') :
    ∃ sB q2 q3, q2 + q3 = rem1.toNat ∧
      NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
        (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat
        (s.readU64 (mData + MktOff.maxMoveBps)).toNat st sB q2 true false ∧
      NettedPhaseSummary mData fBuyer fSeller execPrice allowWide
        (s.readU64 (mData + MktOff.markPrice)).toNat (s.readU64 (mData + MktOff.tradeFeeBps)).toNat
        (s.readU64 (mData + MktOff.maxMoveBps)).toNat sB s' q3 true false := by
  have hHi := STACK_MEM_HI.toNat_lt
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAdd24 : (subArgs + 24).toNat = subArgs.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have hAdd16 : (subArgs + 16).toNat = subArgs.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have hAdd8 : (subArgs + 8).toNat = subArgs.toNat + 8 := u64_add_toNat_noWrap (by omega)
  by_cases hPos : rem1 > 0
  · simp only [hPos, ↓reduceIte] at hStep
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨remS, sa, hRS, hStep⟩
    have ⟨hAa, hSta⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS st sa (hSpSt.mono (by omega)) hRS
    have hCfa := cf_legCloseCapU64 (hSpSt.mono (by omega)) hRS
    have hPsa := hPst.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPst.2.2.2.2.2.1 hPst.2.2.2.2.2.2.1 hAa hSta)
    have hSpa : StackRoom sa 1448 := hSta.room_after (need := 1448) hSpSt
    have hExSa : sa.readU64 (subArgs + 24) = execPrice :=
      (hCfa.readU64_eq (by omega) (by omega)).trans hExSt
    rw [bind_ok_iff] at hStep; rcases hStep with ⟨remB, sb, hRB, hStep⟩
    have ⟨hAb, hStb⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sa sb (hSpa.mono (by omega)) hRB
    have hCfb := cf_legCloseCapU64 (hSpa.mono (by omega)) hRB
    have hPsb := hPsa.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPsa.2.2.2.2.2.1 hPsa.2.2.2.2.2.2.1 hAb hStb)
    have hSpb : StackRoom sb 1440 := hStb.room_after (need := 1440) hSpa
    have hSpLeB : sb.stackSp.toNat ≤ subArgs.toNat := Nat.le_trans hStb.2 (Nat.le_trans hSta.2 hSpLe)
    have hExSb : sb.readU64 (subArgs + 24) = execPrice :=
      (hCfb.readU64_eq (by have := hSta.2; omega) (by omega)).trans hExSa
    have hAstb : AccMemUnchanged st sb := hAa.trans hAb
    by_cases hS : remS > 0
    · simp only [hS, ↓reduceIte] at hStep
      let cHo := if rem1 < remS then rem1 else remS
      have hCHoLe : cHo.toNat ≤ rem1.toNat := by
        dsimp only [cHo]; by_cases h : rem1 < remS <;> simp only [h, ↓reduceIte]
        · exact Nat.le_refl _
        · exact Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt))
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sc, hW1, hStep⟩; rw [storeU64_ok_iff] at hW1
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sd, hW2, hStep⟩; rw [storeU64_ok_iff] at hW2
      rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, se, hTC, hTail⟩
      have hAw : AccMemUnchanged sb sd := by
        have h1 : AccMemUnchanged sb sc := by rw [hW1]; exact netted_stackStore64 subArgs 8 2 sb hSubBound (by decide)
        have h2 : AccMemUnchanged sc sd := by rw [hW2]; exact netted_stackStore64 subArgs 16 cHo sc hSubBound (by decide)
        exact h1.trans h2
      have hStW : StackStep sb sd 0 := by
        have hSpEq : sd.stackSp = sb.stackSp := by rw [hW2, hW1]; rfl
        unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      have hPsd := hPsb.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPsb.2.2.2.2.2.1 hPsb.2.2.2.2.2.2.1 hAw hStW)
      have hSpd : StackRoom sd 1440 := hStW.room_after (need := 1440) hSpb
      have hCore := (kernel_tradeCore_core_spec dData mData fSeller fBuyer subArgs sd se
        hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (hSpd.mono (by omega)) hPsd.2.2.2.2.2.1 hPsd.2.2.2.2.2.2.1 hTC).symm_pfl
      have hCap := (kernel_tradeCore_cap_spec dData mData fSeller fBuyer subArgs sd se
        hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (hSpd.mono (by omega)) hTC).symm_pfl
      have hCf := cf_tradeCore hd hm hfS hfB (hSpd.mono (by omega)) hTC
      have hM8 : sd.readU8 (subArgs + 8) = 2 := by
        have hOut : sd.readU8 (subArgs + 8) = sc.readU8 (subArgs + 8) := by
          rw [hW2]; exact mem_writeU64_outside_span sc _ _ _ (by omega) fun h => by unfold inSpan at h; omega
        rw [hOut, hW1, readU8_writeU64_same _ _ _ (by omega)]; rfl
      have hQ16 : sd.readU64 (subArgs + 16) = cHo := by rw [hW2, SvmState.readU64_writeU64_same]
      have hE24 : sd.readU64 (subArgs + 24) = execPrice := by
        rw [hW2, netted_writeDisj24 subArgs hSubBound _ 16 cHo (by decide), hW1, netted_writeDisj24 subArgs hSubBound _ 8 2 (by decide), hExSb]
      rw [hM8, hQ16, hE24] at hCap
      have hCfg := tradeCoreCorePost_preserves_mkt_cfg hd hm hfB hfS hDM hMFB hMFS hPsd
      have hPh2 := netted_phase_preAcc hm hfB hfS (hAstb.trans hAw) (netted_cap_to_phase (allowWide := allowWide) (Or.inr ⟨Or.inr (Or.inl rfl), rfl, rfl⟩)
        (by rw [hCfg.2.2.2.1]) (by rw [hCfg.2.2.2.2.1]) (by rw [hCfg.2.2.2.2.2]) hCore.2.2.2.1.2.2.2.2.2.1 hCap)
      have hPse : TradeCoreCorePost dData mData fBuyer fSeller 1512 s se := (hPsd.trans hCore).mono (by omega)
      have hExSe : se.readU64 (subArgs + 24) = execPrice :=
        (hCf.readU64_eq (by have := hStW.2; omega) (by omega)).trans hE24
      have hPh3 := netted_phase3_cap (allowWide := allowWide) hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound hPse (hCore.2.1.room_after (need := 720) hSpd) hExSe hTail
      exact ⟨se, cHo.toNat, (rem1 - cHo).toNat, by rw [u64_sub_toNat_noWrap hCHoLe]; omega, hPh2, hPh3⟩
    · simp only [hS, ↓reduceIte] at hStep
      by_cases hB : remB > 0
      · simp only [hB, ↓reduceIte] at hStep
        let cHo := if rem1 < remB then rem1 else remB
        have hCHoLe : cHo.toNat ≤ rem1.toNat := by
          dsimp only [cHo]; by_cases h : rem1 < remB <;> simp only [h, ↓reduceIte]
          · exact Nat.le_refl _
          · exact Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt))
        rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sc, hW1, hStep⟩; rw [storeU64_ok_iff] at hW1
        rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, sd, hW2, hStep⟩; rw [storeU64_ok_iff] at hW2
        rw [bind_ok_iff] at hStep; rcases hStep with ⟨_, se, hTC, hTail⟩
        have hAw : AccMemUnchanged sb sd := by
          have h1 : AccMemUnchanged sb sc := by rw [hW1]; exact netted_stackStore64 subArgs 8 3 sb hSubBound (by decide)
          have h2 : AccMemUnchanged sc sd := by rw [hW2]; exact netted_stackStore64 subArgs 16 cHo sc hSubBound (by decide)
          exact h1.trans h2
        have hStW : StackStep sb sd 0 := by
          have hSpEq : sd.stackSp = sb.stackSp := by rw [hW2, hW1]; rfl
          unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        have hPsd := hPsb.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPsb.2.2.2.2.2.1 hPsb.2.2.2.2.2.2.1 hAw hStW)
        have hSpd : StackRoom sd 1440 := hStW.room_after (need := 1440) hSpb
        have hCore := kernel_tradeCore_core_spec dData mData fBuyer fSeller subArgs sd se
          hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (hSpd.mono (by omega)) hPsd.2.2.2.2.2.1 hPsd.2.2.2.2.2.2.1 hTC
        have hCap := kernel_tradeCore_cap_spec dData mData fBuyer fSeller subArgs sd se
          hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (hSpd.mono (by omega)) hTC
        have hCf := cf_tradeCore hd hm hfB hfS (hSpd.mono (by omega)) hTC
        have hM8 : sd.readU8 (subArgs + 8) = 3 := by
          have hOut : sd.readU8 (subArgs + 8) = sc.readU8 (subArgs + 8) := by
            rw [hW2]; exact mem_writeU64_outside_span sc _ _ _ (by omega) fun h => by unfold inSpan at h; omega
          rw [hOut, hW1, readU8_writeU64_same _ _ _ (by omega)]; rfl
        have hQ16 : sd.readU64 (subArgs + 16) = cHo := by rw [hW2, SvmState.readU64_writeU64_same]
        have hE24 : sd.readU64 (subArgs + 24) = execPrice := by
          rw [hW2, netted_writeDisj24 subArgs hSubBound _ 16 cHo (by decide), hW1, netted_writeDisj24 subArgs hSubBound _ 8 3 (by decide), hExSb]
        rw [hM8, hQ16, hE24] at hCap
        have hCfg := tradeCoreCorePost_preserves_mkt_cfg hd hm hfB hfS hDM hMFB hMFS hPsd
        have hPh2 := netted_phase_preAcc hm hfB hfS (hAstb.trans hAw) (netted_cap_to_phase (allowWide := allowWide) (Or.inr ⟨Or.inr (Or.inr rfl), rfl, rfl⟩)
          (by rw [hCfg.2.2.2.1]) (by rw [hCfg.2.2.2.2.1]) (by rw [hCfg.2.2.2.2.2]) hCore.2.2.2.1.2.2.2.2.2.1 hCap)
        have hPse : TradeCoreCorePost dData mData fBuyer fSeller 1512 s se := (hPsd.trans hCore).mono (by omega)
        have hExSe : se.readU64 (subArgs + 24) = execPrice :=
          (hCf.readU64_eq (by have := hStW.2; omega) (by omega)).trans hE24
        have hPh3 := netted_phase3_cap (allowWide := allowWide) hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound hPse (hCore.2.1.room_after (need := 720) hSpd) hExSe hTail
        exact ⟨se, cHo.toNat, (rem1 - cHo).toNat, by rw [u64_sub_toNat_noWrap hCHoLe]; omega, hPh2, hPh3⟩
      · simp only [hB, ↓reduceIte] at hStep
        have hPh3 := netted_phase3_cap (rem2 := rem1) (allowWide := allowWide) hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound
          (hPsb.mono (by omega)) (hSpb.mono (by omega)) hExSb (by simp only [hPos, ↓reduceIte]; exact hStep)
        exact ⟨sb, 0, rem1.toNat, by omega, netted_phase_acc hm hfB hfS hAstb (netted_phase_zero mData fBuyer fSeller execPrice allowWide _ _ _ st true false), hPh3⟩
  · simp only [hPos, ↓reduceIte] at hStep
    have hPh3 := netted_phase3_cap (rem2 := rem1) (allowWide := allowWide) hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound
      (hPst.mono (by omega)) (hSpSt.mono (by omega)) hExSt (by simp only [hPos, ↓reduceIte]; exact hStep)
    exact ⟨st, 0, rem1.toNat, by omega, netted_phase_zero mData fBuyer fSeller execPrice allowWide _ _ _ st true false, hPh3⟩

/-- **Item 2 Standalone Capital/Fee/Spread/Loss Spec for `Program.tradeNettedCore`** (`mode = 4`):
    composes Phase 1 (`mode 1`), Phase 2 (`mode 2/3`), and Phase 3 (`mode 0`) using
    `marginReqNat_add_le_mode4`, `maxTradeSpreadNat_tri_le`, `SvmPflLegsClean` telescoping,
    and `CallerFramePres` for stack-local `subArgs`. -/
theorem kernel_tradeNettedCore_cap_spec (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232)
    (hNb : SvmMktNoBankruptcyNoAdl mData s)
    (hAdl : SvmMktAdlProRataInv mData s)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    TradeCoreCapPost mData fBuyer fSeller 4
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' := by
  unfold Program.tradeNettedCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨hQtyB, hok⟩ := bind_require_ok hok
  have hQtyPos : 0 < (s.readU64 (argsPtr + 16)).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQtyB)
  have hok := bind_loadU64_ok hok
  let allowWide := s.readU8 (argsPtr + 9)
  let qty := s.readU64 (argsPtr + 16)
  let execPrice := s.readU64 (argsPtr + 24)
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeB, s1, hCB, hok⟩
  have ⟨hA1, hSt1⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT closeB s s1 (hSp.mono (by omega)) hCB
  have hP01 := TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hNb hAdl hA1 hSt1
  have hSp1r : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have ⟨hA2, hSt2⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1r.mono (by omega)) hCS
  have hP02 := hP01.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hP01.2.2.2.2.2.1 hP01.2.2.2.2.2.2.1 hA2 hSt2)
  have hSp2r : StackRoom s2 2216 := hSt2.room_after (need := 2216) hSp1r
  rw [bind_ok_iff] at hok; rcases hok with ⟨subArgs, s3a, hAlloc, hok⟩
  rw [stackAlloc_ok_iff] at hAlloc; rcases hAlloc with ⟨hSubEq, hs3a⟩; subst s3a
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign40] at hSubEq; subst hSubEq
  let subArgs := s2.stackSp - 40
  have hHi := STACK_MEM_HI.toNat_lt
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h9  : (9  : UInt64).toNat = 9  := rfl
  have h8  : (8  : UInt64).toNat = 8  := rfl
  have h1  : (1  : UInt64).toNat = 1  := rfl
  have hSubNat : subArgs.toNat = s2.stackSp.toNat - 40 := by
    dsimp only [subArgs]; rw [u64_sub_toNat_noWrap (by have := hSp2r.1; omega), h40]
  have hSubBound : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hSp2r.1; have := hSp2r.2; omega
  have hSubOff : ∀ o : UInt64, o.toNat ≤ 40 → (subArgs + o).toNat = subArgs.toNat + o.toNat := fun o hf' =>
    u64_add_toNat_noWrap (by omega)
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3b, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3c, hW2, hok⟩; rw [storeU64_ok_iff] at hW2
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s3, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
  have hA23 : AccMemUnchanged s2 s3 := by
    have h1 : AccMemUnchanged s2 s3b := by rw [hW1]; exact (AccMemUnchanged.refl s2).trans (netted_stackStore64 subArgs 0 _ _ hSubBound (by decide))
    have h2 : AccMemUnchanged s3b s3c := by rw [hW2]; exact netted_stackStore64 subArgs 24 _ s3b hSubBound (by decide)
    have h3 : AccMemUnchanged s3c s3 := by rw [hW3]; exact netted_stackStore64 subArgs 32 _ s3c hSubBound (by decide)
    exact (h1.trans h2).trans h3
  have hA03 : AccMemUnchanged s s3 := (hA1.trans hA2).trans hA23
  have hSp3Eq : s3.stackSp = subArgs := by rw [hW3, hW2, hW1]; rfl
  have hSt23 : StackStep s2 s3 40 := by unfold StackStep; rw [hSp3Eq, hSubNat]; have := hSp2r.1; omega
  have hP03 := hP02.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hP02.2.2.2.2.2.1 hP02.2.2.2.2.2.2.1 hA23 hSt23)
  have hSp3r : StackRoom s3 2176 := hSt23.room_after (need := 2176) hSp2r
  have hExec3 : s3.readU64 (subArgs + 24) = execPrice := by
    rw [hW3, hW2]
    rw [readU64_eq_of_memEqRange (by rw [hSubOff 24 (by decide)]; omega) fun x hx =>
          mem_writeU64_outside_span _ _ x _ (by rw [hSubOff 32 (by decide)]; omega) fun h => by
            unfold inSpan at hx h; rw [hSubOff 24 (by decide)] at hx; rw [hSubOff 32 (by decide)] at h; omega,
        SvmState.readU64_writeU64_same]
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  have hCBothLe : cBoth.toNat ≤ qty.toNat := by
    dsimp only [cBoth]; by_cases h : qty < minCS <;> simp only [h, ↓reduceIte]
    · exact Nat.le_refl _
    · exact Nat.le_of_not_lt (fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt))
  by_cases hBoth : cBoth > 0
  · have hBoth' := hBoth; dsimp only [cBoth, minCS, qty] at hBoth'
    simp only [hBoth', ↓reduceIte] at hok
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4a, hW1, hok⟩; rw [storeU64_ok_iff] at hW1
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4b, hW2, hok⟩; rw [storeU8_ok_iff] at hW2
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4c, hW3, hok⟩; rw [storeU64_ok_iff] at hW3
    rw [bind_ok_iff] at hok; rcases hok with ⟨_, s4, hTC1, hTail⟩
    have hAw : AccMemUnchanged s3 s4c := by
      have h1 : AccMemUnchanged s3 s4a := by rw [hW1]; exact netted_stackStore64 subArgs 8 1 s3 hSubBound (by decide)
      have h2 : AccMemUnchanged s4a s4b := by rw [hW2]; exact netted_stackStore8 subArgs 9 allowWide s4a hSubBound (by decide)
      have h3 : AccMemUnchanged s4b s4c := by rw [hW3]; exact netted_stackStore64 subArgs 16 cBoth s4b hSubBound (by decide)
      exact (h1.trans h2).trans h3
    have hStW : StackStep s3 s4c 0 := by
      have hSpEq : s4c.stackSp = s3.stackSp := by rw [hW3, hW2, hW1]; rfl
      unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hP04c := hP03.trans (TradeCoreCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hP03.2.2.2.2.2.1 hP03.2.2.2.2.2.2.1 hAw hStW)
    have hSp4c : StackRoom s4c 2176 := hStW.room_after (need := 2176) hSp3r
    have hCore1 := (kernel_tradeCore_core_spec dData mData fSeller fBuyer subArgs s4c s4
      hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (hSp4c.mono (by omega)) hP04c.2.2.2.2.2.1 hP04c.2.2.2.2.2.2.1 hTC1).symm_pfl
    have hCap1 := (kernel_tradeCore_cap_spec dData mData fSeller fBuyer subArgs s4c s4
      hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (hSp4c.mono (by omega)) hTC1).symm_pfl
    have hCf1 := cf_tradeCore hd hm hfS hfB (hSp4c.mono (by omega)) hTC1
    have hM8 : s4c.readU8 (subArgs + 8) = 1 := by
      have hOut16 : s4c.readU8 (subArgs + 8) = s4b.readU8 (subArgs + 8) := by
        rw [hW3]; exact mem_writeU64_outside_span _ _ _ _ (by rw [hSubOff 16 (by decide)]; omega) fun h => by
          unfold inSpan at h; rw [hSubOff 16 (by decide), hSubOff 8 (by decide)] at h; omega
      have hOut9 : s4b.readU8 (subArgs + 8) = s4a.readU8 (subArgs + 8) := by
        rw [hW2]; exact mem_writeU8_outside _ _ _ _ fun h => by
          unfold inSpan at h; rw [hSubOff 9 (by decide), hSubOff 8 (by decide)] at h; omega
      rw [hOut16, hOut9, hW1, readU8_writeU64_same _ _ _ (by rw [hSubOff 8 (by decide)]; omega)]; rfl
    have hAw9 : s4c.readU8 (subArgs + 9) = allowWide := by
      have hOut16 : s4c.readU8 (subArgs + 9) = s4b.readU8 (subArgs + 9) := by
        rw [hW3]; exact mem_writeU64_outside_span _ _ _ _ (by rw [hSubOff 16 (by decide)]; omega) fun h => by
          unfold inSpan at h; rw [hSubOff 16 (by decide), hSubOff 9 (by decide)] at h; omega
      rw [hOut16, hW2]; exact mem_writeU8_same _ _ _
    have hQ16 : s4c.readU64 (subArgs + 16) = cBoth := by rw [hW3, SvmState.readU64_writeU64_same]
    have hE24 : s4c.readU64 (subArgs + 24) = execPrice := by
      rw [hW3, netted_writeDisj24 subArgs hSubBound _ 16 cBoth (by decide), hW2, netted_write8Disj24 subArgs hSubBound,
          hW1, netted_writeDisj24 subArgs hSubBound _ 8 1 (by decide), hExec3]
    rw [hM8, hAw9, hQ16, hE24] at hCap1
    have hCfg1 := tradeCoreCorePost_preserves_mkt_cfg hd hm hfB hfS hDM hMFB hMFS hP04c
    have hPh1 := netted_phase_preAcc hm hfB hfS hAw (netted_cap_to_phase (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (by rw [hCfg1.2.2.2.1]) (by rw [hCfg1.2.2.2.2.1]) (by rw [hCfg1.2.2.2.2.2]) hCore1.2.2.2.1.2.2.2.2.2.1 hCap1)
    have hSp4cEq : s4c.stackSp = subArgs := by rw [hW3, hW2, hW1]; exact hSp3Eq
    have hSpLe4 : s4.stackSp.toNat ≤ subArgs.toNat := by have := hCore1.2.1.2; rw [hSp4cEq] at this; exact this
    have hEx4 : s4.readU64 (subArgs + 24) = execPrice :=
      (hCf1.readU64_eq (by rw [hSp4cEq, hSubOff 24 (by decide)]; omega) (by rw [hSubOff 24 (by decide)]; omega)).trans hE24
    rcases netted_phase23_cap hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound
        ((hP04c.trans hCore1).mono (by omega)) (hCore1.2.1.room_after (need := 1456) hSp4c) hSpLe4 hEx4 hTail with
      ⟨sB, q2, q3, hSum23, hPh2, hPh3⟩
    exact netted_combine_phases hm hfB hfS hQtyPos hA03
      (by rw [u64_sub_toNat_noWrap hCBothLe] at hSum23; dsimp only [qty] at hCBothLe hSum23; omega) hPh1 hPh2 hPh3
  · have hBoth' := hBoth; dsimp only [cBoth, minCS, qty] at hBoth'
    simp only [hBoth', ↓reduceIte] at hok
    have hCB0 : cBoth.toNat = 0 := by have : ¬ (0 < cBoth.toNat) := fun h => hBoth (UInt64.lt_iff_toNat_lt.mpr h); omega
    have hSpLe3 : s3.stackSp.toNat ≤ subArgs.toNat := by rw [hSp3Eq]; exact Nat.le_refl _
    rcases netted_phase23_cap hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSubBound
        (hP03.mono (by omega)) (hSp3r.mono (by omega)) hSpLe3 hExec3 hok with
      ⟨sB, q2, q3, hSum23, hPh2, hPh3⟩
    exact netted_combine_phases hm hfB hfS hQtyPos hA03
      (by rw [u64_sub_toNat_noWrap hCBothLe, hCB0] at hSum23; dsimp only [qty] at hSum23; omega)
      (netted_phase_zero mData fBuyer fSeller execPrice allowWide _ _ _ s3 false true) hPh2 hPh3

/-- **Unified Kernel Spec of `Program.tradeCore`**: combines `TradeCoreCorePost` (4-bucket
    conservation, fronting-NAV invariants, S1(a), 1-ULP ADL pro-rata, P4 value conservation)
    with `TradeCoreCapPost` (Item 2 exact per-portfolio capital/fee/spread/settlement-loss bounds). -/
theorem kernel_tradeCore_spec (dData mData fLData fSData argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hLS : spansDisjoint fLData PflOff.size fSData PflOff.size)
    (hSp : StackRoom s 720)
    (hNb : SvmMktNoBankruptcyNoAdl mData s)
    (hAdl : SvmMktAdlProRataInv mData s)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCorePost dData mData fLData fSData 720
      (s.readU8 (argsPtr + 8))
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' :=
  ⟨kernel_tradeCore_core_spec dData mData fLData fSData argsPtr s s'
     hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp hNb hAdl hok,
   kernel_tradeCore_cap_spec dData mData fLData fSData argsPtr s s'
     hd hm hfL hfS hDM hDFL hDFS hMFL hMFS hLS hSp hok⟩

/-- **Unified Kernel Spec of `Program.tradeNettedCore`** (Mode 4 atomic auto-netting + flip):
    combines `TradeCoreCorePost` with `TradeCoreCapPost` (Item 2 exact per-portfolio
    capital/fee/spread/settlement-loss bounds across all 3 phases). -/
theorem kernel_tradeNettedCore_spec (dData mData fBuyer fSeller argsPtr : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hfB : PflPtrValid fBuyer) (hfS : PflPtrValid fSeller)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFB : spansDisjoint dData DexOff.size fBuyer PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSeller PflOff.size)
    (hMFB : spansDisjoint mData MktOff.size fBuyer PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSeller PflOff.size)
    (hBS : spansDisjoint fBuyer PflOff.size fSeller PflOff.size)
    (hSp : StackRoom s 2232)
    (hNb : SvmMktNoBankruptcyNoAdl mData s)
    (hAdl : SvmMktAdlProRataInv mData s)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    TradeCorePost dData mData fBuyer fSeller 2232 4
      (s.readU64 (argsPtr + 16)).toNat
      (s.readU64 (argsPtr + 24)).toNat
      (s.readU8 (argsPtr + 9)) s s' :=
  ⟨kernel_tradeNettedCore_core_spec dData mData fBuyer fSeller argsPtr s s'
     hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hNb hAdl hok,
   kernel_tradeNettedCore_cap_spec dData mData fBuyer fSeller argsPtr s s'
     hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS hSp hNb hAdl hok⟩

end Percolator.Verify.KernelSpecs
