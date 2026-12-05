/-
  Percolator.Verify.KernelSpecs
  Unified `WritesWithin` / `MemStackOr` + accounting/math specifications for ALL 12 shared
  kernel helpers in `Percolator.Program` directly over `SvmState` using `LeanSVM.Verify`:
    1.  `kernel_writeOffShortfall_spec`      (I3 Pure ADL, deficitMode latch)
    2.  `kernel_creditMarketFromLoser_spec`  (R_m & totalResidual credit)
    3.  `kernel_settleFirewallLoss_spec`     (P1 firewall inequality + P4 value identity + 4-bucket)
    4.  `kernel_realizeWinnerPnl_spec`       (U7 escrow + P4 value identity + 4-bucket)
    5.  `kernel_creditTradeFee_spec`         (S2 rewardBps split + 4-bucket conservation)
    6.  `kernel_sweepResolvedDust_spec`      (S2 dust & orphanIns routing + 4-bucket conservation)
    7.  `kernel_syncLegMargins_spec` & `kernel_freeLegIfEmpty_spec` (zero-sum lockedMm rebalance)
    8.  `kernel_settleAndRefreshLeg_spec`    (unified P1 + P4 + 4-bucket + other-7-legs frozen)
    9.  `kernel_applyExecSpread_spec` & `kernel_validateMatcherLeg_spec` (zero-sum + M1–M3 clamp)
    10. `kernel_tradeCore_spec` & `kernel_tradeNettedCore_spec` (4-bucket + S1(a) + ADL + P4)
    11. `kernel_checkFundingCfg_spec` & `kernel_computeBuiltInFunding_spec` (S2 irrecFeeBps + cap)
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

/-- Available stack room `need ≤ stackSp ≤ STACK_MEM_HI`. -/
def StackRoom (s : SvmState) (need : Nat) : Prop :=
  need ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat

/-- Stack pointer change bounded by `spent` bytes downward. -/
def StackStep (s s' : SvmState) (spent : Nat) : Prop :=
  s.stackSp.toNat - spent ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

/-- Region combining stack memory `[0, STACK_MEM_HI)` with an account-memory footprint `R`. -/
def MemStackOr (R : UInt64 → Prop) : UInt64 → Prop :=
  fun x => x.toNat < STACK_MEM_HI.toNat ∨ R x

/-- Account memory (`≥ STACK_MEM_HI`) is byte-for-byte unchanged. -/
def AccMemUnchanged (s s' : SvmState) : Prop :=
  memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)

theorem StackRoom.mono {s : SvmState} {n1 n2 : Nat} (h : StackRoom s n2) (hle : n1 ≤ n2) :
    StackRoom s n1 :=
  ⟨Nat.le_trans hle h.1, h.2⟩

theorem StackStep.refl (s : SvmState) (k : Nat) : StackStep s s k :=
  ⟨Nat.sub_le _ _, Nat.le_refl _⟩

theorem StackStep.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat}
    (h1 : StackStep s1 s2 k1) (h2 : StackStep s2 s3 k2) : StackStep s1 s3 (k1 + k2) := by
  have := h1.1; have := h1.2; have := h2.1; have := h2.2
  exact ⟨by omega, by omega⟩

theorem StackStep.room_after {s1 s2 : SvmState} {need k : Nat}
    (hr : StackRoom s1 (need + k)) (hs : StackStep s1 s2 k) : StackRoom s2 need := by
  have := hr.1; have := hr.2; have := hs.1; have := hs.2
  exact ⟨by omega, by omega⟩

theorem StackStep.mono {s1 s2 : SvmState} {k1 k2 : Nat}
    (h : StackStep s1 s2 k1) (hle : k1 ≤ k2) : StackStep s1 s2 k2 := by
  have := h.1; have := h.2
  exact ⟨by omega, h.2⟩

theorem AccMemUnchanged.refl (s : SvmState) : AccMemUnchanged s s :=
  memEqOutside_refl s.mem _

theorem AccMemUnchanged.trans {s1 s2 s3 : SvmState}
    (h12 : AccMemUnchanged s1 s2) (h23 : AccMemUnchanged s2 s3) : AccMemUnchanged s1 s3 :=
  memEqOutside_trans h23 h12

theorem AccMemUnchanged.to_memStackOr {s s' : SvmState} {R : UInt64 → Prop}
    (h : AccMemUnchanged s s') : memEqOutside s'.mem s.mem (MemStackOr R) :=
  memEqOutside_weaken h (fun _ hx => Or.inl hx)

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
  unfold inSpan at hx ⊢
  have h1 : (base + off).toNat = base.toNat + off.toNat := by
    by_cases hw : w.toNat = 0
    · omega
    · exact u64_add_toNat_noWrap (by have := hv.2; omega)
  rw [h1] at hx
  omega

theorem SpanValid.memEqOutside_readU8 {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 1 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ¬ R (base + off)) :
    s'.readU8 (base + off) = s.readU8 (base + off) := by
  have ⟨_, _, hSt⟩ := hv.off_noWrap hfit (by decide)
  exact hOut (base + off) (fun h => by rcases h with hlt | hr; omega; exact hDisj hr)

theorem SpanValid.memEqOutside_readU64 {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 8 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (base + off) 8 x → ¬ R x) :
    s'.readU64 (base + off) = s.readU64 (base + off) := by
  have ⟨_, hNW, hSt⟩ := hv.off_noWrap hfit (by decide)
  apply readU64_eq_of_memEqRange hNW
  intro x hx
  exact hOut x (fun h => by
    rcases h with hlt | hr
    · unfold inSpan at hx; omega
    · exact hDisj x hx hr)

theorem SpanValid.memEqOutside_readPubkey {s s' : SvmState} {R : UInt64 → Prop}
    {base len off : UInt64} (hv : SpanValid base len) (hfit : off.toNat + 32 ≤ len.toNat)
    (hOut : memEqOutside s'.mem s.mem (MemStackOr R))
    (hDisj : ∀ x, inSpan (base + off) 32 x → ¬ R x) :
    readPubkey s' (base + off) = readPubkey s (base + off) := by
  have ⟨_, hNW, hSt⟩ := hv.off_noWrap hfit (by decide)
  apply readPubkey_eq_of_memEqRange hNW
  intro x hx
  exact hOut x (fun h => by
    rcases h with hlt | hr
    · unfold inSpan at hx; omega
    · exact hDisj x hx hr)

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

theorem StackStep.of_mulDiv {s s' : SvmState} (hSp : StackRoom s 8)
    (h : s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) : StackStep s s' 8 := by
  rcases h with hEq | hSub
  · unfold StackStep; rw [hEq]; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
  · have h8 : (8 : UInt64).toNat = 8 := rfl
    have hS := u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by rw [h8]; exact hSp.1)
    unfold StackStep; rw [hSub, hS, h8]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩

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
    have hMulGe : 2 ^ 64 * denom.toNat ≤ a.toNat * b.toNat := by
      calc 2 ^ 64 * denom.toNat ≤ 2 ^ 64 * ((a.toNat * b.toNat) / 2 ^ 64) :=
            Nat.mul_le_mul_left _ hHiGe
        _ ≤ a.toNat * b.toNat := Nat.mul_div_le _ _
    have hDivGe : 2 ^ 64 ≤ (a.toNat * b.toNat) / denom.toNat :=
      (Nat.le_div_iff_mul_le hDen).mpr hMulGe
    refine ⟨?_, AccMemUnchanged.refl s', StackStep.refl s' 8⟩
    unfold mulDivSatNat mulDivNat
    have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    omega
  · simp only [hHi, ↓reduceIte] at hok
    have ⟨_, hr, hSp', _⟩ := Math.mulDiv64_ok_spec a b denom r s s' hSp.1 hok
    have hMem := WritesWithin.mulDiv64_stack_frame a b denom r s s' hSp.1 hSp.2 hok
    have hLt : r.toNat < 2 ^ 64 := r.toNat_lt
    exact ⟨by unfold mulDivSatNat mulDivNat; omega, hMem, StackStep.of_mulDiv hSp hSp'⟩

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
    have ⟨_, hq, hSp1, _⟩ := Math.mulDiv64_ok_spec a b denom q s s1 hSp.1 hMd
    have hMem := WritesWithin.mulDiv64_stack_frame a b denom q s s1 hSp.1 hSp.2 hMd
    have hStep1 : StackStep s s1 8 := StackStep.of_mulDiv hSp hSp1
    have hCeilCases :
        (a.toNat * b.toNat) % denom.toNat = 0 ∧ mulDivCeilNat a.toNat b.toNat denom.toNat = q.toNat ∨
        (a.toNat * b.toNat) % denom.toNat ≠ 0 ∧ mulDivCeilNat a.toNat b.toNat denom.toNat = q.toNat + 1 := by
      unfold mulDivCeilNat
      have hdm := Nat.div_add_mod (a.toNat * b.toNat) denom.toNat
      have hml := Nat.mod_lt (a.toNat * b.toNat) hDen
      by_cases hrem : (a.toNat * b.toNat) % denom.toNat = 0
      · left; refine ⟨hrem, ?_⟩
        have hEq1 : a.toNat * b.toNat + (denom.toNat - 1) =
            denom.toNat * q.toNat + (denom.toNat - 1) := by rw [hq]; omega
        rw [hEq1, Nat.mul_add_div hDen, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      · right; refine ⟨hrem, ?_⟩
        have hEq2 : a.toNat * b.toNat + (denom.toNat - 1) =
            denom.toNat * (q.toNat + 1) + ((a.toNat * b.toNat) % denom.toNat - 1) := by
          rw [Nat.mul_add, Nat.mul_one, hq]; omega
        rw [hEq2, Nat.mul_add_div hDen, Nat.div_eq_of_lt (by omega), Nat.add_zero]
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
  rw [bind_ok_iff] at h; rcases h with ⟨v, s1, hLd, hF⟩
  rw [loadU64_ok_iff] at hLd; rcases hLd with ⟨rfl, hs1⟩; subst s1; exact hF

theorem bind_loadU8_ok {α : Type} {p off : UInt64} {f : UInt8 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU8 p off >>= f) s = .ok r s') : f (s.readU8 (p + off)) s = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨v, s1, hLd, hF⟩
  rw [loadU8_ok_iff] at hLd; rcases hLd with ⟨rfl, hs1⟩; subst s1; exact hF

theorem bind_loadU32_ok {α : Type} {p off : UInt64} {f : UInt32 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU32 p off >>= f) s = .ok r s') : f (s.readU32 (p + off)) s = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨v, s1, hLd, hF⟩
  rw [loadU32_ok_iff] at hLd; rcases hLd with ⟨rfl, hs1⟩; subst s1; exact hF

theorem bind_require_ok {α : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (SolanaM.require c err >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨u, s1, hReq, hF⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hc, hs1⟩; subst s1; cases u; exact ⟨hc, hF⟩

theorem bind_pureM_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (hp : PureM m) (h : (m >>= f) s = .ok r s') : ∃ a, m s = .ok a s ∧ f a s = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨a, s1, hm, hf⟩
  have hs1 := hp s a s1 hm; subst s1; exact ⟨a, hm, hf⟩

theorem addU64At_step {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (hok : Program.addU64At b o v s = .ok () s') :
    memEqOutside s'.mem s.mem (inSpan (b + o) 8) ∧ s'.stackSp = s.stackSp ∧
    (s'.readU64 (b + o)).toNat = (s.readU64 (b + o)).toNat + v.toNat := by
  rcases (prog_addU64At_ok_iff b o v s s').mp hok with ⟨hno, hs'⟩; subst s'
  have ⟨_, hNW, _⟩ := hv.off_noWrap hfit (by decide)
  exact ⟨fun x hx => mem_writeU64_outside_span s _ x _ hNW hx, rfl,
    by rw [SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hno]⟩

theorem subU64At_step {b len o v : UInt64} {s s' : SvmState}
    (hv : SpanValid b len) (hfit : o.toNat + 8 ≤ len.toNat)
    (hok : Program.subU64At b o v s = .ok () s') :
    memEqOutside s'.mem s.mem (inSpan (b + o) 8) ∧ s'.stackSp = s.stackSp ∧
    (s'.readU64 (b + o)).toNat + v.toNat = (s.readU64 (b + o)).toNat := by
  rcases (prog_subU64At_ok_iff b o v s s').mp hok with ⟨hle, hs'⟩; subst s'
  have ⟨_, hNW, _⟩ := hv.off_noWrap hfit (by decide)
  exact ⟨fun x hx => mem_writeU64_outside_span s _ x _ hNW hx, rfl,
    by rw [SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hle]; omega⟩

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
    readU64_eq_of_memEqRange (hv2.off_noWrap hf2 (by decide)).2.1 fun x hx =>
      hM1 x (spanValid_disj_other_acct hv2 hv1 hf2 hf1 (spansDisjoint_symm hDisj) hx)
  have h21 : s'.readU64 (b1 + o1) = s1.readU64 (b1 + o1) :=
    readU64_eq_of_memEqRange (hv1.off_noWrap hf1 (by decide)).2.1 fun x hx =>
      hM2 x (spanValid_disj_other_acct hv1 hv2 hf1 hf2 hDisj hx)
  refine ⟨fun x hx => by rw [hM2 x (fun h => hx (Or.inr h)), hM1 x (fun h => hx (Or.inl h))],
    hSp2.trans hSp1, by rw [h21]; exact hR1, by rw [h12] at hR2; exact hR2⟩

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
    readU64_eq_of_memEqRange (hv2.off_noWrap hf2 (by decide)).2.1 fun x hx =>
      hM1 x (spanValid_disj_other_acct hv2 hv1 hf2 hf1 (spansDisjoint_symm hDisj) hx)
  have h21 : s'.readU64 (b1 + o1) = s1.readU64 (b1 + o1) :=
    readU64_eq_of_memEqRange (hv1.off_noWrap hf1 (by decide)).2.1 fun x hx =>
      hM2 x (spanValid_disj_other_acct hv1 hv2 hf1 hf2 hDisj hx)
  refine ⟨fun x hx => by rw [hM2 x (fun h => hx (Or.inr h)), hM1 x (fun h => hx (Or.inl h))],
    hSp2.trans hSp1, by rw [h21]; exact hR1, by rw [h12] at hR2; exact hR2⟩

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
    have ⟨_, hr, hSp', _⟩ := Math.mulDiv64_ok_spec ADL_ONE oi rawB r s s' hSp.1 hok
    have hMem := WritesWithin.mulDiv64_stack_frame ADL_ONE oi rawB r s s' hSp.1 hSp.2 hok
    have hNot : ¬ (rawB.toNat = 0 ∨ rawB.toNat ≤ oi.toNat) := by
      rintro (h0 | hge)
      · exact hC (by simp [UInt64.toNat_inj.mp (h0.trans (rfl : (0 : UInt64).toNat = 0).symm)])
      · exact hC (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true (UInt64.le_iff_toNat_le.mpr hge))))
    exact ⟨by unfold deriveAdlNat mulDivNat; simp [hNot, hr], hMem, StackStep.of_mulDiv hSp hSp'⟩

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
    have ⟨_, hr, hSp', _⟩ := Math.mulDiv64_ok_spec p _ totPnl r s s' hSp.1 hok
    have hMem := WritesWithin.mulDiv64_stack_frame p _ totPnl r s s' hSp.1 hSp.2 hok
    have hMin : (if rPool < totPnl then rPool else totPnl).toNat = min rPool.toNat totPnl.toNat := by
      by_cases hlt : rPool < totPnl
      · simp only [hlt, ↓reduceIte]; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      · simp only [hlt, ↓reduceIte]; have : ¬ rPool.toNat < totPnl.toNat := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h); omega
    exact ⟨by unfold haircutPayoutNat mulDivNat; simp only [hNot, ↓reduceIte, hr, hMin], hMem, StackStep.of_mulDiv hSp hSp'⟩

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
    simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at hok
    rcases hok with ⟨notl, s1, h1, h2⟩
    have ⟨_, hn1, hSp1, _⟩ := Math.mulDiv64Ceil_ok_spec effQty markPrice POS_SCALE notl s s1 (hSp.mono (by omega)).1 h1
    have hMem1 : AccMemUnchanged s s1 := WritesWithin.mulDiv64Ceil_stack_frame effQty markPrice POS_SCALE notl s s1 (hSp.mono (by omega)).1 hSp.2 h1
    have hSt1 := StackStep.of_mulDiv (hSp.mono (by omega)) hSp1
    have hSpRoom1 := hSt1.room_after hSp
    have ⟨_, hn2, hSp2, _⟩ := Math.mulDiv64Ceil_ok_spec notl bps BPS_DEN r s1 s' hSpRoom1.1 h2
    have hMem2 : AccMemUnchanged s1 s' := WritesWithin.mulDiv64Ceil_stack_frame notl bps BPS_DEN r s1 s' hSpRoom1.1 hSpRoom1.2 h2
    have hNe0 : effQty.toNat ≠ 0 := fun hz => h0 (UInt64.toNat_inj.mp hz)
    have hSub1 : effQty.toNat * markPrice.toNat + POS_SCALE.toNat - 1 =
        effQty.toNat * markPrice.toNat + (POS_SCALE.toNat - 1) := by have : POS_SCALE.toNat = 1_000_000 := rfl; omega
    have hSub2 : notl.toNat * bps.toNat + BPS_DEN.toNat - 1 =
        notl.toNat * bps.toNat + (BPS_DEN.toNat - 1) := by have : BPS_DEN.toNat = 10_000 := rfl; omega
    refine ⟨?_, hMem1.trans hMem2, hSt1.trans (StackStep.of_mulDiv hSpRoom1 hSp2)⟩
    unfold marginReqNat mulDivCeilNat
    simp only [hNe0, ↓reduceIte]; rw [hn2, hSub2, hn1, hSub1]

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
    have hMd := bind_loadU64_ok hok
    have ⟨_, _, hSp', _⟩ := Math.mulDiv64_ok_spec _ _ ADL_ONE r s s' hSp.1 hMd
    exact ⟨WritesWithin.mulDiv64_stack_frame _ _ ADL_ONE r s s' hSp.1 hSp.2 hMd, StackStep.of_mulDiv hSp hSp'⟩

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
      have ⟨_, _, hSp1, _⟩ := Math.mulDiv64Ceil_ok_spec qty rawSide oiSide c s s1 hSp.1 hMd
      exact ⟨WritesWithin.mulDiv64Ceil_stack_frame qty rawSide oiSide c s s1 hSp.1 hSp.2 hMd,
        StackStep.of_mulDiv hSp hSp1, fun hE _ => absurd (beq_iff_eq.mpr hE) hEq⟩

theorem postAdlRawAddU64_spec (qty oiSide rawSide r : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hok : Program.postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    AccMemUnchanged s s' ∧ StackStep s s' 8 ∧ (oiSide = rawSide → r = qty) := by
  unfold Program.postAdlRawAddU64 at hok
  by_cases h0 : rawSide == 0
  · simp only [h0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun _ => rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    have ⟨_, hRest⟩ := bind_require_ok hok
    by_cases hEq : oiSide == rawSide
    · simp only [hEq, ↓reduceIte, pure_ok_iff] at hRest; rcases hRest with ⟨rfl, hs'⟩; subst s'
      exact ⟨AccMemUnchanged.refl s, StackStep.refl s 8, fun _ => rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at hRest
      rcases hRest with ⟨c, s1, hMd, rfl, hs'⟩; subst s'
      have ⟨_, _, hSp1, _⟩ := Math.mulDiv64Ceil_ok_spec qty rawSide oiSide c s s1 hSp.1 hMd
      exact ⟨WritesWithin.mulDiv64Ceil_stack_frame qty rawSide oiSide c s s1 hSp.1 hSp.2 hMd,
        StackStep.of_mulDiv hSp hSp1, fun hE => absurd (beq_iff_eq.mpr hE) hEq⟩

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

/-! #### Kernel 2: `creditMarketFromLoser` (`R_m` & `totalResidual` Credit) -/

def CreditLoserFootprint (dData mData : Ptr) : UInt64 → Prop :=
  fun x => inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x

theorem kernel_creditMarketFromLoser_spec (dData mData capDeb : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hok : Program.creditMarketFromLoser dData mData capDeb s = .ok () s') :
    memEqOutside s'.mem s.mem (CreditLoserFootprint dData mData) ∧ s'.stackSp = s.stackSp ∧
    (s'.readU64 (mData + MktOff.realizedPool)).toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat + capDeb.toNat ∧
    (s'.readU64 (dData + DexOff.totalResidual)).toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat + capDeb.toNat := by
  unfold Program.creditMarketFromLoser at hok
  by_cases hPos : capDeb > 0
  · simp only [hPos, ↓reduceIte] at hok
    exact pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hok
  · simp only [hPos, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    have h0 : capDeb.toNat = 0 := by have : ¬ 0 < capDeb.toNat := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h); omega
    exact ⟨memEqOutside_refl _ _, rfl, by omega, by omega⟩

/-! #### Kernel 3: `settleFirewallLoss` (P1 Firewall Inequality + P4 Pure-`Nat` Identity + 4-Bucket) -/

def SettleFirewallFootprint (dData mData fData lp : Ptr) : UInt64 → Prop :=
  fun x =>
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
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let capDeb := (freeCap1 - freeCap2) + (totLock1 - totLock2)
    memEqOutside s'.mem s.mem (SettleFirewallFootprint dData mData fData lp) ∧ s'.stackSp = s.stackSp ∧
    dC2 + capDeb = dC1 ∧ dR2 = dR1 + capDeb ∧ dC2 + dR2 = dC1 + dR1 ∧
    sf.toNat ≤ loss.toNat - posPnl.toNat - legLock1 ∧
    capDeb ≤ freeCap1 + legLock1 ∧ capDeb ≤ loss.toNat ∧
    freeCap2 + totLock2 + capDeb = freeCap1 + totLock1 ∧
    (freeCap1 + totLock1) - (freeCap1 + legLock1) ≤ freeCap2 + totLock2 ∧
    mP2 + mR1 + loss.toNat = mP1 + mR2 + sf.toNat ∧
    posPnl'.toNat = posPnl.toNat - min loss.toNat posPnl.toNat ∧
    (sf = 0 → s'.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode)) ∧
    (sf ≠ 0 → allowBankrupt = true ∧ s'.readU8 (mData + MktOff.deficitMode) = 1) := by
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
  have hS4mR : s4.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx => hS4Out x (by
      rintro (h | h | h | h | h)
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_disj_other_acct hm hLpV (by decide) (by decide) hDisjMLp hx h
      · exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h
      · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h)
  have hS5 : memEqOutside s5.mem s4.mem (fun x => inSpan (dData + DexOff.totalCapital) 8 x ∨ CreditLoserFootprint dData mData x) ∧
      s5.stackSp = s4.stackSp ∧
      (s5.readU64 (dData + DexOff.totalCapital)).toNat + (freeDeb + lockDeb).toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
      (s5.readU64 (dData + DexOff.totalResidual)).toNat = (s.readU64 (dData + DexOff.totalResidual)).toNat + (freeDeb + lockDeb).toNat ∧
      (s5.readU64 (mData + MktOff.realizedPool)).toNat = (s.readU64 (mData + MktOff.realizedPool)).toNat + (freeDeb + lockDeb).toNat := by
    change (if freeDeb + lockDeb > 0 then (Program.subU64At dData DexOff.totalCapital (freeDeb + lockDeb) >>= fun _ => Program.creditMarketFromLoser dData mData (freeDeb + lockDeb)) else pure ()) s4 = .ok () s5 at h5
    by_cases hp : freeDeb + lockDeb > 0
    · simp only [hp, ↓reduceIte, bind_ok_iff] at h5; rcases h5 with ⟨_, s4a, hSubC, hCred⟩
      have ⟨hMC, hSpC, hRC⟩ := subU64At_step hd (by decide) hSubC
      have ⟨hML, hSpL, hRmL, hRdL⟩ := kernel_creditMarketFromLoser_spec dData mData (freeDeb + lockDeb) s4a s5 hd hm hDM hCred
      have hC' : s5.readU64 (dData + DexOff.totalCapital) = s4a.readU64 (dData + DexOff.totalCapital) :=
        readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => hML x (by
          rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
          exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
      have hR4a : s4a.readU64 (dData + DexOff.totalResidual) = s.readU64 (dData + DexOff.totalResidual) := by
        rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx => hMC x (spanValid_field_disj hd (by decide) (by decide) (by decide) hx), hS4D _ (by decide)]
      have hM4a : s4a.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) := by
        rw [readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx => hMC x (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx), hS4mR]
      rw [hS4D _ (by decide)] at hRC; rw [hR4a] at hRdL; rw [hM4a] at hRmL
      exact ⟨fun x hx => by rw [hML x (fun h => hx (Or.inr h)), hMC x (fun h => hx (Or.inl h))],
        hSpL.trans hSpC, by rw [hC']; exact hRC, hRdL, hRmL⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at h5; rcases h5 with ⟨_, hs5⟩; subst s5
      have h0 : (freeDeb + lockDeb).toNat = 0 := by have : ¬ 0 < (freeDeb + lockDeb).toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by rw [hS4D _ (by decide)]; omega, by rw [hS4D _ (by decide)]; omega, by rw [hS4mR]; omega⟩
  have hFree2 : s5.readU64 (fData + PflOff.capital) = s2.readU64 (fData + PflOff.capital) :=
    readU64_eq_of_memEqRange (hNW_F PflOff.capital (by decide)) fun x hx => by
      rw [hS5.1 x (by rintro (h | h | h); exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h; exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h; exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h),
          hWOm x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx),
          hS3.1 x (by rintro (h | h); exact not_inSpan_of_spansDisjoint hDisjHdrLp (hLpV.inSpan_sub (by decide) h) (hHdrV.inSpan_sub (by decide) hx); exact spanValid_field_disj hf (by decide) (by decide) (by decide) hx h)]
  have hLock2 : s5.readU64 (fData + PflOff.totalLockedMm) = s3.readU64 (fData + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange (hNW_F PflOff.totalLockedMm (by decide)) fun x hx => by
      rw [hS5.1 x (by rintro (h | h | h); exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h; exact spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx h; exact spanValid_disj_other_acct hf hd (by decide) (by decide) (spansDisjoint_symm hDF) hx h),
          hWOm x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)]
  have hPnl2 : s5.readU64 (mData + MktOff.totalPosPnl) = s1.readU64 (mData + MktOff.totalPosPnl) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.totalPosPnl (by decide)) fun x hx => by
      rw [hS5.1 x (by rintro (h | h | h); exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h),
          hWOm x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
          hS3.1 x (by rintro (h | h); exact spanValid_disj_other_acct hm hLpV (by decide) (by decide) hDisjMLp hx h; exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx h),
          hS2.1 x (spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hx)]
  have hInDef : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
    ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  have hDef2 : s5.readU8 (mData + MktOff.deficitMode) = s4.readU8 (mData + MktOff.deficitMode) :=
    hS5.1 _ (by rintro (h | h | h); exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h; exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h)
  have hDef3 : s3.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
    unfold SvmState.readU8
    rw [hS3.1 _ (by rintro (h | h); exact spanValid_disj_other_acct hm hLpV (by decide) (by decide) hDisjMLp hInDef h; exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInDef h),
        hS2.1 _ (spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInDef),
        hS1.1 _ (spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef)]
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
  refine ⟨fun x hx => ?_, by rw [hS5.2.1, hWOsp, hS3.2.1, hS2.2.1, hS1.2.1],
    by rw [hCapEq]; exact hS5.2.2.1, by rw [hCapEq]; exact hS5.2.2.2.1, by omega,
    by rw [← hLpLockEq]; omega, by rw [← hLpLockEq]; omega, by omega, by omega,
    by rw [← hLpLockEq]; omega,
    by have := hS5.2.2.2.2; omega, by rw [u64_sub_toNat_noWrap (by rw [hPbEq]; omega), hPbEq, hPB], ?_, ?_⟩
  · rw [hS5.1 x (by rintro (h | h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
        hS4Out x (by rintro (h | h | h | h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))); exact hx (Or.inl h); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inl h)); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))]
  · intro h0; rw [hSf0 (by rw [← hSfEq]; exact h0), hDef3]
  · intro hne; rcases hSfNe (by rw [← hSfEq]; exact hne) with ⟨hAb, hWr⟩
    exact ⟨hAb, by rw [hWr]; exact mem_writeU8_same s3 _ 1⟩

/-! #### Kernel 4: `realizeWinnerPnl` (U7 Escrow + P4 Value Identity + 4-Bucket) -/

def RealizeWinnerFootprint (dData mData fData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.totalResidual) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨ inSpan (mData + MktOff.totalPosPnl) 8 x ∨
    inSpan (mData + MktOff.deficitMode) 1 x ∨ inSpan (fData + PflOff.capital) 8 x

theorem kernel_realizeWinnerPnl_spec (dData mData fData posPnl ret : UInt64)
    (forceHaircut : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hf : PflPtrValid fData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDF : spansDisjoint dData DexOff.size fData PflOff.size)
    (hMF : spansDisjoint mData MktOff.size fData PflOff.size)
    (hSp : StackRoom s 8)
    (hok : Program.realizeWinnerPnl dData mData fData posPnl forceHaircut s = .ok ret s') :
    let dC1 := (s.readU64 (dData + DexOff.totalCapital)).toNat
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let fC1 := (s.readU64 (fData + PflOff.capital)).toNat
    let fC2 := (s'.readU64 (fData + PflOff.capital)).toNat
    let pay := fC2 - fC1
    let haircut := (posPnl.toNat - ret.toNat) - pay
    memEqOutside s'.mem s.mem (MemStackOr (RealizeWinnerFootprint dData mData fData)) ∧
    StackStep s s' 8 ∧ (ret = 0 ∨ ret = posPnl) ∧
    fC1 ≤ fC2 ∧ dC2 = dC1 + pay ∧ dR2 + pay = dR1 ∧ dC2 + dR2 = dC1 + dR1 ∧
    ((s.readU8 (mData + MktOff.deficitMode) ≠ 0 ∨ (forceHaircut = true ∧ mR1 < mP1)) →
      (0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
      ret = posPnl ∧ pay = 0 ∧ AccMemUnchanged s s') ∧
    haircut + mP2 + mR1 = mP1 + mR2 ∧
    (ret = 0 → pay = haircutPayoutNat posPnl.toNat mR1 mP1) ∧
    (ret = posPnl → pay = 0 ∧ haircut = 0 ∧ AccMemUnchanged s s') ∧
    (s.readU8 (mData + MktOff.deficitMode) = 0 → s'.readU8 (mData + MktOff.deficitMode) = 0) := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_F := (hf.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  -- Reusable payout + totalPosPnl debit helper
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
      s2.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) := by
    intro s1 sMid s2 pay hAcc1 hSt1 hPay hSubP
    have hEq1M := fun o hf' => hm.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hEq1D := fun o hf' => hd.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hEq1F := hf.memEqOutside_readU64 (R := fun _ => False) (off := PflOff.capital) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun _ _ h => h)
    have hEq1Def := hm.memEqOutside_readU8 (R := fun _ => False) (off := MktOff.deficitMode) (by decide) (memEqOutside_weaken hAcc1 (fun _ h => Or.inl h)) (fun h => h)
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
    have hInDef : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    refine ⟨fun x hx => ?_, by unfold StackStep at hSt1 ⊢; rw [hSpP, hMid.2.1]; exact hSt1, ?_, ?_, ?_, ?_, hRP, ?_⟩
    · rw [hMP x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          hMid.1 x (by rintro (h | h | h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inr (Or.inr (Or.inl h))); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))); exact hx (Or.inr (Or.inl h))),
          hAcc1 x (fun h => hx (Or.inl h))]
    · rw [readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx => hMP x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]; exact hMid.2.2.1
    · rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx => hMP x (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]; exact hMid.2.2.2.1
    · rw [readU64_eq_of_memEqRange hNW_F fun x hx => hMP x (spanValid_disj_other_acct hf hm (by decide) (by decide) (spansDisjoint_symm hMF) hx)]; exact hMid.2.2.2.2.1
    · rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => hMP x (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]; exact hMid.2.2.2.2.2
    · unfold SvmState.readU8
      rw [hMP _ (spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef),
          hMid.1 _ (by rintro (h | h | h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInDef h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h; exact spanValid_disj_other_acct hm hf (by decide) (by decide) hMF hInDef h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInDef h)]
      exact hEq1Def
  unfold Program.realizeWinnerPnl at hok
  by_cases hP0 : posPnl = 0
  · subst hP0; simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨rfl, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, Or.inl rfl, Nat.le_refl _, by omega, by omega, rfl,
      fun _ _ => ⟨rfl, by omega, AccMemUnchanged.refl s⟩, by omega,
      fun _ => by unfold haircutPayoutNat; simp, fun _ => ⟨by omega, by omega, AccMemUnchanged.refl s⟩, fun h => h⟩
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
        exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, Or.inr rfl, Nat.le_refl _, by omega, by omega, rfl,
          fun _ _ => ⟨rfl, by omega, AccMemUnchanged.refl s⟩, by omega, fun h => absurd h hP0,
          fun _ => ⟨by omega, by omega, AccMemUnchanged.refl s⟩, fun h => h⟩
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
        have ⟨hM2, hSt2, hMR2, hDR2, hFC2, hDC2, hMP2, hDef2⟩ :=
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
        dsimp only
        rw [hEqM MktOff.realizedPool (by decide) (by decide), hEqM MktOff.totalPosPnl (by decide) (by decide),
            hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalResidual (by decide), hEqF]
        refine ⟨fun x hx => by rw [hTail.1 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))), hM2 x hx],
          by unfold StackStep at hSt2 ⊢; rw [hTail.2.1]; exact hSt2, Or.inl rfl, by omega, by omega, by omega, by omega,
          fun _ hO => absurd hO hNoOpen, by have : (0 : UInt64).toNat = 0 := rfl; omega,
          fun _ => by omega, fun h => absurd h.symm hP0, fun h0 => hTail.2.2 (by rw [hDef2]; exact h0)⟩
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
        have ⟨hM2, hSt2, hMR2, hDR2, hFC2, hDC2, hMP2, hDef2⟩ :=
          hPayBlk s1 sMid s2 pay hAcc1 hSt1 hP1 hSub
        have hPayLeP : pay.toNat ≤ posPnl.toNat := by rw [hPayNat]; exact haircutPayoutNat_le_p _ _ _
        dsimp only
        exact ⟨hM2, hSt2, Or.inl rfl, by omega, by omega, by omega, by omega,
          fun hC _ => absurd hC hNotDef, by have : (0 : UInt64).toNat = 0 := rfl; omega,
          fun _ => by omega, fun h => absurd h.symm hP0, fun h0 => by rw [hDef2]; exact h0⟩
      · simp only [hRich, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok
        rcases hok with ⟨rfl, hs'⟩; subst s'
        exact ⟨memEqOutside_refl _ _, StackStep.refl s 8, Or.inr rfl, Nat.le_refl _, by omega, by omega, rfl,
          fun hC _ => absurd hC hNotDef, by omega, fun h => absurd h hP0,
          fun _ => ⟨by omega, by omega, AccMemUnchanged.refl s⟩, fun h => h⟩

/-! #### Kernel 5: `creditTradeFee` (S2 `rewardBps` Split + Exact 4-Bucket Conservation) -/

def CreditTradeFeeFootprint (dData mData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalCapital) 8 x ∨ inSpan (dData + DexOff.totalInsurance) 8 x ∨
    inSpan (dData + DexOff.totalRewards) 8 x ∨ inSpan (mData + MktOff.insurance) 8 x ∨
    inSpan (mData + MktOff.rewardAccrued) 8 x

theorem kernel_creditTradeFee_spec (dData mData totalFee : UInt64) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hSp : StackRoom s 8)
    (hRewLe : (s.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat)
    (hok : Program.creditTradeFee dData mData totalFee s = .ok () s') :
    let rewBps := (s.readU64 (mData + MktOff.rewardBps)).toNat
    let rewFee := mulDivNat totalFee.toNat rewBps BPS_DEN.toNat
    let remFee := totalFee.toNat - rewFee
    memEqOutside s'.mem s.mem (MemStackOr (CreditTradeFeeFootprint dData mData)) ∧
    StackStep s s' 8 ∧ rewFee + remFee = totalFee.toNat ∧
    (s'.readU64 (dData + DexOff.totalCapital)).toNat + totalFee.toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat ∧
    (s'.readU64 (dData + DexOff.totalInsurance)).toNat = (s.readU64 (dData + DexOff.totalInsurance)).toNat + remFee ∧
    (s'.readU64 (dData + DexOff.totalRewards)).toNat = (s.readU64 (dData + DexOff.totalRewards)).toNat + rewFee ∧
    (s'.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat + remFee ∧
    (s'.readU64 (mData + MktOff.rewardAccrued)).toNat = (s.readU64 (mData + MktOff.rewardAccrued)).toNat + rewFee ∧
    (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s'.readU64 (dData + DexOff.totalRewards)).toNat =
    (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
      (s.readU64 (dData + DexOff.totalRewards)).toNat := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.creditTradeFee at hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨_, s1, hSubC, hok⟩
  have ⟨hMC, hSpC, hRC⟩ := subU64At_step hd (by decide) hSubC
  have hok := bind_loadU64_ok hok
  have hRewEq : s1.readU64 (mData + MktOff.rewardBps) = s.readU64 (mData + MktOff.rewardBps) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.rewardBps (by decide)) fun x hx =>
      hMC x (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx)
  rcases do_if_val_jp_ok hok with ⟨rewFee, s2, hCalcRew, hok⟩
  have hSp1 : StackRoom s1 8 := by unfold StackRoom at hSp ⊢; rw [hSpC]; exact hSp
  have hRewSpec : rewFee.toNat = mulDivNat totalFee.toNat (s.readU64 (mData + MktOff.rewardBps)).toNat BPS_DEN.toNat ∧
      AccMemUnchanged s1 s2 ∧ StackStep s1 s2 8 := by
    by_cases h0 : s1.readU64 (mData + MktOff.rewardBps) = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hCalcRew; rcases hCalcRew with ⟨rfl, hs2⟩; subst s2
      rw [hRewEq] at h0; exact ⟨by rw [h0]; unfold mulDivNat; simp, AccMemUnchanged.refl s1, StackStep.refl s1 8⟩
    · have hf : (s1.readU64 (mData + MktOff.rewardBps) == 0) = false := beq_false_of_ne h0
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hCalcRew
      have ⟨_, hrf, hSp2, _⟩ := Math.mulDiv64_ok_spec totalFee _ BPS_DEN rewFee s1 s2 hSp1.1 hCalcRew
      rw [hRewEq] at hrf
      exact ⟨hrf, WritesWithin.mulDiv64_stack_frame totalFee _ BPS_DEN rewFee s1 s2 hSp1.1 hSp1.2 hCalcRew, StackStep.of_mulDiv hSp1 hSp2⟩
  have hRewLeFee : rewFee.toNat ≤ totalFee.toNat := by
    rw [hRewSpec.1]
    exact mulDivNat_le_of_mul_le (by decide) (Nat.mul_le_mul_left totalFee.toNat hRewLe)
  have hRemNat : (totalFee - rewFee).toNat = totalFee.toNat - rewFee.toNat := u64_sub_toNat_noWrap hRewLeFee
  have hS2M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → s2.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' => by
    rw [hm.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hRewSpec.2.1 (fun _ h => Or.inl h)) (fun _ _ h => h),
        readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => hMC x (spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx)]
  have hS2D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → FieldSpan.disjoint ⟨o, 8⟩ ⟨DexOff.totalCapital, 8⟩ = true → s2.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' hdj => by
    rw [hd.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hRewSpec.2.1 (fun _ h => Or.inl h)) (fun _ _ h => h),
        readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMC x (spanValid_field_disj hd hf' (by decide) hdj hx)]
  have hS2dC : (s2.readU64 (dData + DexOff.totalCapital)).toNat + totalFee.toNat = (s.readU64 (dData + DexOff.totalCapital)).toNat := by
    rw [hd.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hRewSpec.2.1 (fun _ h => Or.inl h)) (fun _ _ h => h)]; exact hRC
  rcases do_if2_jp_ok hok with ⟨s3, hStepRem, hStepRew⟩
  have hS3 : memEqOutside s3.mem s2.mem (fun x => inSpan (mData + MktOff.insurance) 8 x ∨ inSpan (dData + DexOff.totalInsurance) 8 x) ∧
      s3.stackSp = s2.stackSp ∧
      (s3.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat + (totalFee - rewFee).toNat ∧
      (s3.readU64 (dData + DexOff.totalInsurance)).toNat = (s.readU64 (dData + DexOff.totalInsurance)).toNat + (totalFee - rewFee).toNat := by
    by_cases hp : totalFee - rewFee > 0
    · simp only [hp, ↓reduceIte] at hStepRem
      have ⟨hM, hSp3, h1, h2⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hStepRem
      rw [hS2M MktOff.insurance (by decide)] at h1; rw [hS2D DexOff.totalInsurance (by decide) (by decide)] at h2
      exact ⟨hM, hSp3, h1, h2⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at hStepRem; rcases hStepRem with ⟨_, hs3⟩; subst s3
      have h0 : (totalFee - rewFee).toNat = 0 := by have : ¬ 0 < (totalFee - rewFee).toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by rw [hS2M MktOff.insurance (by decide)]; omega,
        by rw [hS2D DexOff.totalInsurance (by decide) (by decide)]; omega⟩
  have hS3mF : s3.readU64 (mData + MktOff.rewardAccrued) = s.readU64 (mData + MktOff.rewardAccrued) := by
    rw [readU64_eq_of_memEqRange (hNW_M MktOff.rewardAccrued (by decide)) fun x hx => hS3.1 x (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h), hS2M MktOff.rewardAccrued (by decide)]
  have hS3dF : s3.readU64 (dData + DexOff.totalRewards) = s.readU64 (dData + DexOff.totalRewards) := by
    rw [readU64_eq_of_memEqRange (hNW_D DexOff.totalRewards (by decide)) fun x hx => hS3.1 x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h), hS2D DexOff.totalRewards (by decide) (by decide)]
  have hS4 : memEqOutside s'.mem s3.mem (fun x => inSpan (mData + MktOff.rewardAccrued) 8 x ∨ inSpan (dData + DexOff.totalRewards) 8 x) ∧
      s'.stackSp = s3.stackSp ∧
      (s'.readU64 (mData + MktOff.rewardAccrued)).toNat = (s.readU64 (mData + MktOff.rewardAccrued)).toNat + rewFee.toNat ∧
      (s'.readU64 (dData + DexOff.totalRewards)).toNat = (s.readU64 (dData + DexOff.totalRewards)).toNat + rewFee.toNat := by
    by_cases hp : rewFee > 0
    · simp only [hp, ↓reduceIte] at hStepRew
      have ⟨hM, hSp4, h1, h2⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hStepRew
      rw [hS3mF] at h1; rw [hS3dF] at h2; exact ⟨hM, hSp4, h1, h2⟩
    · simp only [hp, ↓reduceIte, pure_ok_iff] at hStepRew; rcases hStepRew with ⟨_, hs'⟩; subst s'
      have h0 : rewFee.toNat = 0 := by have : ¬ 0 < rewFee.toNat := fun h => hp (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨memEqOutside_refl _ _, rfl, by rw [hS3mF]; omega, by rw [hS3dF]; omega⟩
  have hFC : s'.readU64 (dData + DexOff.totalCapital) = s2.readU64 (dData + DexOff.totalCapital) :=
    readU64_eq_of_memEqRange (hNW_D DexOff.totalCapital (by decide)) fun x hx => by
      rw [hS4.1 x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h),
          hS3.1 x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)]
  have hFDI : s'.readU64 (dData + DexOff.totalInsurance) = s3.readU64 (dData + DexOff.totalInsurance) :=
    readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
      hS4.1 x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
  have hFMI : s'.readU64 (mData + MktOff.insurance) = s3.readU64 (mData + MktOff.insurance) :=
    readU64_eq_of_memEqRange (hNW_M MktOff.insurance (by decide)) fun x hx =>
      hS4.1 x (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h)
  dsimp only; rw [hFC, hFDI, hFMI, ← hRewSpec.1]
  refine ⟨fun x hx => ?_, by have hSt := hRewSpec.2.2; unfold StackStep at hSt ⊢; rw [hS4.2.1, hS3.2.1]; rw [hSpC] at hSt; exact hSt,
    by omega, hS2dC, by rw [hS3.2.2.2, hRemNat], hS4.2.2.2, by rw [hS3.2.2.1, hRemNat], hS4.2.2.1,
    by have := hS3.2.2.2; have := hS4.2.2.2; omega⟩
  rw [hS4.1 x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h))))),
      hS3.1 x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact hx (Or.inr (Or.inr (Or.inl h)))),
      hRewSpec.2.1 x (fun h => hx (Or.inl h)), hMC x (fun h => hx (Or.inr (Or.inl h)))]

/-! #### Kernel 6: `sweepResolvedDust` (S2 Dust & Orphan-Insurance Routing + 4-Bucket Conservation) -/

def SweepDustFootprint (dData mData : Ptr) : UInt64 → Prop :=
  fun x =>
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
    let dust := mR1 - mR2
    memEqOutside s'.mem s.mem (SweepDustFootprint dData mData) ∧ s'.stackSp = s.stackSp ∧
    dI2 + dR2 + dF2 = dI1 + dR1 + dF1 ∧
    mR2 + dust = mR1 ∧
    (s.readU64 (mData + MktOff.totalPosPnl) = 0 → mR2 = 0) ∧
    (s.readU64 (mData + MktOff.totalPosPnl) ≠ 0 → s' = s) ∧
    (0 < (s.readU64 (mData + MktOff.totalInsShares)).toNat →
      (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat) := by
  have hNW_D := fun o hf' => (hd.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  -- Reusable join-point spec for the orphan-insurance sweep
  have hOrphanJp : ∀ (totSh : UInt64) (s1 : SvmState),
      (do
        if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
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
      (0 < totSh.toNat → s' = s1) := by
    intro totSh s1 hO
    have hO := bind_loadU8_ok hO
    by_cases hRes : s1.readU8 (mData + MktOff.status) == STATUS_RESOLVED
    · simp only [hRes, ↓reduceIte] at hO
      rcases bind_pureM_ok (pureM_prog_pubkeyIsZero _) hO with ⟨isZ, _, hO2⟩
      by_cases hCond : (totSh == 0 && !isZ) = true
      · simp only [hCond, ↓reduceIte] at hO2
        have hTot0 : totSh.toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hCond).1)
        have hO2 := bind_loadU64_ok hO2
        by_cases hPos : s1.readU64 (mData + MktOff.insurance) > 0
        · simp only [hPos, ↓reduceIte] at hO2
          rw [bind_ok_iff] at hO2; rcases hO2 with ⟨_, sa, hSt0, hO3⟩
          rw [storeU64_ok_iff] at hSt0; subst sa
          rw [bind_ok_iff] at hO3; rcases hO3 with ⟨_, sb, hSubI, hAddF⟩
          have ⟨hMS, hSpS, hRS⟩ := subU64At_step hd (by decide) hSubI
          have ⟨hMA, hSpA, _, hRA⟩ := pair_add_step hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hAddF
          have hMI := hNW_M MktOff.insurance (by decide)
          have hI1 : (s1.writeU64 (mData + MktOff.insurance) 0).readU64 (dData + DexOff.totalInsurance) = s1.readU64 (dData + DexOff.totalInsurance) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx =>
              mem_writeU64_outside_span s1 _ x _ hMI (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)
          have hF1 : sb.readU64 (dData + DexOff.totalRewards) = s1.readU64 (dData + DexOff.totalRewards) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalRewards (by decide)) fun x hx => by
              rw [hMS x (spanValid_field_disj hd (by decide) (by decide) (by decide) hx),
                  mem_writeU64_outside_span s1 _ x _ hMI (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]
          have hI' : s'.readU64 (dData + DexOff.totalInsurance) = sb.readU64 (dData + DexOff.totalInsurance) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalInsurance (by decide)) fun x hx => hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h)
          have hR' : s'.readU64 (dData + DexOff.totalResidual) = s1.readU64 (dData + DexOff.totalResidual) :=
            readU64_eq_of_memEqRange (hNW_D DexOff.totalResidual (by decide)) fun x hx => by
              rw [hMA x (by rintro (h | h); exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h; exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h),
                  hMS x (spanValid_field_disj hd (by decide) (by decide) (by decide) hx),
                  mem_writeU64_outside_span s1 _ x _ hMI (spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx)]
          have hMR' : s'.readU64 (mData + MktOff.realizedPool) = s1.readU64 (mData + MktOff.realizedPool) :=
            readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx => by
              rw [hMA x (by rintro (h | h); exact spanValid_field_disj hm (by decide) (by decide) (by decide) hx h; exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx h),
                  hMS x (spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hx),
                  mem_writeU64_outside_span s1 _ x _ hMI (spanValid_field_disj hm (by decide) (by decide) (by decide) hx)]
          rw [hI1] at hRS; rw [hF1] at hRA
          refine ⟨fun x hx => ?_, hSpA.trans hSpS, by rw [hI', hR']; omega, hMR', fun hP => by omega⟩
          rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))); exact hx (Or.inr (Or.inr (Or.inl h)))),
              hMS x (fun h => hx (Or.inr (Or.inl h))),
              mem_writeU64_outside_span s1 _ x _ hMI (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))]
        · simp only [hPos, ↓reduceIte, pure_ok_iff] at hO2; rcases hO2 with ⟨_, hs'⟩; subst s'
          exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl, fun hP => by omega⟩
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hO2; rcases hO2 with ⟨_, hs'⟩; subst s'
        exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl, fun _ => rfl⟩
    · simp only [hRes, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hO; rcases hO with ⟨_, hs'⟩; subst s'
      exact ⟨memEqOutside_refl _ _, rfl, rfl, rfl, fun _ => rfl⟩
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
        (do
          if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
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
        (s.readU64 (mData + MktOff.totalPosPnl) = 0 → (s'.readU64 (mData + MktOff.realizedPool)).toNat = 0) ∧
        (s.readU64 (mData + MktOff.totalPosPnl) ≠ 0 → s' = s) ∧
        (0 < (s.readU64 (mData + MktOff.totalInsShares)).toNat →
          (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat) :=
      fun s1 hM1 hSp1 hBal1 hMR1 hIns1 hTail => by
      have ⟨hM2, hSp2, hBal2, hMR2, hPos2⟩ := hOrphanJp (s.readU64 (mData + MktOff.totalInsShares)) s1 hTail
      refine ⟨memEqOutside_trans hM2 hM1, hSp2.trans hSp1, hBal2.trans hBal1, ?_, ?_, fun hne => absurd hP0 hne, ?_⟩
      · rw [hMR2, hMR1]; have : (0 : UInt64).toNat = 0 := rfl; omega
      · intro _; rw [hMR2, hMR1]; rfl
      · intro hPos; rw [hPos2 hPos]; exact hIns1
    have hok : (if s.readU64 (mData + MktOff.realizedPool) > 0 then
        (do storeU64 mData MktOff.realizedPool 0
            Program.subU64At dData DexOff.totalResidual (s.readU64 (mData + MktOff.realizedPool))
            if s.readU64 (mData + MktOff.totalInsShares) > 0 then do
              Program.addU64At mData MktOff.insurance (s.readU64 (mData + MktOff.realizedPool))
              Program.addU64At dData DexOff.totalInsurance (s.readU64 (mData + MktOff.realizedPool))
              (do if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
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
                    if s.readU64 (mData + MktOff.totalInsShares) == 0 && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then
                      let orphanIns ← loadU64 mData MktOff.insurance
                      if orphanIns > 0 then
                        storeU64 mData MktOff.insurance 0
                        Program.subU64At dData DexOff.totalInsurance orphanIns
                        Program.addU64At mData MktOff.rewardAccrued orphanIns
                        Program.addU64At dData DexOff.totalRewards orphanIns))
        else
          (do if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then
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
      have hRouteIns : (do Program.addU64At mData MktOff.insurance (s.readU64 (mData + MktOff.realizedPool)); Program.addU64At dData DexOff.totalInsurance (s.readU64 (mData + MktOff.realizedPool)); (do if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then if (s.readU64 (mData + MktOff.totalInsShares)) == 0 && !(← Program.pubkeyIsZero (mData + MktOff.rewardRecipient)) then let orphanIns ← loadU64 mData MktOff.insurance; if orphanIns > 0 then storeU64 mData MktOff.insurance 0; Program.subU64At dData DexOff.totalInsurance orphanIns; Program.addU64At mData MktOff.rewardAccrued orphanIns; Program.addU64At dData DexOff.totalRewards orphanIns)) sb = .ok () s' →
          memEqOutside s'.mem s.mem (SweepDustFootprint dData mData) ∧ s'.stackSp = s.stackSp ∧
          (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat +
            (s'.readU64 (dData + DexOff.totalRewards)).toNat =
          (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat +
            (s.readU64 (dData + DexOff.totalRewards)).toNat ∧
          (s'.readU64 (mData + MktOff.realizedPool)).toNat + ((s.readU64 (mData + MktOff.realizedPool)).toNat - (s'.readU64 (mData + MktOff.realizedPool)).toNat) =
            (s.readU64 (mData + MktOff.realizedPool)).toNat ∧
          (s.readU64 (mData + MktOff.totalPosPnl) = 0 → (s'.readU64 (mData + MktOff.realizedPool)).toNat = 0) ∧
          (s.readU64 (mData + MktOff.totalPosPnl) ≠ 0 → s' = s) ∧
          (0 < (s.readU64 (mData + MktOff.totalInsShares)).toNat →
            (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat) := fun hRI => by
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
        exact hCombine s1 (fun x hx => by rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact hx (Or.inr (Or.inl h))), hSbOut x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inl h))])
          (hSpA.trans hSpS) (by rw [h1R, h1F]; omega) h1MR (by omega) hTail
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
          exact hCombine s1 (fun x hx => by rw [hMA x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))); exact hx (Or.inr (Or.inr (Or.inl h)))), hSbOut x (by rintro (h | h); exact hx (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hx (Or.inl h))])
            (hSpA.trans hSpS) (by rw [h1R, h1I]; omega) h1MR (by rw [h1MI]; exact Nat.le_refl _) hTail
        · simp only [hNZ, Bool.false_eq_true, ↓reduceIte] at hDest2; exact hRouteIns hDest2
    · simp only [hDpos, ↓reduceIte] at hok
      have hR0 : s.readU64 (mData + MktOff.realizedPool) = 0 := UInt64.toNat_inj.mp (by
        have : ¬ 0 < (s.readU64 (mData + MktOff.realizedPool)).toNat := fun h => hDpos (UInt64.lt_iff_toNat_lt.mpr h)
        have : (0 : UInt64).toNat = 0 := rfl; omega)
      exact hCombine s (memEqOutside_refl _ _) rfl rfl hR0 (Nat.le_refl _) hok
  · have hP0f : (s.readU64 (mData + MktOff.totalPosPnl) == 0) = false := beq_false_of_ne hP0
    simp only [hP0f, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, rfl, rfl, by omega, fun h => absurd h hP0, fun _ => rfl, fun _ => Nat.le_refl _⟩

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

/-! #### Kernel 8: `settleAndRefreshLeg` (Unified P1 + P4 + 4-Bucket + Other-7-Legs Frozen) -/

def SettleRefreshFootprint (dData mData fData slotIdx : Ptr) : UInt64 → Prop :=
  fun x =>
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
    let dR1 := (s.readU64 (dData + DexOff.totalResidual)).toNat
    let dC2 := (s'.readU64 (dData + DexOff.totalCapital)).toNat
    let dR2 := (s'.readU64 (dData + DexOff.totalResidual)).toNat
    let mP1 := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR1 := (s.readU64 (mData + MktOff.realizedPool)).toNat
    let mP2 := (s'.readU64 (mData + MktOff.totalPosPnl)).toNat
    let mR2 := (s'.readU64 (mData + MktOff.realizedPool)).toNat
    let loss := if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ kSide.toNat < entryK.toNat
      then mulDivCeilSatNat rawB.toNat (entryK.toNat - kSide.toNat) POS_SCALE.toNat else 0
    memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) ∧
    StackStep s s' 56 ∧
    -- Exact 4-bucket conservation (`ΔC + ΔR = 0`)
    dC2 + dR2 = dC1 + dR1 ∧
    -- P1 firewall bound (`freeCap` disappears from shortfall; other legs' `lockedMm` untouched!)
    sf.toNat ≤ loss - posPnl1 - legLock1 ∧
    (freeCap1 + totLock1) - (freeCap1 + legLock1) ≤ freeCap2 + totLock2 ∧
    -- S1(a) bankruptcy latch & U7 open-OI deficit escrow
    (sf ≠ 0 → allowBankrupt = true ∧ s'.readU8 (mData + MktOff.deficitMode) = 1) ∧
    (allowBankrupt = false → sf = 0) ∧
    (sf = 0 → s.readU8 (mData + MktOff.deficitMode) = 0 → s'.readU8 (mData + MktOff.deficitMode) = 0) ∧
    ((0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
      s.readU8 (mData + MktOff.deficitMode) ≠ 0 → s'.readU8 (mData + MktOff.deficitMode) ≠ 0) ∧
    -- P4 pure-Nat value conservation: ∃ gain haircut, haircut + P⁺₂ + R₁ + loss = P⁺₁ + R₂ + gain + sf
    (∃ gain haircut : Nat,
      gain ≤ (if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ entryK.toNat < kSide.toNat
        then mulDivSatNat rawB.toNat (kSide.toNat - entryK.toNat) POS_SCALE.toNat else 0) ∧
      haircut + mP2 + mR1 + loss = mP1 + mR2 + gain + sf.toNat) := by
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
      (s1.readU64 (dData + DexOff.totalCapital)).toNat + (s1.readU64 (dData + DexOff.totalResidual)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat →
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat -
          ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat) ≤
        (s1.readU64 (fData + PflOff.capital)).toNat + (s1.readU64 (fData + PflOff.totalLockedMm)).toNat →
      (s1.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat + loss1 =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s1.readU64 (mData + MktOff.realizedPool)).toNat + gain + sf1.toNat →
      sf1.toNat ≤ loss1 - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat →
      (sf1 ≠ 0 → allowBankrupt = true ∧ s1.readU8 (mData + MktOff.deficitMode) = 1 ∧ posPnl1' = 0) →
      (allowBankrupt = false → sf1 = 0) →
      (sf1 = 0 → s.readU8 (mData + MktOff.deficitMode) = 0 → s1.readU8 (mData + MktOff.deficitMode) = 0) →
      (s.readU8 (mData + MktOff.deficitMode) ≠ 0 → s1.readU8 (mData + MktOff.deficitMode) ≠ 0) →
      (do
        let posPnl2 ← Program.realizeWinnerPnl dData mData fData posPnl1' forceHaircut
        storeU64 lp LegOff.posPnl posPnl2
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) s1 = .ok sf s' →
      memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) ∧
      StackStep s s' 56 ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat ∧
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
        haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat + loss1 =
          (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat + gain + sf.toNat) := by
    intro s1 posPnl1' sf1 gain loss1 hSp1 hM1 hSt1 h4b1 hFw1 hP4_1 hSf1 hLat1 hAb1 hDef1 hDefNe1 hTail
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨pp2, s2, hReal, hTail⟩
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s3, hStPp, hTail⟩
    rw [storeU64_ok_iff] at hStPp; subst s3
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s4, hSync, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨rfl, hs'⟩; subst s'
    have hR := kernel_realizeWinnerPnl_spec dData mData fData posPnl1' pp2 forceHaircut s1 s2 hd hm hf hDM hDF hMF (hSp1.mono (by omega)) hReal
    rcases hR with ⟨hM2, hSt2, _, hFC2ge, _, _, h4b2, hU7_2, hP4_2, _, _, hDef2⟩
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
        rcases hr with h | h | h | h | h | h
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
    refine ⟨fun x hx => ?_, (hSt1.trans hSt2).trans hSt4,
      by rw [hEqD4 DexOff.totalCapital (by decide), hEqD4 DexOff.totalResidual (by decide)]; omega,
      hSf1, by omega, fun hne => ?_, hAb1,
      fun h0 hD0 => by rw [hEqDef4]; exact hDef2 (hDef1 h0 hD0),
      fun hOpenRaw hDefNe => ?_,
      ⟨(posPnl1'.toNat - pp2.toNat) - ((s2.readU64 (fData + PflOff.capital)).toNat - (s1.readU64 (fData + PflOff.capital)).toNat), ?_⟩⟩
    · rw [hM4 x (fun h => hx (h.elim Or.inl (fun hr => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr))))))))),
          mem_writeU64_outside_span s2 _ x _ (hNW_L LegOff.posPnl (by decide))
            (fun hin => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hin))))))))))))),
          hM2 x (fun h => hx (h.elim Or.inl (fun hr => Or.inr (by
            rcases hr with hr | hr | hr | hr | hr | hr
            · exact Or.inl hr
            · exact Or.inr (Or.inl hr)
            · exact Or.inr (Or.inr (Or.inl hr))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))))))),
          hM1 x hx]
    · have ⟨hAb, hDef1', hPp0⟩ := hLat1 hne
      rw [hPp0] at hReal
      unfold Program.realizeWinnerPnl at hReal
      simp only [beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hReal
      rcases hReal with ⟨_, hs2⟩; subst s2
      exact ⟨hAb, by rw [hEqDef4, hDef1']⟩
    · have hEqRaw : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.deficitMode, size := 1 } = true →
          ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.lastRampSlot, size := 8 } = true →
          s1.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 =>
        hm.memEqOutside_readU64 hf' hM1 fun x hx hr => by
          rcases hr with h | h | h | h | h | h | h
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
        rw [hEqRaw MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide),
            hEqRaw MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hOpenRaw
      have ⟨_, _, hAcc12⟩ := hU7_2 (Or.inl (hDefNe1 hDefNe)) hOpen1
      have hDef21 : s2.readU8 (mData + MktOff.deficitMode) = s1.readU8 (mData + MktOff.deficitMode) :=
        hm.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAcc12 (fun _ h => Or.inl h)) (fun h => h)
      rw [hEqDef4, hDef21]; exact hDefNe1 hDefNe
    · rw [hEqM4 MktOff.totalPosPnl (by decide), hEqM4 MktOff.realizedPool (by decide)]; omega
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
      (sMid.readU64 (dData + DexOff.totalCapital)).toNat + (sMid.readU64 (dData + DexOff.totalResidual)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat →
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat -
          ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lp + LegOff.lockedMm)).toNat) ≤
        (sMid.readU64 (fData + PflOff.capital)).toNat + (sMid.readU64 (fData + PflOff.totalLockedMm)).toNat →
      (sMid.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat + loss1 =
        (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (sMid.readU64 (mData + MktOff.realizedPool)).toNat + gain + sf1.toNat →
      sf1.toNat ≤ loss1 - (s.readU64 (lp + LegOff.posPnl)).toNat - (s.readU64 (lp + LegOff.lockedMm)).toNat →
      (sf1 ≠ 0 → allowBankrupt = true ∧ sMid.readU8 (mData + MktOff.deficitMode) = 1 ∧ posPnl1' = 0) →
      (allowBankrupt = false → sf1 = 0) →
      (sf1 = 0 → s.readU8 (mData + MktOff.deficitMode) = 0 → sMid.readU8 (mData + MktOff.deficitMode) = 0) →
      (s.readU8 (mData + MktOff.deficitMode) ≠ 0 → sMid.readU8 (mData + MktOff.deficitMode) ≠ 0) →
      (do
        storeU64 lp LegOff.entryK kSide
        let posPnl2 ← Program.realizeWinnerPnl dData mData fData posPnl1' forceHaircut
        storeU64 lp LegOff.posPnl posPnl2
        Program.syncLegMargins mData fData slotIdx curSlot
        return sf1) sMid = .ok sf s' →
      memEqOutside s'.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) ∧
      StackStep s s' 56 ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat =
        (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat ∧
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
        haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat + loss1 =
          (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat + gain + sf.toNat) := by
    intro kSide sMid posPnl1' sf1 gain loss1 hSpM hMM hStM h4bM hFwM hP4M hSfM hLatM hAbM hDefM hDefNeM hTail
    rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, sEK, hWek, hTail⟩
    rw [storeU64_ok_iff] at hWek; subst sEK
    have hOutEK : memEqOutside (sMid.writeU64 (lp + LegOff.entryK) kSide).mem sMid.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) :=
      fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) hin))))))))))))
    have hEqEK_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (dData + o) = sMid.readU64 (dData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hDF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hd.inSpan_sub hf' hx)
    have hEqEK_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → (sMid.writeU64 (lp + LegOff.entryK) kSide).readU64 (mData + o) = sMid.readU64 (mData + o) := fun o hf' =>
      readU64_eq_of_memEqRange (hNW_M o hf') fun x hx => mem_writeU64_outside_span sMid _ x _ (hNW_L LegOff.entryK (by decide)) fun hin =>
        not_inSpan_of_spansDisjoint hMF (legPtrAt_inSpan_pfl hf hIdx (hLpV.inSpan_sub (by decide) hin)) (hm.inSpan_sub hf' hx)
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
      (by rw [hEqEK_D DexOff.totalCapital (by decide), hEqEK_D DexOff.totalResidual (by decide)]; exact h4bM)
      (by rw [hEqEK_F PflOff.capital (by decide), hEqEK_F PflOff.totalLockedMm (by decide)]; exact hFwM)
      (by rw [hEqEK_M MktOff.totalPosPnl (by decide), hEqEK_M MktOff.realizedPool (by decide)]; exact hP4M)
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
        rw [hMB x (fun hin => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hin)))))), hAccA x (fun hin => hx (Or.inl hin))]
      have hEqD_B : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sB.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' => by
        rw [readU64_eq_of_memEqRange (hNW_D o hf') fun x hx => hMB x (spanValid_disj_other_acct hd hm hf' (by decide) hDM hx),
            hd.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
      have hEqF_B : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sB.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' => by
        rw [readU64_eq_of_memEqRange (hNW_F o hf') fun x hx => hMB x (spanValid_disj_other_acct hf hm hf' (by decide) (spansDisjoint_symm hMF) hx),
            hf.memEqOutside_readU64 (R := fun _ => False) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
      have hEqMR_B : sB.readU64 (mData + MktOff.realizedPool) = s.readU64 (mData + MktOff.realizedPool) := by
        rw [readU64_eq_of_memEqRange (hNW_M MktOff.realizedPool (by decide)) fun x hx => hMB x (spanValid_field_disj hm (by decide) (by decide) (by decide) hx),
            hm.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)]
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
        (by rw [hEqD_B DexOff.totalCapital (by decide), hEqD_B DexOff.totalResidual (by decide)])
        (by rw [hEqF_B PflOff.capital (by decide), hEqF_B PflOff.totalLockedMm (by decide)]; omega)
        (by dsimp only [gainReal]; rw [hEqMR_B, hMPB, hEqMP_A]; have : (0 : UInt64).toNat = 0 := rfl; omega)
        (by have : (0 : UInt64).toNat = 0 := rfl; omega)
        (fun h => absurd rfl h) (fun _ => rfl)
        (fun _ h0 => by rw [hEqDef_B]; exact h0)
        (fun hNe => by rw [hEqDef_B]; exact hNe) hTail
      rcases hRes with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, hc, hP4⟩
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
      exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, ⟨gainReal, hc, hGainLe', hP4⟩⟩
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
        rcases hFireSpec with ⟨hMB, hSpB, _, _, h4bB, hSfB, _, _, _, hFwB, hP4B, hPpB, hDefB, hLatB⟩
        have hAbB : allowBankrupt = false → sfA = 0 := fun hF =>
          Classical.byContradiction fun hne => by have := (hLatB hne).1; rw [hF] at this; exact Bool.noConfusion this
        have hEqA_D : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → sA.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' =>
          hd.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_M : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sA.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' =>
          hm.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_F : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.size.toNat → sA.readU64 (fData + o) = s.readU64 (fData + o) := fun o hf' =>
          hf.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_L : ∀ o : UInt64, o.toNat + 8 ≤ PflOff.legStride.toNat → sA.readU64 (lp + o) = s.readU64 (lp + o) := fun o hf' =>
          hLpV.memEqOutside_readU64 (R := fun _ => False) (off := o) hf' (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun _ _ h => h)
        have hEqA_Def : sA.readU8 (mData + MktOff.deficitMode) = s.readU8 (mData + MktOff.deficitMode) :=
          hm.memEqOutside_readU8 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccA (fun _ h => Or.inl h)) (fun h => h)
        rw [hEqA_D DexOff.totalCapital (by decide), hEqA_D DexOff.totalResidual (by decide)] at h4bB
        rw [hEqA_F PflOff.capital (by decide), hEqA_F PflOff.totalLockedMm (by decide), hEqA_L LegOff.lockedMm (by decide)] at hFwB
        rw [hEqA_L LegOff.lockedMm (by decide)] at hSfB
        rw [hEqA_M MktOff.totalPosPnl (by decide), hEqA_M MktOff.realizedPool (by decide)] at hP4B
        rw [hEqA_Def] at hDefB
        dsimp only at hAfterFire
        have hRampAndTail : ∃ sC,
            memEqOutside sC.mem sB.mem (inSpan (mData + MktOff.lastRampSlot) 8) ∧ sC.stackSp = sB.stackSp ∧
            (do
              storeU64 lp LegOff.entryK kSide
              let posPnl2 ← Program.realizeWinnerPnl dData mData fData ppA forceHaircut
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
        have hEqC_Def : sC.readU8 (mData + MktOff.deficitMode) = sB.readU8 (mData + MktOff.deficitMode) := by
          have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
            ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
          exact hRampM _ (spanValid_field_disj hm (by decide) (by decide) (by decide) hInM)
        have hSt0C : StackStep s sC 8 := by
          unfold StackStep at hStA ⊢; rw [hRampSp, hSpB]; exact hStA
        have hM0C : memEqOutside sC.mem s.mem (MemStackOr (SettleRefreshFootprint dData mData fData slotIdx)) := fun x hx => by
          rw [hRampM x (fun hin => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hin)))))))),
              hMB x (fun hin => hx (Or.inr (by
                rcases hin with h | h | h | h | h | h | h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLpV.inSpan_sub (by decide) h))))))))))
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
              hAccA x (fun hin => hx (Or.inl hin))]
        have hPosZero : sfA ≠ 0 → ppA = 0 := fun hne => by
          have hSfPos : 0 < sfA.toNat := Nat.pos_of_ne_zero (fun h0 => hne (UInt64.toNat_inj.mp h0))
          exact UInt64.toNat_inj.mp (by have : (0 : UInt64).toNat = 0 := rfl; omega)
        have hRes := hAfterEK kSide sC ppA sfA 0 lossU.toNat
          (hSt0C.room_after (need := 48) hSp) hM0C hSt0C
          (by rw [hEqC_D DexOff.totalCapital (by decide), hEqC_D DexOff.totalResidual (by decide)]; exact h4bB)
          (by rw [hEqC_F PflOff.capital (by decide), hEqC_F PflOff.totalLockedMm (by decide)]; exact hFwB)
          (by rw [hEqC_M MktOff.totalPosPnl (by decide) (by decide), hEqC_M MktOff.realizedPool (by decide) (by decide)]; omega)
          hSfB
          (fun hne => ⟨(hLatB hne).1, by rw [hEqC_Def]; exact (hLatB hne).2, hPosZero hne⟩)
          hAbB
          (fun h0 hD0 => by rw [hEqC_Def, hDefB h0]; exact hD0)
          (fun hNe => by
            rw [hEqC_Def]
            by_cases hsf0 : sfA = 0
            · rw [hDefB hsf0]; exact hNe
            · rw [(hLatB hsf0).2]; decide) hTail
        rcases hRes with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, hc, hP4⟩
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
        exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, ⟨0, hc, Nat.zero_le _, hP4⟩⟩
      · simp only [hLt, ↓reduceIte] at hok
        have hNotLt : ¬ (kSide.toNat < entryK.toNat) := fun h => hLt (UInt64.lt_iff_toNat_lt.mpr h)
        have hLossZero : ¬ (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) ≠ SIDE_FLAT ∧
            0 < (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.rawBasis)).toNat ∧
            (s.readU64 (mData + (if (s.readU8 (Program.legPtrAt fData slotIdx + LegOff.side) == SIDE_LONG) = true then MktOff.kLong else MktOff.kShort))).toNat <
              (s.readU64 (Program.legPtrAt fData slotIdx + LegOff.entryK)).toNat) := by
          dsimp only [kSide, entryK] at hNotLt; omega
        have hRes := hAfterEK kSide s (s.readU64 (lp + LegOff.posPnl)) 0 0 0
          (hSp.mono (by omega)) (memEqOutside_refl _ _) (StackStep.refl s 8)
          rfl (by omega) (by have : (0 : UInt64).toNat = 0 := rfl; omega)
          (by have : (0 : UInt64).toNat = 0 := rfl; omega)
          (fun h => absurd rfl h) (fun _ => rfl) (fun _ h0 => h0) (fun h => h) hok
        rcases hRes with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, hc, hP4⟩
        dsimp only; simp only [hLossZero, ↓reduceIte]
        exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, ⟨0, hc, Nat.zero_le _, hP4⟩⟩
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
      rfl (by omega) (by have : (0 : UInt64).toNat = 0 := rfl; omega)
      (by have : (0 : UInt64).toNat = 0 := rfl; omega)
      (fun h => absurd rfl h) (fun _ => rfl) (fun _ h0 => h0) (fun h => h) hok
    rcases hRes with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, hc, hP4⟩
    dsimp only; simp only [hLossZero, ↓reduceIte]
    exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, ⟨0, hc, Nat.zero_le _, hP4⟩⟩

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
          (s.readU64 (mData + MktOff.maxMoveBps)).toNat BPS_DEN.toNat) := by
  have hNWL := (hfL.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  have hNWS := (hfS.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)).2.1
  unfold Program.applyExecSpread at hok
  by_cases hE0 : execPrice = 0
  · simp only [hE0, beq_self_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨memEqOutside_refl _ _, StackStep.refl s 16, rfl, fun _ hne => absurd hE0 hne⟩
  · have hE0f : (execPrice == 0) = false := beq_false_of_ne hE0
    simp only [hE0f, Bool.false_eq_true, ↓reduceIte] at hok
    have hok := bind_loadU64_ok hok
    let markP := s.readU64 (mData + MktOff.markPrice)
    by_cases hEqM : execPrice = markP
    · have hEqMt : (execPrice == s.readU64 (mData + MktOff.markPrice)) = true := beq_iff_eq.mpr hEqM
      simp only [hEqMt, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
      exact ⟨memEqOutside_refl _ _, StackStep.refl s 16, rfl, fun _ _ => by
        dsimp only [markP] at hEqM; rw [hEqM]; unfold natAbsDiff; simp⟩
    · have hEqMf : (execPrice == s.readU64 (mData + MktOff.markPrice)) = false := beq_false_of_ne hEqM
      simp only [hEqMf, Bool.false_eq_true, ↓reduceIte] at hok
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
          have ⟨_, hSlipNat, hSp1, _⟩ := Math.mulDiv64_ok_spec markP _ BPS_DEN maxSlip s s1 (hSp.mono (by omega)).1 hMul
          have hAcc1 := WritesWithin.mulDiv64_stack_frame markP _ BPS_DEN maxSlip s s1 (hSp.mono (by omega)).1 hSp.2 hMul
          have hLe : diff.toNat ≤ maxSlip.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hReq)
          exact ⟨s1, hAcc1, StackStep.of_mulDiv (hSp.mono (by omega)) hSp1, fun _ => by
            unfold mulDivNat; rw [← hDiffNat, ← hSlipNat]; exact hLe, hTail⟩
      rcases hStep1 with ⟨s1, hAcc1, hSt1, hClamp, hTail⟩
      have hSp1 : StackRoom s1 8 := hSt1.room_after (need := 8) hSp
      rw [bind_ok_iff] at hTail; rcases hTail with ⟨spread, s2, hCeil, hTail⟩
      have ⟨_, _, hSp2, _⟩ := Math.mulDiv64Ceil_ok_spec qty diff POS_SCALE spread s1 s2 hSp1.1 hCeil
      have hAcc2 := WritesWithin.mulDiv64Ceil_stack_frame qty diff POS_SCALE spread s1 s2 hSp1.1 hSp1.2 hCeil
      have hAcc02 : AccMemUnchanged s s2 := hAcc1.trans hAcc2
      have hSt02 : StackStep s s2 16 := hSt1.trans (StackStep.of_mulDiv hSp1 hSp2)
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
            by rw [hCL', u64_sub_toNat_noWrap hGeN, hRS]; rw [hCL2] at hGeN ⊢; rw [hCS2]; omega, fun hc _ => hClamp hc⟩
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
            by rw [hCS', u64_sub_toNat_noWrap hGeN, hRL]; rw [hCS2] at hGeN ⊢; rw [hCL2]; omega, fun hc _ => hClamp hc⟩
          rw [hML x (fun h => hx (Or.inr (Or.inl h))),
              mem_writeU64_outside_span s2 _ x _ hNWS (fun h => hx (Or.inr (Or.inr h))),
              hAcc02 x (fun h => hx (Or.inl h))]
      · simp only [hPos, ↓reduceIte, pure_ok_iff] at hTail; rcases hTail with ⟨_, hs'⟩; subst s'
        exact ⟨memEqOutside_weaken hAcc02 (fun _ h => Or.inl h), hSt02, by rw [hCL2, hCS2], fun hc _ => hClamp hc⟩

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

theorem kernel_checkFundingCfg_spec (fundingCfg tradeFeeBps maxMoveBps rewardBps : UInt64)
    (s s' : SvmState)
    (hok : Program.checkFundingCfg fundingCfg tradeFeeBps maxMoveBps rewardBps s = .ok () s') :
    s' = s ∧
    (fundingCfg ≠ 0 →
      let baseIntE6   := (fundingCfg &&& 0xFFFF).toNat
      let deadbandE6  := ((fundingCfg >>> 16) &&& 0xFFFF).toNat
      let maxFundBps  := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
      let decaySlots  := ((fundingCfg >>> 48) &&& 0xFFFF).toNat
      let irrecFeeBps := (tradeFeeBps.toNat * rewardBps.toNat) / BPS_DEN.toNat
      tradeFeeBps.toNat ≤ 1000 ∧ rewardBps.toNat ≤ BPS_DEN.toNat ∧ maxMoveBps.toNat ≤ 1500 ∧
      0 < irrecFeeBps ∧ 1 ≤ maxFundBps ∧ maxFundBps ≤ MAX_FUND_8H_BPS.toNat ∧ 1 ≤ decaySlots ∧
      baseIntE6 ≤ maxFundBps * 100 ∧ deadbandE6 ≤ MAX_FUND_DEADBAND_E6.toNat ∧
      maxFundBps * decaySlots ≤ irrecFeeBps * SLOTS_PER_8H.toNat ∧
      maxMoveBps.toNat * decaySlots ≤ irrecFeeBps * SLOTS_PER_8H.toNat) := by
  unfold Program.checkFundingCfg at hok
  by_cases h0 : fundingCfg = 0
  · have hf : (fundingCfg != 0) = false := by simp [h0]
    simp only [hf, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩
    exact ⟨hs', fun h => absurd h0 h⟩
  · have ht : (fundingCfg != 0) = true := bne_iff_ne.mpr h0
    simp only [ht, ↓reduceIte, require_ok_iff] at hok
    rcases hok with ⟨hc, hs'⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTF, hRB⟩, hMM⟩, hIr⟩, hMF1⟩, hMF2⟩, hDec⟩, hBI⟩, hDB⟩, hB1⟩, hB2⟩
    have hTFn : tradeFeeBps.toNat ≤ 1000 := UInt64.le_iff_toNat_le.mp hTF
    have hRBn : rewardBps.toNat ≤ BPS_DEN.toNat := UInt64.le_iff_toNat_le.mp hRB
    have hMMn : maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp hMM
    have hMF1n : 1 ≤ ((fundingCfg >>> 32) &&& 0xFFFF).toNat := UInt64.le_iff_toNat_le.mp hMF1
    have hMF2n : ((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ MAX_FUND_8H_BPS.toNat := UInt64.le_iff_toNat_le.mp hMF2
    have hDecn : 1 ≤ ((fundingCfg >>> 48) &&& 0xFFFF).toNat := UInt64.le_iff_toNat_le.mp hDec
    have hDecMax := u64_and_ffff_le (fundingCfg >>> 48)
    have hDBn : ((fundingCfg >>> 16) &&& 0xFFFF).toNat ≤ MAX_FUND_DEADBAND_E6.toNat := UInt64.le_iff_toNat_le.mp hDB
    have hBpsDen : BPS_DEN.toNat = 10000 := rfl
    have hSl8h : SLOTS_PER_8H.toNat = 72000 := rfl
    have hMfMax : MAX_FUND_8H_BPS.toNat = 1000 := rfl
    have hProdNW : (tradeFeeBps * rewardBps).toNat = tradeFeeBps.toNat * rewardBps.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hTFn hRBn; omega)
    have hIrEq : ((tradeFeeBps * rewardBps) / BPS_DEN).toNat = (tradeFeeBps.toNat * rewardBps.toNat) / BPS_DEN.toNat := by
      rw [UInt64.toNat_div, hProdNW]
    have hIrLe : ((tradeFeeBps * rewardBps) / BPS_DEN).toNat ≤ 1000 := by
      rw [hIrEq, hBpsDen]; have := Nat.mul_le_mul hTFn hRBn; omega
    have hIrPos : 0 < (tradeFeeBps.toNat * rewardBps.toNat) / BPS_DEN.toNat := by
      rw [← hIrEq]; exact UInt64.lt_iff_toNat_lt.mp hIr
    have hBudEq : (((tradeFeeBps * rewardBps) / BPS_DEN) * SLOTS_PER_8H).toNat =
        ((tradeFeeBps.toNat * rewardBps.toNat) / BPS_DEN.toNat) * SLOTS_PER_8H.toNat := by
      rw [UInt64.toNat_mul, hIrEq]; exact Nat.mod_eq_of_lt (by rw [← hIrEq, hSl8h]; omega)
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
        ((tradeFeeBps.toNat * rewardBps.toNat) / BPS_DEN.toNat) * SLOTS_PER_8H.toNat := by
      rw [← hB1L, ← hBudEq]; exact UInt64.le_iff_toNat_le.mp hB1
    have hB2n : maxMoveBps.toNat * ((fundingCfg >>> 48) &&& (0xFFFF : UInt64)).toNat ≤
        ((tradeFeeBps.toNat * rewardBps.toNat) / BPS_DEN.toNat) * SLOTS_PER_8H.toNat := by
      rw [← hB2L, ← hBudEq]; exact UInt64.le_iff_toNat_le.mp hB2
    exact ⟨hs', fun _ => ⟨hTFn, hRBn, hMMn, hIrPos, hMF1n, hMF2n, hDecn, hBIn, hDBn, hB1n, hB2n⟩⟩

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
    · have ⟨_, hrn, hSp1, _⟩ := Math.mulDiv64_ok_spec oldPrice _ (POS_SCALE * SLOTS_PER_8H) rawFundE6 s s1 (hSp.mono (by omega)).1 hMul
      refine ⟨WritesWithin.mulDiv64_stack_frame oldPrice _ (POS_SCALE * SLOTS_PER_8H) rawFundE6 s s1 (hSp.mono (by omega)).1 hSp.2 hMul,
        StackStep.of_mulDiv (hSp.mono (by omega)) hSp1, Or.inr fun hMfLe hDtLe => ?_⟩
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
      rw [hrn, hDenEq, ← hMf100]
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
        have ⟨_, _, hSp2, _⟩ := Math.mulDiv64_ok_spec _ _ _ dec s1 s2a hSp1.1 hMul
        exact ⟨WritesWithin.mulDiv64_stack_frame _ _ _ dec s1 s2a hSp1.1 hSp1.2 hMul,
          StackStep.of_mulDiv hSp1 hSp2, (Prod.mk.inj (Prod.mk.inj hP).2).1⟩
      · rw [bind_ok_iff] at hNeg; rcases hNeg with ⟨dec, s2a, hMul, hRet2⟩
        rw [bind_ok_iff] at hRet2; rcases hRet2 with ⟨_, s2b, hP1, hP2⟩
        rw [pure_ok_iff] at hP1 hP2; rcases hP1 with ⟨_, hs2b⟩; subst s2b; rcases hP2 with ⟨hP, hs'⟩; subst s'
        have ⟨_, _, hSp2, _⟩ := Math.mulDiv64_ok_spec _ _ _ dec s1 s2a hSp1.1 hMul
        exact ⟨WritesWithin.mulDiv64_stack_frame _ _ _ dec s1 s2a hSp1.1 hSp1.2 hMul,
          StackStep.of_mulDiv hSp1 hSp2, (Prod.mk.inj (Prod.mk.inj hP).2).1⟩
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
    have ⟨_, _, hSp1, _⟩ := Math.mulDiv64_ok_spec _ _ ADL_ONE effRaw s s1 (hSp.mono (by omega)).1 hMul
    have hAcc1 : AccMemUnchanged s s1 := WritesWithin.mulDiv64_stack_frame _ _ ADL_ONE effRaw s s1 (hSp.mono (by omega)).1 hSp.2 hMul
    have hSt1 := StackStep.of_mulDiv (hSp.mono (by omega)) hSp1
    rw [bind_ok_iff] at hok; rcases hok with ⟨expMm, s2, hMm, hok⟩
    have ⟨_, hAcc2, hSt2⟩ := computeMarginWithFloor_spec effRaw _ _ _ expMm s1 s2 (hSt1.room_after (need := 16) hSp) hMm
    have hok := bind_loadU64_ok hok
    rw [require_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst s'
    exact ⟨hAcc1.trans hAcc2, hSt1.trans hSt2⟩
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
    exact ⟨hAcc1, hSt1.mono (by omega)⟩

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
    exact ⟨hA1.trans hA2, (hS1.trans hS2).mono (by omega)⟩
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
  have h40u : (40 : UInt64).toNat = 40 := rfl
  have h40 : 40 ≤ s.stackSp.toNat := by have := hSp.1; omega
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40u]; exact h40), h40u]
  have hNe : s.stackSp - 40 ≠ 0 := fun h0 => by
    have : (s.stackSp - 40).toNat = 0 := by rw [h0]; rfl
    have := hSp.1; omega
  have hLeD7 : s.stackSp - 40 ≤ 0xFFFFFFFFFFFFFFD7 := by
    apply UInt64.le_iff_toNat_le.mpr
    have : (0xFFFFFFFFFFFFFFD7 : UInt64).toNat = 2 ^ 64 - 41 := by decide
    have := s.stackSp.toNat_lt; omega
  have hEqLean : LeanSVM.getClockSlot s = .ok slotOut s' := by
    unfold Program.getClockSlot at hok
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at hok ⊢
    exact hok
  have ⟨hSl, hSp', _⟩ := getClockSlot_ok_spec slotOut s s' h40 hNe hEqLean
  have hAcc : AccMemUnchanged s s' := WritesWithin.getClockSlot_stack_frame slotOut s s' h40 hSp.2 hNe hEqLean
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
      have ⟨_, _, hSp1, _⟩ := Math.mulDiv64_ok_spec _ POS_SCALE markP rawSample s s1 (hSp.mono (by omega)).1 hM1
      have hA1 : AccMemUnchanged s s1 := WritesWithin.mulDiv64_stack_frame _ POS_SCALE markP rawSample s s1 (hSp.mono (by omega)).1 hSp.2 hM1
      have hS1 : StackStep s s1 8 := StackStep.of_mulDiv (hSp.mono (by omega)) hSp1
      have hok := bind_loadU64_ok hok
      rw [bind_ok_iff] at hok; rcases hok with ⟨rawW, s2, hM2, hok⟩
      have hSp1r := hS1.room_after (need := 16) hSp
      have ⟨_, _, hSp2, _⟩ := Math.mulDiv64_ok_spec qty POS_SCALE oiRef rawW s1 s2 (hSp1r.mono (by omega)).1 hM2
      have hA2 : AccMemUnchanged s1 s2 := WritesWithin.mulDiv64_stack_frame qty POS_SCALE oiRef rawW s1 s2 (hSp1r.mono (by omega)).1 hSp1r.2 hM2
      have hS2 : StackStep s1 s2 8 := StackStep.of_mulDiv (hSp1r.mono (by omega)) hSp2
      have hA02 := hA1.trans hA2; have hS02 := hS1.trans hS2
      rcases ite_sol_cases hok with hW0 | hok
      · rw [pure_ok_iff] at hW0; rcases hW0 with ⟨_, hs'⟩; subst s'
        exact ⟨memEqOutside_weaken hA02 (fun _ h => Or.inl h), hS02.mono (by omega)⟩
      · have hok := bind_loadU64_ok hok
        have hSp2r := hS02.room_after (need := 8) hSp
        have hStep3 : ∃ s3 nextB, AccMemUnchanged s2 s3 ∧ StackStep s2 s3 8 ∧
            storeU64 mData MktOff.premiumEwma nextB s3 = .ok () s' := by
          rcases ite_sol_cases hok with hUp | hDn
          · rw [bind_ok_iff] at hUp; rcases hUp with ⟨st, s3, hM3, hUp⟩
            rw [bind_ok_iff] at hUp; rcases hUp with ⟨nb, s3b, hP, hSt⟩
            rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs3b⟩; subst s3b
            have ⟨_, _, hSp3, _⟩ := Math.mulDiv64_ok_spec _ _ POS_SCALE st s2 s3 hSp2r.1 hM3
            exact ⟨s3, nb, WritesWithin.mulDiv64_stack_frame _ _ POS_SCALE st s2 s3 hSp2r.1 hSp2r.2 hM3,
              StackStep.of_mulDiv hSp2r hSp3, hSt⟩
          · rw [bind_ok_iff] at hDn; rcases hDn with ⟨st, s3, hM3, hDn⟩
            rw [bind_ok_iff] at hDn; rcases hDn with ⟨nb, s3b, hP, hSt⟩
            rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs3b⟩; subst s3b
            have ⟨_, _, hSp3, _⟩ := Math.mulDiv64_ok_spec _ _ POS_SCALE st s2 s3 hSp2r.1 hM3
            exact ⟨s3, nb, WritesWithin.mulDiv64_stack_frame _ _ POS_SCALE st s2 s3 hSp2r.1 hSp2r.2 hM3,
              StackStep.of_mulDiv hSp2r hSp3, hSt⟩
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
            have ⟨_, _, hSp1, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ q s s1 hSp.1 hCeil
            exact ⟨WritesWithin.mulDiv64Ceil_stack_frame _ _ _ q s s1 hSp.1 hSp.2 hCeil,
              StackStep.of_mulDiv hSp hSp1⟩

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
    excludes ALL `DexBirthFrozenOff`, `Dex.vaultBalance`, `Dex.next*Id`, ALL `MktBirthFrozenOff`,
    `Mkt.markPrice`, `Mkt.lastOracleSlot`, `Mkt.kLong/kShort`, `Mkt.totalInsShares`,
    `Mkt.status`, `Mkt.windDownSlot`, `Mkt.resolvedNum/Den`, AND both portfolios'
    `magic`, `portfolioId`, `dex`, `owner`, `matcherCtx`! -/
def TradeCoreFootprint (dData mData fLData fSData : Ptr) : UInt64 → Prop :=
  fun x =>
    inSpan (dData + DexOff.totalCapital) 8 x ∨
    inSpan (dData + DexOff.totalInsurance) 8 x ∨
    inSpan (dData + DexOff.totalResidual) 8 x ∨
    inSpan (dData + DexOff.totalRewards) 8 x ∨
    inSpan (mData + MktOff.realizedPool) 8 x ∨
    inSpan (mData + MktOff.insurance) 8 x ∨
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
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))

/-- Svm-level S1(a) invariant: when `deficitMode == 0`, OI equals rawBasis and ADL = ADL_ONE. -/
def SvmMktNoBankruptcyNoAdl (mData : Ptr) (s : SvmState) : Prop :=
  s.readU8 (mData + MktOff.deficitMode) = 0 →
    s.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧
    s.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
    s.readU64 (mData + MktOff.adlLong) = ADL_ONE ∧
    s.readU64 (mData + MktOff.adlShort) = ADL_ONE

/-- Svm-level ADL pro-rata invariant: `oi ≤ rawBasis`, `adl ≤ ADL_ONE`, `adl * rawBasis ≤ ADL_ONE * oi`. -/
def SvmMktAdlProRataInv (mData : Ptr) (s : SvmState) : Prop :=
  (s.readU64 (mData + MktOff.oiLong)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∧
  (s.readU64 (mData + MktOff.oiShort)).toNat ≤ (s.readU64 (mData + MktOff.rawBasisShort)).toNat ∧
  (s.readU64 (mData + MktOff.adlLong)).toNat ≤ ADL_ONE.toNat ∧
  (s.readU64 (mData + MktOff.adlShort)).toNat ≤ ADL_ONE.toNat ∧
  (s.readU64 (mData + MktOff.adlLong)).toNat * (s.readU64 (mData + MktOff.rawBasisLong)).toNat ≤
    ADL_ONE.toNat * (s.readU64 (mData + MktOff.oiLong)).toNat ∧
  (s.readU64 (mData + MktOff.adlShort)).toNat * (s.readU64 (mData + MktOff.rawBasisShort)).toNat ≤
    ADL_ONE.toNat * (s.readU64 (mData + MktOff.oiShort)).toNat

/-- Composable summary postcondition for `tradeCore` / `tradeNettedCore` sub-steps. -/
def TradeCorePost (dData mData fLData fSData : Ptr) (nStack : Nat) (s s' : SvmState) : Prop :=
  memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) ∧
  StackStep s s' nStack ∧
  (s'.readU64 (dData + DexOff.totalCapital)).toNat + (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
    (s'.readU64 (dData + DexOff.totalResidual)).toNat + (s'.readU64 (dData + DexOff.totalRewards)).toNat =
  (s.readU64 (dData + DexOff.totalCapital)).toNat + (s.readU64 (dData + DexOff.totalInsurance)).toNat +
    (s.readU64 (dData + DexOff.totalResidual)).toNat + (s.readU64 (dData + DexOff.totalRewards)).toNat ∧
  (s.readU64 (mData + MktOff.insurance)).toNat ≤ (s'.readU64 (mData + MktOff.insurance)).toNat ∧
  (s.readU8 (mData + MktOff.deficitMode) = 0 → s'.readU8 (mData + MktOff.deficitMode) = 0) ∧
  SvmMktNoBankruptcyNoAdl mData s' ∧
  SvmMktAdlProRataInv mData s' ∧
  (∃ gain loss haircut : Nat,
    haircut + (s'.readU64 (mData + MktOff.totalPosPnl)).toNat + (s.readU64 (mData + MktOff.realizedPool)).toNat + loss =
      (s.readU64 (mData + MktOff.totalPosPnl)).toNat + (s'.readU64 (mData + MktOff.realizedPool)).toNat + gain)

theorem TradeCorePost.mono {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s' : SvmState}
    (h : TradeCorePost dData mData fLData fSData n1 s s') (hle : n1 ≤ n2) :
    TradeCorePost dData mData fLData fSData n2 s s' :=
  ⟨h.1, h.2.1.mono hle, h.2.2⟩

theorem TradeCorePost.symm_pfl {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (h : TradeCorePost dData mData fSData fLData n s s') :
    TradeCorePost dData mData fLData fSData n s s' :=
  ⟨memEqOutside_weaken h.1 (fun _ hx => hx.elim Or.inl (fun hf => Or.inr hf.symm_pfl)), h.2⟩

theorem TradeCorePost.trans {dData mData fLData fSData : Ptr} {n1 n2 : Nat} {s s1 s2 : SvmState}
    (h1 : TradeCorePost dData mData fLData fSData n1 s s1)
    (h2 : TradeCorePost dData mData fLData fSData n2 s1 s2) :
    TradeCorePost dData mData fLData fSData (n1 + n2) s s2 := by
  rcases h1 with ⟨m1, st1, b1, ins1, d01, _, _, g1, l1, hc1, p41⟩
  rcases h2 with ⟨m2, st2, b2, ins2, d02, nb2, adl2, g2, l2, hc2, p42⟩
  exact ⟨fun x hx => by rw [m2 x hx, m1 x hx], st1.trans st2, by omega, Nat.le_trans ins1 ins2,
    fun h0 => d02 (d01 h0), nb2, adl2, ⟨g1 + g2, l1 + l2, hc1 + hc2, by omega⟩⟩

theorem TradeCorePost.refl {dData mData fLData fSData : Ptr} (n : Nat) (s : SvmState)
    (hNb : SvmMktNoBankruptcyNoAdl mData s) (hAdl : SvmMktAdlProRataInv mData s) :
    TradeCorePost dData mData fLData fSData n s s :=
  ⟨memEqOutside_refl _ _, StackStep.refl s n, rfl, Nat.le_refl _, fun h => h, hNb, hAdl, ⟨0, 0, 0, by omega⟩⟩

theorem TradeCorePost.of_pflOnly {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hNb : SvmMktNoBankruptcyNoAdl mData s) (hAdl : SvmMktAdlProRataInv mData s)
    (hMem : memEqOutside s'.mem s.mem (MemStackOr (fun x => PflMutableFootprint fLData x ∨ PflMutableFootprint fSData x)))
    (hSt : StackStep s s' n) :
    TradeCorePost dData mData fLData fSData n s s' := by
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
  refine ⟨memEqOutside_weaken hMem (fun _ h => h.elim Or.inl fun h => Or.inr (h.elim
      (fun hl => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))))))))))))))
      (fun hs => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs))))))))))))))))))))),
    hSt, by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide), hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
    by rw [hEqM MktOff.insurance (by decide)]; exact Nat.le_refl _, fun h0 => by rw [hEqDef]; exact h0,
    hMktPres.1, hMktPres.2, ⟨0, 0, 0, by rw [hEqM MktOff.totalPosPnl (by decide), hEqM MktOff.realizedPool (by decide)]; omega⟩⟩

theorem TradeCorePost.of_accMem {dData mData fLData fSData : Ptr} {n : Nat} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hNb : SvmMktNoBankruptcyNoAdl mData s) (hAdl : SvmMktAdlProRataInv mData s)
    (hAcc : AccMemUnchanged s s') (hSt : StackStep s s' n) :
    TradeCorePost dData mData fLData fSData n s s' :=
  TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hNb hAdl
    (memEqOutside_weaken hAcc (fun _ h => Or.inl h)) hSt

theorem TradeCoreFootprint.preserves_mkt_readU64 {dData mData fLData fSData o : Ptr} {s s' : SvmState}
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hFit : o.toNat + 8 ≤ MktOff.size.toNat)
    (hDisj :
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true ∧
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true ∧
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
  rcases hDisj with ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩
  exact hm.memEqOutside_readU64 (off := o) hFit hMem fun x hx hr => by
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact spanValid_disj_other_acct hm hd hFit (by decide) (spansDisjoint_symm hDM) hx h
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
    · exact spanValid_field_disj hm hFit (by decide) d14 hx h
    · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub hFit hx)
    · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub hFit hx)

/-- Lift `settleAndRefreshLeg` (with `allowBankrupt = false`) on `fLData` directly into `TradeCorePost`! -/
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
    TradeCorePost dData mData fLData fSData 56 s s' ∧
    s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong) ∧
    s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort) ∧
    s'.readU64 (mData + MktOff.rawBasisLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧
    s'.readU64 (mData + MktOff.rawBasisShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
    s'.readU64 (mData + MktOff.adlLong) = s.readU64 (mData + MktOff.adlLong) ∧
    s'.readU64 (mData + MktOff.adlShort) = s.readU64 (mData + MktOff.adlShort) ∧
    s'.readU64 (mData + MktOff.rewardBps) = s.readU64 (mData + MktOff.rewardBps) ∧
    (s.readU8 (mData + MktOff.deficitMode) ≠ 0 →
      (0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨ 0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
      s'.readU8 (mData + MktOff.deficitMode) ≠ 0) := by
  have hS := kernel_settleAndRefreshLeg_spec dData mData fLData slotIdx curSlot sf false false s s'
    hd hm hfL hIdx hDM hDFL hMFL hSp hok
  rcases hS with ⟨hM, hSt, h4b, _, _, _, hAb, hDef0, hDefNe, gain, hc, _, hP4⟩
  have hSf0 : sf = 0 := hAb rfl
  have hEqD : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalCapital, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := DexOff.totalResidual, size := 8 } = true →
      s'.readU64 (dData + o) = s.readU64 (dData + o) := fun o hf' d1 d2 =>
    hd.memEqOutside_readU64 (off := o) hf' hM fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact spanValid_field_disj hd hf' (by decide) d1 hx h
      · exact spanValid_field_disj hd hf' (by decide) d2 hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm hf' (by decide) hDM hx h
      · exact not_inSpan_of_spansDisjoint hDFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hd.inSpan_sub hf' hx)
  have hEqM : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.realizedPool, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.totalPosPnl, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.deficitMode, size := 1 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.lastRampSlot, size := 8 } = true →
      s'.readU64 (mData + o) = s.readU64 (mData + o) := fun o hf' d1 d2 d3 d4 =>
    hm.memEqOutside_readU64 (off := o) hf' hM fun x hx hr => by
      rcases hr with h | h | h | h | h | h | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
      · exact spanValid_field_disj hm hf' (by decide) d3 hx h
      · exact spanValid_field_disj hm hf' (by decide) d4 hx h
      · exact not_inSpan_of_spansDisjoint hMFL ((syncLegFootprint_sub_pflMut hfL hIdx h).subset_pfl hfL) (hm.inSpan_sub hf' hx)
  have hOiL := hEqM MktOff.oiLong (by decide) (by decide) (by decide) (by decide) (by decide)
  have hOiS := hEqM MktOff.oiShort (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRawL := hEqM MktOff.rawBasisLong (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRawS := hEqM MktOff.rawBasisShort (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAdlL := hEqM MktOff.adlLong (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAdlS := hEqM MktOff.adlShort (by decide) (by decide) (by decide) (by decide) (by decide)
  have hIns := hEqM MktOff.insurance (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRew := hEqM MktOff.rewardBps (by decide) (by decide) (by decide) (by decide) (by decide)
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
      rcases hr with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdx h))))))))))))))))))))
  refine ⟨⟨hMemTC, hSt,
    by rw [hEqD DexOff.totalInsurance (by decide) (by decide) (by decide), hEqD DexOff.totalRewards (by decide) (by decide) (by decide)]; omega,
    by rw [hIns]; exact Nat.le_refl _, hDef0 hSf0, hNb', hAdl',
    ⟨gain, _, hc, by rw [hSf0] at hP4; rw [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hP4; exact hP4⟩⟩,
    hOiL, hOiS, hRawL, hRawS, hAdlL, hAdlS, hRew, fun hne ho => hDefNe ho hne⟩

/-- Helper: fee debit (`cL/cS` optional) + `creditTradeFee` + `updatePremiumEwma` preserves `TradeCorePost`! -/
private theorem tradeCorePost_of_feeBlock (dData mData fLData fSData qty execPrice markP oiRef fee : UInt64)
    (debitBoth : Bool) (s s' : SvmState)
    (hd : DexPtrValid dData) (hm : MktPtrValid mData) (hfL : PflPtrValid fLData) (hfS : PflPtrValid fSData)
    (hDM : spansDisjoint dData DexOff.size mData MktOff.size)
    (hDFL : spansDisjoint dData DexOff.size fLData PflOff.size)
    (hDFS : spansDisjoint dData DexOff.size fSData PflOff.size)
    (hMFL : spansDisjoint mData MktOff.size fLData PflOff.size)
    (hMFS : spansDisjoint mData MktOff.size fSData PflOff.size)
    (hSp : StackRoom s 32)
    (hRewLe : (s.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat)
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
    TradeCorePost dData mData fLData fSData 32 s s' := by
  -- Extract `s1` (after Pfl capital store(s)) + `totalFee` + `creditTradeFee` + `updatePremiumEwma`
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
  have hP01 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hNb hAdl hM01
    (by unfold StackStep; rw [hSp01]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s s1 0)
  have hRew1 : s1.readU64 (mData + MktOff.rewardBps) = s.readU64 (mData + MktOff.rewardBps) :=
    hm.memEqOutside_readU64 (off := MktOff.rewardBps) (by decide) hM01 fun x hx hr => by
      rcases hr with h | h
      · exact not_inSpan_of_spansDisjoint hMFL (h.subset_pfl hfL) (hm.inSpan_sub (by decide) hx)
      · exact not_inSpan_of_spansDisjoint hMFS (h.subset_pfl hfS) (hm.inSpan_sub (by decide) hx)
  rw [bind_ok_iff] at hTail; rcases hTail with ⟨_, s2, hCred, hEwma⟩
  have hSp1 : StackRoom s1 32 := by unfold StackRoom at hSp ⊢; rw [hSp01]; exact hSp
  have hC := kernel_creditTradeFee_spec dData mData totalFee s1 s2 hd hm hDM (hSp1.mono (by omega)) (by rw [hRew1]; exact hRewLe) hCred
  rcases hC with ⟨hM12, hSt12, _, _, _, _, hMIns2, _, h3b⟩
  have ⟨hM23, hSt23⟩ := kernel_updatePremiumEwma_spec mData qty execPrice markP oiRef fee s2 s' hm (hSt12.room_after (need := 24) hSp1) hEwma
  -- `creditTradeFee` + `updatePremiumEwma` do not touch `totalResidual`, `realizedPool`, `totalPosPnl`, `oi*`, `raw*`, `adl*`, `deficitMode`
  have hEqR12 : s2.readU64 (dData + DexOff.totalResidual) = s1.readU64 (dData + DexOff.totalResidual) :=
    hd.memEqOutside_readU64 (by decide) hM12 fun x hx hr => by
      rcases hr with h | h | h | h | h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_field_disj hd (by decide) (by decide) (by decide) hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
      · exact spanValid_disj_other_acct hd hm (by decide) (by decide) hDM hx h
  have hEqD23 : ∀ o : UInt64, o.toNat + 8 ≤ DexOff.size.toNat → s'.readU64 (dData + o) = s2.readU64 (dData + o) := fun o hf' =>
    hd.memEqOutside_readU64 (off := o) hf' hM23 fun x hx hr => spanValid_disj_other_acct hd hm hf' (by decide) hDM hx hr
  have hEqM12 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.insurance, size := 8 } = true →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.rewardAccrued, size := 8 } = true →
      s2.readU64 (mData + o) = s1.readU64 (mData + o) := fun o hf' d1 d2 =>
    hm.memEqOutside_readU64 (off := o) hf' hM12 fun x hx hr => by
      rcases hr with h | h | h | h | h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_disj_other_acct hm hd hf' (by decide) (spansDisjoint_symm hDM) hx h
      · exact spanValid_field_disj hm hf' (by decide) d1 hx h
      · exact spanValid_field_disj hm hf' (by decide) d2 hx h
  have hEqM23 : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat →
      ({ off := o, size := 8 } : FieldSpan).disjoint { off := MktOff.premiumEwma, size := 8 } = true →
      s'.readU64 (mData + o) = s2.readU64 (mData + o) := fun o hf' d1 =>
    hm.memEqOutside_readU64 (off := o) hf' hM23 fun x hx hr => spanValid_field_disj hm hf' (by decide) d1 hx hr
  have hEqDef13 : s'.readU8 (mData + MktOff.deficitMode) = s1.readU8 (mData + MktOff.deficitMode) := by
    have hInM : inSpan (mData + MktOff.deficitMode) 1 (mData + MktOff.deficitMode) :=
      ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    rw [hm.memEqOutside_readU8 (by decide) hM23 (fun hr => spanValid_field_disj hm (by decide) (by decide) (by decide) hInM hr),
        hm.memEqOutside_readU8 (by decide) hM12 (fun hr => by
          rcases hr with h | h | h | h | h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInM h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInM h
          · exact spanValid_disj_other_acct hm hd (by decide) (by decide) (spansDisjoint_symm hDM) hInM h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h
          · exact spanValid_field_disj hm (by decide) (by decide) (by decide) hInM h)]
  have hM13 : memEqOutside s'.mem s1.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) := fun x hx => by
    rw [hM23 x (fun h => hx (h.elim Or.inl (fun hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))))))))))))))))),
        hM12 x (fun h => hx (h.elim Or.inl (fun hr => Or.inr (by
          rcases hr with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))]
  have hP13 : TradeCorePost dData mData fLData fSData 32 s1 s' := by
    have hNb1 := hP01.2.2.2.2.2.1; have hAdl1 := hP01.2.2.2.2.2.2.1
    refine ⟨hM13, hSt12.trans hSt23,
      by rw [hEqD23 DexOff.totalCapital (by decide), hEqD23 DexOff.totalInsurance (by decide),
             hEqD23 DexOff.totalResidual (by decide), hEqD23 DexOff.totalRewards (by decide), hEqR12]; omega,
      by rw [hEqM23 MktOff.insurance (by decide) (by decide), hMIns2]; omega,
      fun h0 => by rw [hEqDef13]; exact h0,
      fun h0 => by
        rw [hEqDef13] at h0
        rw [hEqM23 MktOff.oiLong (by decide) (by decide), hEqM12 MktOff.oiLong (by decide) (by decide) (by decide),
            hEqM23 MktOff.oiShort (by decide) (by decide), hEqM12 MktOff.oiShort (by decide) (by decide) (by decide),
            hEqM23 MktOff.rawBasisLong (by decide) (by decide), hEqM12 MktOff.rawBasisLong (by decide) (by decide) (by decide),
            hEqM23 MktOff.rawBasisShort (by decide) (by decide), hEqM12 MktOff.rawBasisShort (by decide) (by decide) (by decide),
            hEqM23 MktOff.adlLong (by decide) (by decide), hEqM12 MktOff.adlLong (by decide) (by decide) (by decide),
            hEqM23 MktOff.adlShort (by decide) (by decide), hEqM12 MktOff.adlShort (by decide) (by decide) (by decide)]
        exact hNb1 h0,
      by unfold SvmMktAdlProRataInv at hAdl1 ⊢
         rw [hEqM23 MktOff.oiLong (by decide) (by decide), hEqM12 MktOff.oiLong (by decide) (by decide) (by decide),
             hEqM23 MktOff.oiShort (by decide) (by decide), hEqM12 MktOff.oiShort (by decide) (by decide) (by decide),
             hEqM23 MktOff.rawBasisLong (by decide) (by decide), hEqM12 MktOff.rawBasisLong (by decide) (by decide) (by decide),
             hEqM23 MktOff.rawBasisShort (by decide) (by decide), hEqM12 MktOff.rawBasisShort (by decide) (by decide) (by decide),
             hEqM23 MktOff.adlLong (by decide) (by decide), hEqM12 MktOff.adlLong (by decide) (by decide) (by decide),
             hEqM23 MktOff.adlShort (by decide) (by decide), hEqM12 MktOff.adlShort (by decide) (by decide) (by decide)]
         exact hAdl1,
      ⟨0, 0, 0, by
        rw [hEqM23 MktOff.totalPosPnl (by decide) (by decide), hEqM12 MktOff.totalPosPnl (by decide) (by decide) (by decide),
            hEqM23 MktOff.realizedPool (by decide) (by decide), hEqM12 MktOff.realizedPool (by decide) (by decide) (by decide)]; omega⟩⟩
  exact (hP01.trans hP13).mono (by omega)

/-- Helper: storing `(oiL', oiS', rL', rS', adlL', adlS')` (plus optional `activeLegs` & leg fields)
    establishes `TradeCorePost` whenever `oiL' ≤ rL'`, `oiS' ≤ rS'`, `adlL' = deriveAdl oiL' rL'`,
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
    TradeCorePost dData mData fLData fSData 0 s s' := by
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
  have hMemTC : memEqOutside s'.mem s.mem (MemStackOr (TradeCoreFootprint dData mData fLData fSData)) :=
    memEqOutside_weaken hMem fun _ hr => Or.inr (by
      rcases hr with h | h | h | h | h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))))))
  refine ⟨hMemTC, by unfold StackStep; rw [hSpEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
           hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
    by rw [hEqM MktOff.insurance (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact Nat.le_refl _,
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
              deriveAdlNat_mul_le _ _ hLeL, deriveAdlNat_mul_le _ _ hLeS⟩,
    ⟨0, 0, 0, by
      rw [hEqM MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hEqM MktOff.realizedPool (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; omega⟩⟩

private theorem writeU64_stackSp (s : SvmState) (p v : UInt64) : (s.writeU64 p v).stackSp = s.stackSp := rfl
private theorem writeU8_stackSp (s : SvmState) (p : UInt64) (v : UInt8) : (s.writeU8 p v).stackSp = s.stackSp := rfl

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
    (hRewLe : (s.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat)
    (hNb : SvmMktNoBankruptcyNoAdl mData s)
    (hAdl : SvmMktAdlProRataInv mData s)
    (hok : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    TradeCorePost dData mData fLData fSData 720 s s' := by
  have hNW_M := fun o hf' => (hm.off_noWrap (off := o) (w := 8) hf' (by decide)).2.1
  unfold Program.tradeCore at hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU8_ok hok
  have hok := bind_loadU8_ok hok; have hok := bind_loadU64_ok hok
  have hok := bind_loadU64_ok hok; have hok := bind_loadU64_ok hok
  have ⟨_, hok⟩ := bind_require_ok hok
  have hok := bind_loadU8_ok hok
  rw [bind_ok_iff] at hok; rcases hok with ⟨curSlot, sClk, hClk, hok⟩
  have ⟨_, hAccClk, hStClk⟩ := getClockSlot_step curSlot s sClk (hSp.mono (by omega)) hClk
  have hPClk := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hNb hAdl hAccClk hStClk
  have hRewClk : (sClk.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
    rw [hm.memEqOutside_readU64 (R := fun _ => False) (by decide) (memEqOutside_weaken hAccClk (fun _ h => Or.inl h)) (fun _ _ h => h)]
    exact hRewLe
  have hSpClk : StackRoom sClk 680 := hStClk.room_after (need := 680) hSp
  have hok := bind_loadU64_ok hok
  -- Abstract trailing `log64` (preserves `mem` and `stackSp` identically!)
  have hTailLog : ∀ (sBody : SvmState),
      TradeCorePost dData mData fLData fSData 680 sClk sBody →
      (do
        let __do_lift ← loadU64 mData MktOff.markPrice
        log64 EvtTag.trade ((sClk.readU64 (mData + MktOff.marketId) <<< 8) ||| (s.readU8 (argsPtr + 8)).toUInt64)
          (s.readU64 (argsPtr + 16)) (s.readU64 (argsPtr + 24)) __do_lift) sBody = .ok () s' →
      TradeCorePost dData mData fLData fSData 720 s s' := fun sBody hPB hLog => by
    have hLog := bind_loadU64_ok hLog
    have ⟨hMemL, hSpL⟩ := log64_spec _ _ _ _ _ sBody s' hLog
    have hPL : TradeCorePost dData mData fLData fSData 0 sBody s' :=
      TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hPB.2.2.2.2.2.1 hPB.2.2.2.2.2.2.1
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
    have hP1 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hPClk.2.2.2.2.2.1 hPClk.2.2.2.2.2.2.1
      (memEqOutside_weaken hM1 fun _ hr => Or.inr (Or.inl (hr.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxL h)))))))))
      (by unfold StackStep; rw [hSp1]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep sClk s1 0)
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨slotS, s2, hFS, hMode0⟩
    have ⟨hIdxS, hSp2, hM2⟩ := findOrAllocLegSlot_spec fSData mktKeyPtr mid slotS s1 s2 hfS hFS
    have hP2 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP1.2.2.2.2.2.1 hP1.2.2.2.2.2.2.1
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
    have hP45 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP04.2.2.2.2.2.1 hP04.2.2.2.2.2.2.1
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
    have hP56 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP05.2.2.2.2.2.1 hP05.2.2.2.2.2.2.1
      (WritesWithin.mulDiv64Ceil_stack_frame _ _ POS_SCALE openNot s5 s6 (hSp5r.mono (by omega)).1 hSp5r.2 hON)
      (StackStep.of_mulDiv (hSp5r.mono (by omega)) hSp6)
    have ⟨_, hMode0⟩ := bind_require_ok hMode0
    have hSp6r : StackRoom s6 544 := hP56.2.1.room_after (need := 544) hSp5r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddL, s7, hRAL, hMode0⟩
    have ⟨hA7, hSt7, hRALEq⟩ := postAdlRawAddU64_spec qty _ _ rawAddL s6 s7 (hSp6r.mono (by omega)) hRAL
    have hP67 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP56.2.2.2.2.2.1 hP56.2.2.2.2.2.2.1 hA7 hSt7
    have hSp7r : StackRoom s7 536 := hSt7.room_after (need := 536) hSp6r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨rawAddS, s8, hRAS, hMode0⟩
    have ⟨hA8, hSt8, hRASEq⟩ := postAdlRawAddU64_spec qty _ _ rawAddS s7 s8 (hSp7r.mono (by omega)) hRAS
    have hP78 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP67.2.2.2.2.2.1 hP67.2.2.2.2.2.2.1 hA8 hSt8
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
    have hP89 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP78.2.2.2.2.2.1 hP78.2.2.2.2.2.2.1 hA9 hSt9
    have hP09 := (((hP05.trans hP56).trans hP67).trans hP78).trans hP89
    have hSp9r : StackRoom s9 512 := hSt9.room_after (need := 512) hSp8r
    have hRew9 : (s9.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
      rw [TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hP09.1]; exact hRewClk
    -- Optional fee block
    have hAfterFee : ∃ s10, TradeCorePost dData mData fLData fSData 32 s9 s10 ∧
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
          hd hm hfL hfS hDM hDFL hDFS hMFL hMFS (hSp9r.mono (by omega)) hRew9 hP09.2.2.2.2.2.1 hP09.2.2.2.2.2.2.1 hBlkOk
        exact ⟨s10, hPF, hTail⟩
      · exact ⟨s9, TradeCorePost.refl 32 s9 hP09.2.2.2.2.2.1 hP09.2.2.2.2.2.2.1, hFeeZero⟩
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
    -- Combine `s10 -> s11` via `TradeCorePost` (stack writes absorbed into `MemStackOr`!)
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
    have hP10_11 : TradeCorePost dData mData fLData fSData 16 s10 (s11g.writeU64 (mData + MktOff.adlShort) adlS') := by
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
      refine ⟨memEqOutside_weaken hM10_11 (fun _ hx => hx.elim Or.inl fun hr => Or.inr (by
        rcases hr with h | h | h | h | h | h | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))))))),
        hSt10_11,
        by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
               hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
        by rw [hEqM MktOff.insurance (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact Nat.le_refl _,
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
                  deriveAdlNat_mul_le _ _ hOiLeRL, deriveAdlNat_mul_le _ _ hOiLeRS⟩,
        ⟨0, 0, 0, by
          rw [hEqM MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hEqM MktOff.realizedPool (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; omega⟩⟩
    have hP0_11 := hP0_10.trans hP10_11
    have hSp11r : StackRoom (s11g.writeU64 (mData + MktOff.adlShort) adlS') 464 := hP10_11.2.1.room_after (need := 464) hSp10r
    -- Final 4 calls: `syncLegMargins` × 2 + `requirePortfolioIm` × 2 + `log64`
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s12, hSyL, hMode0⟩
    have ⟨hMSyL, hStSyL, _⟩ := kernel_syncLegMargins_spec mData fLData slotL curSlot _ s12 hfL hIdxL (hSp11r.mono (by omega)) hSyL
    have hP11_12 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP0_11.2.2.2.2.2.1 hP0_11.2.2.2.2.2.2.1
      (memEqOutside_weaken hMSyL fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdxL hp)))) hStSyL
    have hSp12r : StackRoom s12 424 := hStSyL.room_after (need := 424) hSp11r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s13, hSyS, hMode0⟩
    have ⟨hMSyS, hStSyS, _⟩ := kernel_syncLegMargins_spec mData fSData slotS curSlot s12 s13 hfS hIdxS (hSp12r.mono (by omega)) hSyS
    have hP12_13 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP11_12.2.2.2.2.2.1 hP11_12.2.2.2.2.2.2.1
      (memEqOutside_weaken hMSyS fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inr (syncLegFootprint_sub_pflMut hfS hIdxS hp)))) hStSyS
    have hSp13r : StackRoom s13 384 := hStSyS.room_after (need := 384) hSp12r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s14, hImL, hMode0⟩
    have ⟨hAImL, hStImL, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s13 s14 hfL (hSp13r.mono (by omega)) hImL
    have hP13_14 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP12_13.2.2.2.2.2.1 hP12_13.2.2.2.2.2.2.1 hAImL hStImL
    have hSp14r : StackRoom s14 192 := hStImL.room_after (need := 192) hSp13r
    rw [bind_ok_iff] at hMode0; rcases hMode0 with ⟨_, s15, hImS, hLog⟩
    have ⟨hAImS, hStImS, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s14 s15 hfS hSp14r hImS
    have hP14_15 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP13_14.2.2.2.2.2.1 hP13_14.2.2.2.2.2.2.1 hAImS hStImS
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
          rcases hr with h | h | h | h | h | h | h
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
      have hP23 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP02.2.2.2.2.2.1 hP02.2.2.2.2.2.2.1 hA3 hSt3
      have hSp3r : StackRoom s3 560 := hSt3.room_after (need := 560) hSp2r
      rcases hCapStep _ _ _ s3 _ (hSp3r.mono (by omega)) hMode1 with ⟨capS, s4, hA4, hSt4, hCapSEq, hMode1⟩
      have hP34 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP23.2.2.2.2.2.1 hP23.2.2.2.2.2.2.1 hA4 hSt4
      have hSp4r : StackRoom s4 552 := hSt4.room_after (need := 552) hSp3r
      dsimp only at hMode1
      have ⟨hQtyCap, hMode1⟩ := bind_require_ok hMode1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hQtyCap
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redL, s5, hRedL, hMode1⟩
      have ⟨hA5, hSt5, hRedLEq⟩ := proportionalRawRedU64_spec qty _ _ _ redL s4 s5 (hSp4r.mono (by omega)) hRedL
      have hP45 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP34.2.2.2.2.2.1 hP34.2.2.2.2.2.2.1 hA5 hSt5
      have hSp5r : StackRoom s5 544 := hSt5.room_after (need := 544) hSp4r
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨redS, s6, hRedS, hMode1⟩
      have ⟨hA6, hSt6, hRedSEq⟩ := proportionalRawRedU64_spec qty _ _ _ redS s5 s6 (hSp5r.mono (by omega)) hRedS
      have hP56 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP45.2.2.2.2.2.1 hP45.2.2.2.2.2.2.1 hA6 hSt6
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
      -- Establish `s6 -> s7` via `TradeCorePost` (identical pattern to Mode 0!)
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
      have hP6_7 : TradeCorePost dData mData fLData fSData 16 s6 (s7g.writeU64 (mData + MktOff.adlShort) adlS') := by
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
        have hLeL := UInt64.le_iff_toNat_le.mp hOiLeReq.1
        have hLeS := UInt64.le_iff_toNat_le.mp hOiLeReq.2
        refine ⟨memEqOutside_weaken hM6_7 (fun _ hx => hx.elim Or.inl fun hr => Or.inr (by
          rcases hr with h | h | h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))) )),
          hStAL.trans hStAS,
          by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide),
                 hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
          by rw [hEqM MktOff.insurance (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact Nat.le_refl _,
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
                    deriveAdlNat_mul_le _ _ hLeL, deriveAdlNat_mul_le _ _ hLeS⟩,
          ⟨0, 0, 0, by
            rw [hEqM MktOff.totalPosPnl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hEqM MktOff.realizedPool (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; omega⟩⟩
      have hP07 := hP06.trans hP6_7
      have hSp7r : StackRoom (s7g.writeU64 (mData + MktOff.adlShort) adlS') 520 := hP6_7.2.1.room_after (need := 520) hSp6r
      -- Leg rawBasis stores + optional `SIDE_FLAT` / `activeLegs` decrements
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s8a, hWL, hMode1⟩; rw [storeU64_ok_iff] at hWL
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s8b, hWS, hMode1⟩; rw [storeU64_ok_iff] at hWS
      have hLpL := legPtrAt_spanValid hfL hIdxL; have hLpS := legPtrAt_spanValid hfS hIdxS
      have hP7_8b : TradeCorePost dData mData fLData fSData 0 (s7g.writeU64 (mData + MktOff.adlShort) adlS') s8b :=
        TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP07.2.2.2.2.2.1 hP07.2.2.2.2.2.2.1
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
          ∃ st1, TradeCorePost dData mData fX (if fX = fLData then fSData else fLData) 0 st st1 ∧ hRest st1 = .ok () st' := by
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
          refine ⟨st1, ⟨memEqOutside_weaken hMem1 (fun _ hr => Or.inr (hr.elim
              (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
              (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))),
            by unfold StackStep; rw [hSpA]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
            by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide), hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
            by rw [hEqM MktOff.insurance (by decide) (by decide)]; exact Nat.le_refl _,
            fun h0 => by rw [hEqDef]; exact h0,
            fun h0 => by
              rw [hEqDef] at h0; rw [hEqM MktOff.oiLong (by decide) (by decide), hEqM MktOff.oiShort (by decide) (by decide),
                  hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
                  hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact hNb' h0,
            by unfold SvmMktAdlProRataInv at hAdl' ⊢
               rw [hEqM MktOff.oiLong (by decide) (by decide), hEqM MktOff.oiShort (by decide) (by decide),
                   hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
                   hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact hAdl',
            ⟨0, 0, 0, by rw [hEqM MktOff.totalPosPnl (by decide) (by decide), hEqM MktOff.realizedPool (by decide) (by decide)]; omega⟩⟩, hT⟩
        · exact ⟨st, TradeCorePost.refl 0 st hNb' hAdl', hF⟩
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
      have hP8_9 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP08.2.2.2.2.2.1 hP08.2.2.2.2.2.2.1
        (memEqOutside_weaken hMSyL fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdxL hp)))) hStSyL
      have hSp9r : StackRoom s9 480 := hStSyL.room_after (need := 480) hSp8r
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s10, hSyS, hMode1⟩
      have ⟨hMSyS, hStSyS, _⟩ := kernel_syncLegMargins_spec mData fSData slotS curSlot s9 s10 hfS hIdxS (hSp9r.mono (by omega)) hSyS
      have hP9_10 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP8_9.2.2.2.2.2.1 hP8_9.2.2.2.2.2.2.1
        (memEqOutside_weaken hMSyS fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inr (syncLegFootprint_sub_pflMut hfS hIdxS hp)))) hStSyS
      have hSp10r : StackRoom s10 440 := hStSyS.room_after (need := 440) hSp9r
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s11, hSpr, hMode1⟩
      have ⟨hMSpr, hStSpr, _, _⟩ := kernel_applyExecSpread_spec mData fSData fLData qty execPrice _ s10 s11 hfS hfL (spansDisjoint_symm hLS) (hSp10r.mono (by omega)) hSpr
      have hP10_11 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP9_10.2.2.2.2.2.1 hP9_10.2.2.2.2.2.2.1
        (memEqOutside_weaken hMSpr fun _ h => h.elim Or.inl (fun hp => Or.inr (hp.elim
          (fun hs => Or.inr (Or.inr (Or.inr (Or.inl hs)))) (fun hl => Or.inl (Or.inr (Or.inr (Or.inl hl))))))) hStSpr
      have hSp11r : StackRoom s11 424 := hStSpr.room_after (need := 424) hSp10r
      have hMode1 := bind_loadU64_ok hMode1
      have hOptIm : ∃ s12, TradeCorePost dData mData fLData fSData 192 s11 s12 ∧
          (Program.freeLegIfEmpty fLData slotL >>= fun _ =>
            Program.freeLegIfEmpty fSData slotS >>= fun _ =>
            loadU64 mData MktOff.markPrice >>= fun __do_lift =>
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) s12 = .ok () s' := by
        rcases ite_sol_cases hMode1 with hIm | hSkip
        · rcases ite_sol_cases hIm with hImS | hImL
          · rw [bind_ok_iff] at hImS; rcases hImS with ⟨_, s12, hI, hT⟩
            have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s11 s12 hfS (hSp11r.mono (by omega)) hI
            exact ⟨s12, TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP10_11.2.2.2.2.2.1 hP10_11.2.2.2.2.2.2.1 hA hSt, hT⟩
          · rw [bind_ok_iff] at hImL; rcases hImL with ⟨_, s12, hI, hT⟩
            have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s11 s12 hfL (hSp11r.mono (by omega)) hI
            exact ⟨s12, TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP10_11.2.2.2.2.2.1 hP10_11.2.2.2.2.2.2.1 hA hSt, hT⟩
        · exact ⟨s11, TradeCorePost.refl 192 s11 hP10_11.2.2.2.2.2.1 hP10_11.2.2.2.2.2.2.1, hSkip⟩
      rcases hOptIm with ⟨s12, hP11_12, hMode1⟩
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s13, hFrL, hMode1⟩
      have ⟨hMFrL, hSpFrL, _, _⟩ := kernel_freeLegIfEmpty_spec fLData slotL s12 s13 hfL hIdxL hFrL
      have hP12_13 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP11_12.2.2.2.2.2.1 hP11_12.2.2.2.2.2.2.1
        (memEqOutside_weaken hMFrL fun _ hr => Or.inr (Or.inl (hr.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxL h)))))))))
        (by unfold StackStep; rw [hSpFrL]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s12 s13 0)
      rw [bind_ok_iff] at hMode1; rcases hMode1 with ⟨_, s14, hFrS, hLog⟩
      have ⟨hMFrS, hSpFrS, _, _⟩ := kernel_freeLegIfEmpty_spec fSData slotS s13 s14 hfS hIdxS hFrS
      have hP13_14 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP12_13.2.2.2.2.2.1 hP12_13.2.2.2.2.2.2.1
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
        have hP01 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hPClk.2.2.2.2.2.1 hPClk.2.2.2.2.2.2.1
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
            have ⟨_, _, hSpq, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ _ q s3 sq (hSp3r.mono (by omega)).1 hCeil
            exact ⟨c, sq, WritesWithin.mulDiv64Ceil_stack_frame _ _ _ q s3 sq (hSp3r.mono (by omega)).1 hSp3r.2 hCeil,
              StackStep.of_mulDiv (hSp3r.mono (by omega)) hSpq, hK⟩
        rcases hCap23 _ hMode23 with ⟨capSell, s4, hA34, hSt34, hMode23⟩
        have hP34 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP03.2.2.2.2.2.1 hP03.2.2.2.2.2.2.1 hA34 hSt34
        have hSp4r : StackRoom s4 560 := hSt34.room_after (need := 560) hSp3r
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨rawXfer, s5, hRed, hMode23⟩
        have ⟨hA5, hSt5, _⟩ := proportionalRawRedU64_spec qty _ _ _ rawXfer s4 s5 (hSp4r.mono (by omega)) hRed
        have hP45 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP34.2.2.2.2.2.1 hP34.2.2.2.2.2.2.1 hA5 hSt5
        have hSp5r : StackRoom s5 552 := hSt5.room_after (need := 552) hSp4r
        have ⟨_, hMode23⟩ := bind_require_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s5a, hWrb, hMode23⟩; rw [storeU64_ok_iff] at hWrb
        have hLpSell := legPtrAt_spanValid hfL hIdxSell
        have hP5_5a : TradeCorePost dData mData fLData fSData 0 s5 s5a :=
          TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP45.2.2.2.2.2.1 hP45.2.2.2.2.2.2.1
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
            TradeCorePost dData mData fX (if fX = fLData then fSData else fLData) 0 st st1 := by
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
          exact ⟨memEqOutside_weaken hMem1 (fun _ hr => Or.inr (hr.elim
              (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
              (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))),
            by unfold StackStep; rw [hSp']; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
            by rw [hEqD DexOff.totalCapital (by decide), hEqD DexOff.totalInsurance (by decide), hEqD DexOff.totalResidual (by decide), hEqD DexOff.totalRewards (by decide)],
            by rw [hEqM MktOff.insurance (by decide) (by decide)]; exact Nat.le_refl _,
            fun h0 => by rw [hEqDef]; exact h0,
            fun h0 => by
              rw [hEqDef] at h0; rw [hEqM MktOff.oiLong (by decide) (by decide), hEqM MktOff.oiShort (by decide) (by decide),
                  hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
                  hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact hNb' h0,
            by unfold SvmMktAdlProRataInv at hAdl' ⊢
               rw [hEqM MktOff.oiLong (by decide) (by decide), hEqM MktOff.oiShort (by decide) (by decide),
                   hEqM MktOff.rawBasisLong (by decide) (by decide), hEqM MktOff.rawBasisShort (by decide) (by decide),
                   hEqM MktOff.adlLong (by decide) (by decide), hEqM MktOff.adlShort (by decide) (by decide)]; exact hAdl',
            ⟨0, 0, 0, by rw [hEqM MktOff.totalPosPnl (by decide) (by decide), hEqM MktOff.realizedPool (by decide) (by decide)]; omega⟩⟩
        have hAfterClr : ∃ s6, TradeCorePost dData mData fLData fSData 0 s5a s6 ∧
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
          · exact ⟨s5a, TradeCorePost.refl 0 s5a hP5_5a.2.2.2.2.2.1 hP5_5a.2.2.2.2.2.2.1, hF⟩
        rcases hAfterClr with ⟨s6, hP5a_6, hMode23⟩
        have hP06 := (((hP03.trans hP34).trans hP45).trans hP5_5a).trans hP5a_6
        have hSp6r : StackRoom s6 552 := (hP5_5a.2.1.trans hP5a_6.2.1).room_after (need := 552) hSp5r
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s7, hSyL, hMode23⟩
        have ⟨hMSyL, hStSyL, _⟩ := kernel_syncLegMargins_spec mData fLData slotSell curSlot s6 s7 hfL hIdxSell (hSp6r.mono (by omega)) hSyL
        have hP6_7 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP06.2.2.2.2.2.1 hP06.2.2.2.2.2.2.1
          (memEqOutside_weaken hMSyL fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inl (syncLegFootprint_sub_pflMut hfL hIdxSell hp)))) hStSyL
        have hSp7r : StackRoom s7 512 := hStSyL.room_after (need := 512) hSp6r
        have hAfterSpr : ∃ s8, TradeCorePost dData mData fLData fSData 16 s7 s8 ∧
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
            exact ⟨s8, TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP6_7.2.2.2.2.2.1 hP6_7.2.2.2.2.2.2.1
              (memEqOutside_weaken hM fun _ h => h.elim Or.inl (fun hp => Or.inr (hp.elim (fun hs => Or.inr (Or.inr (Or.inr (Or.inl hs)))) (fun hl => Or.inl (Or.inr (Or.inr (Or.inl hl))))))) hSt, hT⟩
          · rw [bind_ok_iff] at hS3; rcases hS3 with ⟨_, s8, hSpr, hT⟩
            have ⟨hM, hSt, _, _⟩ := kernel_applyExecSpread_spec mData fLData fSData qty execPrice true s7 s8 hfL hfS hLS (hSp7r.mono (by omega)) hSpr
            exact ⟨s8, TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP6_7.2.2.2.2.2.1 hP6_7.2.2.2.2.2.2.1
              (memEqOutside_weaken hM fun _ h => h.elim Or.inl (fun hp => Or.inr (hp.elim (fun hl => Or.inl (Or.inr (Or.inr (Or.inl hl)))) (fun hs => Or.inr (Or.inr (Or.inr (Or.inl hs))))))) hSt, hT⟩
        rcases hAfterSpr with ⟨s8, hP7_8, hMode23⟩
        have hSp8r : StackRoom s8 496 := hP7_8.2.1.room_after (need := 496) hSp7r
        have hMode23 := bind_loadU64_ok hMode23; have hMode23 := bind_loadU64_ok hMode23
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨fee, s9, hFee, hMode23⟩
        have ⟨_, hA9, hSt9⟩ := computeMarginReq_spec qty _ _ fee s8 s9 (hSp8r.mono (by omega)) hFee
        have hP8_9 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP7_8.2.2.2.2.2.1 hP7_8.2.2.2.2.2.2.1 hA9 hSt9
        have hP09 := ((hP06.trans hP6_7).trans hP7_8).trans hP8_9
        have hSp9r : StackRoom s9 480 := hSt9.room_after (need := 480) hSp8r
        have hRew9 : (s9.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
          rw [TradeCoreFootprint.preserves_mkt_readU64 hd hm hfL hfS hDM hMFL hMFS (by decide) (by decide) hP09.1]; exact hRewClk
        -- Optional buyer fee block
        have hAfterFee23 : ∃ s10, TradeCorePost dData mData fLData fSData 32 s9 s10 ∧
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
              hd hm hfL hfS hDM hDFL hDFS hMFL hMFS (hSp9r.mono (by omega)) hRew9 hP09.2.2.2.2.2.1 hP09.2.2.2.2.2.2.1 hBlkOk, hTail⟩
          · exact ⟨s9, TradeCorePost.refl 32 s9 hP09.2.2.2.2.2.1 hP09.2.2.2.2.2.2.1, hZero⟩
        rcases hAfterFee23 with ⟨s10, hP9_10, hMode23⟩
        have hSp10r : StackRoom s10 448 := hP9_10.2.1.room_after (need := 448) hSp9r
        -- Optional buyer flat-leg init
        have hNeSL : fSData ≠ fLData := fun h => by
          subst h; exact not_inSpan_of_spansDisjoint hLS (⟨Nat.le_refl _, by have : PflOff.size.toNat = 976 := rfl; omega⟩ : inSpan fSData PflOff.size fSData) ⟨Nat.le_refl _, by have : PflOff.size.toNat = 976 := rfl; omega⟩
        have hAfterBuyInit : ∃ s11, TradeCorePost dData mData fLData fSData 0 s10 s11 ∧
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
          · exact ⟨s10, TradeCorePost.refl 0 s10 hP9_10.2.2.2.2.2.1 hP9_10.2.2.2.2.2.2.1, hF⟩
        rcases hAfterBuyInit with ⟨s11, hP10_11, hMode23⟩
        have hSp11r : StackRoom s11 448 := hP10_11.2.1.room_after (need := 448) hSp10r
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s12, hAddRB, hMode23⟩
        have hLpBuy := legPtrAt_spanValid hfS hIdxBuy
        have ⟨hMRB, hSpRB, _⟩ := addU64At_step hLpBuy (by decide) hAddRB
        have hP11_12 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP10_11.2.2.2.2.2.1 hP10_11.2.2.2.2.2.2.1
          (memEqOutside_weaken hMRB fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfS hIdxBuy (hLpBuy.inSpan_sub (by decide) h)))))))))
          (by unfold StackStep; rw [hSpRB]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s11 s12 0)
        have hSp12r : StackRoom s12 448 := hP11_12.2.1.room_after (need := 448) hSp11r
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s13, hSyS, hMode23⟩
        have ⟨hMSyS, hStSyS, _⟩ := kernel_syncLegMargins_spec mData fSData slotBuy curSlot s12 s13 hfS hIdxBuy (hSp12r.mono (by omega)) hSyS
        have hP12_13 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP11_12.2.2.2.2.2.1 hP11_12.2.2.2.2.2.2.1
          (memEqOutside_weaken hMSyS fun _ h => h.elim Or.inl (fun hp => Or.inr (Or.inr (syncLegFootprint_sub_pflMut hfS hIdxBuy hp)))) hStSyS
        have hSp13r : StackRoom s13 408 := hStSyS.room_after (need := 408) hSp12r
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s14, hImS, hMode23⟩
        have ⟨hAImS, hStImS, _⟩ := kernel_requirePortfolioIm_spec fSData freshCtx curSlot s13 s14 hfS (hSp13r.mono (by omega)) hImS
        have hP13_14 := TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP12_13.2.2.2.2.2.1 hP12_13.2.2.2.2.2.2.1 hAImS hStImS
        have hSp14r : StackRoom s14 216 := hStImS.room_after (need := 216) hSp13r
        have hAfterOptImL : ∃ s15, TradeCorePost dData mData fLData fSData 192 s14 s15 ∧
            (Program.freeLegIfEmpty fLData slotSell >>= fun _ =>
              loadU64 mData MktOff.markPrice >>= fun __do_lift =>
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice __do_lift) s15 = .ok () s' := by
          rcases ite_sol_cases hMode23 with h1 | h0
          · rcases ite_sol_cases h1 with hI | h0'
            · rw [bind_ok_iff] at hI; rcases hI with ⟨_, s15, hImL, hTail⟩
              have ⟨hA, hSt, _⟩ := kernel_requirePortfolioIm_spec fLData freshCtx curSlot s14 s15 hfL (hSp14r.mono (by omega)) hImL
              exact ⟨s15, TradeCorePost.of_accMem hd hm hfL hfS hDFL hDFS hMFL hMFS hP13_14.2.2.2.2.2.1 hP13_14.2.2.2.2.2.2.1 hA hSt, hTail⟩
            · exact ⟨s14, TradeCorePost.refl 192 s14 hP13_14.2.2.2.2.2.1 hP13_14.2.2.2.2.2.2.1, h0'⟩
          · exact ⟨s14, TradeCorePost.refl 192 s14 hP13_14.2.2.2.2.2.1 hP13_14.2.2.2.2.2.2.1, h0⟩
        rcases hAfterOptImL with ⟨s15, hP14_15, hMode23⟩
        rw [bind_ok_iff] at hMode23; rcases hMode23 with ⟨_, s16, hFrL, hLog⟩
        have ⟨hMFrL, hSpFrL, _, _⟩ := kernel_freeLegIfEmpty_spec fLData slotSell s15 s16 hfL hIdxSell hFrL
        have hP15_16 := TradeCorePost.of_pflOnly hd hm hfL hfS hDFL hDFS hMFL hMFS hP14_15.2.2.2.2.2.1 hP14_15.2.2.2.2.2.2.1
          (memEqOutside_weaken hMFrL fun _ hr => Or.inr (Or.inl (hr.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_legs hfL hIdxSell h)))))))))
          (by unfold StackStep; rw [hSpFrL]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩ : StackStep s15 s16 0)
        exact hTailLog s16 (((((((hP09.trans hP9_10).trans hP10_11).trans hP11_12).trans hP12_13).trans hP13_14).trans hP14_15).trans hP15_16 |>.mono (by omega)) hLog
      · rw [bind_ok_iff] at hFail; rcases hFail with ⟨_, _, hErr, _⟩
        unfold SolanaM.fail at hErr; cases hErr

/-- Compositional spec of `Program.tradeNettedCore` (Mode 4 atomic auto-netting + flip):
    composes up to 3 `kernel_tradeCore_spec` calls plus `legCloseCapU64` and stack-local `subArgs`,
    preserving `TradeCorePost` (4-bucket conservation, insurance monotonicity, S1(a), ADL pro-rata,
    and P4 pure-`Nat` value conservation) across the entire atomic netted trade! -/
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
    (hRewLe : (s.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat)
    (hNb : SvmMktNoBankruptcyNoAdl mData s)
    (hAdl : SvmMktAdlProRataInv mData s)
    (hok : Program.tradeNettedCore dData mData fBuyer fSeller argsPtr s = .ok () s') :
    TradeCorePost dData mData fBuyer fSeller 2232 s s' := by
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
  have hP01 := TradeCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hNb hAdl hA1 hSt1
  have hSp1r : StackRoom s1 2224 := hSt1.room_after (need := 2224) hSp
  rw [bind_ok_iff] at hok; rcases hok with ⟨closeS, s2, hCS, hok⟩
  have ⟨hA2, hSt2⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG closeS s1 s2 (hSp1r.mono (by omega)) hCS
  have hP12 := TradeCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hP01.2.2.2.2.2.1 hP01.2.2.2.2.2.2.1 hA2 hSt2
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
  have hP23 := TradeCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hP02.2.2.2.2.2.1 hP02.2.2.2.2.2.2.1 hA23 hSt23
  have hP03 := hP02.trans hP23
  have hSp3r : StackRoom s3 2176 := hSt23.room_after (need := 2176) hSp2r
  -- Final phase 3 helper: `if rem2 > 0 then storeU64 8 0 >> storeU64 16 rem2 >> tradeCore fBuyer fSeller else pure ()`
  have hPhase3 : ∀ (rem2 : UInt64) (st : SvmState),
      TradeCorePost dData mData fBuyer fSeller 1512 s st →
      StackRoom st 720 →
      (if rem2 > 0 then do
        storeU64 (s2.stackSp - 40) 8 0
        storeU64 (s2.stackSp - 40) 16 rem2
        Program.tradeCore dData mData fBuyer fSeller (s2.stackSp - 40)
      else pure ()) st = .ok () s' →
      TradeCorePost dData mData fBuyer fSeller 2232 s s' := fun rem2 st hPst hSpSt hStep => by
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
      have hPa := TradeCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPst.2.2.2.2.2.1 hPst.2.2.2.2.2.2.1 hA hStW
      have hP0b := hPst.trans hPa
      have hRewB : (sb.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
        rw [TradeCoreFootprint.preserves_mkt_readU64 hd hm hfB hfS hDM hMFB hMFS (by decide) (by decide) hP0b.1]; exact hRewLe
      have hPTC := kernel_tradeCore_spec dData mData fBuyer fSeller (s2.stackSp - 40) sb s'
        hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (hStW.room_after (need := 720) hSpSt) hRewB hP0b.2.2.2.2.2.1 hP0b.2.2.2.2.2.2.1 hTC
      exact (hP0b.trans hPTC).mono (by omega)
    · rw [pure_ok_iff] at hZero; rcases hZero with ⟨_, hs'⟩; subst s'
      exact hPst.mono (by omega)
  -- Phase 2 helper: optional hand-off (`mode 2` or `mode 3`) followed by `hPhase3`
  have hPhase2 : ∀ (rem1 : UInt64) (st : SvmState),
      TradeCorePost dData mData fBuyer fSeller 776 s st →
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
      TradeCorePost dData mData fBuyer fSeller 2232 s s' := fun rem1 st hPst hSpSt hStep => by
    rcases ite_sol_cases hStep with hPos | hZero
    · rw [bind_ok_iff] at hPos; rcases hPos with ⟨remS, sa, hRS, hPos⟩
      have ⟨hAa, hSta⟩ := kernel_legCloseCapU64_spec mData fSeller _ SIDE_LONG remS st sa (hSpSt.mono (by omega)) hRS
      have hPsa := hPst.trans (TradeCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPst.2.2.2.2.2.1 hPst.2.2.2.2.2.2.1 hAa hSta)
      have hSpa : StackRoom sa 1448 := hSta.room_after (need := 1448) hSpSt
      rw [bind_ok_iff] at hPos; rcases hPos with ⟨remB, sb, hRB, hPos⟩
      have ⟨hAb, hStb⟩ := kernel_legCloseCapU64_spec mData fBuyer _ SIDE_SHORT remB sa sb (hSpa.mono (by omega)) hRB
      have hPsb := hPsa.trans (TradeCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPsa.2.2.2.2.2.1 hPsa.2.2.2.2.2.2.1 hAb hStb)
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
        have hPsd := hPsb.trans (TradeCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPsb.2.2.2.2.2.1 hPsb.2.2.2.2.2.2.1 hAw hStW)
        have hSpd : StackRoom sd 1440 := hStW.room_after (need := 1440) hSpb
        have hRewD : (sd.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
          rw [TradeCoreFootprint.preserves_mkt_readU64 hd hm hfB hfS hDM hMFB hMFS (by decide) (by decide) hPsd.1]; exact hRewLe
        have hPTC := (kernel_tradeCore_spec dData mData fSeller fBuyer (s2.stackSp - 40) sd se
          hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (hSpd.mono (by omega)) hRewD hPsd.2.2.2.2.2.1 hPsd.2.2.2.2.2.2.1 hTC).symm_pfl
        have hPse : TradeCorePost dData mData fBuyer fSeller 1512 s se := (hPsd.trans hPTC).mono (by omega)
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
          have hPsd := hPsb.trans (TradeCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hPsb.2.2.2.2.2.1 hPsb.2.2.2.2.2.2.1 hAw hStW)
          have hSpd : StackRoom sd 1440 := hStW.room_after (need := 1440) hSpb
          have hRewD : (sd.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
            rw [TradeCoreFootprint.preserves_mkt_readU64 hd hm hfB hfS hDM hMFB hMFS (by decide) (by decide) hPsd.1]; exact hRewLe
          have hPTC := kernel_tradeCore_spec dData mData fBuyer fSeller (s2.stackSp - 40) sd se
            hd hm hfB hfS hDM hDFB hDFS hMFB hMFS hBS (hSpd.mono (by omega)) hRewD hPsd.2.2.2.2.2.1 hPsd.2.2.2.2.2.2.1 hTC
          have hPse : TradeCorePost dData mData fBuyer fSeller 1512 s se := (hPsd.trans hPTC).mono (by omega)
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
    have hP04c := hP03.trans (TradeCorePost.of_accMem hd hm hfB hfS hDFB hDFS hMFB hMFS hP03.2.2.2.2.2.1 hP03.2.2.2.2.2.2.1 hAw hStW)
    have hSp4c : StackRoom s4c 2176 := hStW.room_after (need := 2176) hSp3r
    have hRew4c : (s4c.readU64 (mData + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
      rw [TradeCoreFootprint.preserves_mkt_readU64 hd hm hfB hfS hDM hMFB hMFS (by decide) (by decide) hP04c.1]; exact hRewLe
    have hPTC1 := (kernel_tradeCore_spec dData mData fSeller fBuyer (s2.stackSp - 40) s4c s4
      hd hm hfS hfB hDM hDFS hDFB hMFS hMFB (spansDisjoint_symm hBS) (hSp4c.mono (by omega)) hRew4c hP04c.2.2.2.2.2.1 hP04c.2.2.2.2.2.2.1 hTC1).symm_pfl
    exact hPhase2 _ s4 ((hP04c.trans hPTC1).mono (by omega)) (hPTC1.2.1.room_after (need := 1456) hSp4c) hTail
  · exact hPhase2 _ s3 (hP03.mono (by omega)) (hSp3r.mono (by omega)) hNoBoth

end Percolator.Verify.KernelSpecs
