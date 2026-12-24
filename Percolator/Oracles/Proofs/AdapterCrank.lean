import Percolator.Oracles.Audit.AdapterCrank

set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterCrank

open LeanSVM.Verify.DslArith
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle
open Percolator.Oracles.Audit.AdapterRecord Percolator.Oracles.Audit.AdapterCrank

theorem mulDiv_ok {a b d r : UInt64} (h : (Scalar.mulDiv a b d).eval = .ok r) :
    r.toNat = a.toNat * b.toNat / d.toNat := by
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then
      Except.ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat))
    else .error Err.arithmeticOverflow) = .ok r at h
  split at h
  · rename_i hc
    cases h
    exact UInt64.toNat_ofNat_of_lt' hc.2
  · cases h

theorem bps : BPS_DEN.toNat = 10000 := by decide
theorem maxp : MAX_PRICE.toNat = 1000000000000 := by decide
theorem pos : POS_SCALE.toNat = 1000000 := by decide

theorem good_of {s : Side} {pyth : Bool} {lim : CrankLimits} {now : Now}
    (h : liveNow s pyth lim now = true) : Good s pyth lim now := by
  simp only [liveNow, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨looked, live⟩, fresh⟩, nz⟩, le⟩, conf⟩, narrow⟩ := h
  have le' := UInt64.le_iff_toNat_le.mp le
  have conf' := UInt64.le_iff_toNat_le.mp conf
  have nz' : s.price.toNat ≠ 0 := fun e => nz (UInt64.toNat_inj.mp e)
  rw [maxp] at le'
  rw [bps] at conf'
  have prod : s.price.toNat * lim.maxConf.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul le' conf') (by decide)
  refine ⟨looked, live, fresh, ⟨by omega, le⟩, ?_⟩
  have h := UInt64.le_iff_toNat_le.mp narrow
  rwa [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, bps] at h

theorem base_of {base : Side} {pyth : Bool} {a : Average} {lim : CrankLimits} {now : Now}
    {p : UInt64} (h : (basePrice base pyth a lim now).eval = .ok p) : Base base pyth a lim now p := by
  unfold basePrice at h
  unfold Base
  cases hy : lim.hybrid
  · rw [hy] at h
    rw [ite_eq_right (by simp)]
    change (Scalar.bind _ _).eval = .ok p at h
    obtain ⟨_, hr, h⟩ := Scalar.eval_ok_bind.mp h
    have hr := Scalar.eval_ok_require.mp hr
    have h := Scalar.eval_ok_pure.mp h
    exact ⟨good_of hr, h.symm⟩
  · rw [hy] at h
    rw [ite_eq_left rfl]
    change (Scalar.bind _ _).eval = .ok p at h
    obtain ⟨_, hr, h⟩ := Scalar.eval_ok_bind.mp h
    have hr := Scalar.eval_ok_require.mp hr
    have h := Scalar.eval_ok_pure.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ge_iff_le] at hr
    obtain ⟨⟨⟨looked, nz⟩, past⟩, near⟩ := hr
    exact ⟨looked, h.symm, nz, past, near⟩

theorem source_floor (base : Side) (basePyth hasQuote : Bool) (quote : Side) (quotePyth : Bool)
    (a : Average) (lim : CrankLimits) (m : CrankMarket) (fundBps : UInt64) (now : Now) (u : Update)
    (h : (adapterCrank base basePyth hasQuote quote quotePyth a lim m fundBps now).eval = .ok u) :
    ∃ b target, Base base basePyth a lim now b ∧ (step m target fundBps now.slot).eval = .ok u ∧
      0 < target.toNat ∧ target ≤ MAX_PRICE ∧ (m.mark = 0 → m.empty = true ∧ BPS_DEN ≤ target) ∧
      if hasQuote then Good quote quotePyth lim now ∧
        target.toNat = b.toNat * 1000000 / quote.price.toNat
      else target = b := by
  unfold adapterCrank at h
  obtain ⟨target, ht, hs⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨_, hf, hs⟩ := Scalar.eval_ok_bind.mp hs
  have floor : m.mark = 0 → m.empty = true ∧ BPS_DEN ≤ target := fun z => by
    have := Scalar.eval_ok_require.mp hf
    simpa [z] using this
  unfold targetPrice at ht
  obtain ⟨b, hb, ht⟩ := Scalar.eval_ok_bind.mp ht
  obtain ⟨_, hz, ht⟩ := Scalar.eval_ok_bind.mp ht
  have hz := Scalar.eval_ok_require.mp hz
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hz
  obtain ⟨bz, bm⟩ := hz
  have bpos : 0 < b.toNat := Nat.pos_of_ne_zero fun e => bz (UInt64.toNat_inj.mp e)
  refine ⟨b, target, base_of hb, hs, ?_⟩
  cases hasQuote
  · have e : b = target := Scalar.eval_ok_pure.mp ht
    subst e
    exact ⟨bpos, bm, floor, by simp⟩
  · change (Scalar.bind _ _).eval = .ok target at ht
    obtain ⟨_, h1, ht⟩ := Scalar.eval_ok_bind.mp ht
    have h1 := good_of (Scalar.eval_ok_require.mp h1)
    obtain ⟨_, h3, ht⟩ := Scalar.eval_ok_bind.mp ht
    have h3 := Scalar.eval_ok_require.mp h3
    have ht := Scalar.eval_ok_pure.mp ht
    have h2 := UInt64.le_iff_toNat_le.mp bm
    rw [maxp] at h2
    have prod : b.toNat * POS_SCALE.toNat < 2 ^ 64 := by rw [pos]; omega
    have value : (b * POS_SCALE / quote.price).toNat = b.toNat * 1000000 / quote.price.toNat := by
      rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    subst ht
    refine ⟨UInt64.lt_iff_toNat_lt.mp h3.1, h3.2, floor, ?_⟩
    rw [ite_eq_left rfl]
    exact ⟨h1, value⟩

theorem source : PriceSource := by
  intro base basePyth hasQuote quote quotePyth a lim m fundBps now u h
  obtain ⟨b, target, hb, hs, t0, tm, _, hq⟩ := source_floor _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨b, target, hb, hs, t0, tm, hq⟩

theorem notBefore : NotBeforeFirstPublication := by
  intro base basePyth hasQuote quote quotePyth a lim m fundBps now u none h
  obtain ⟨b, target, hb, -, t0, -, hq⟩ := source _ _ _ _ _ _ _ _ _ _ _ h
  have zero : b = 0 → False := by
    intro z
    have t : target.toNat = 0 := by
      split at hq
      · rw [hq.2, z]
        simp
      · rw [hq, z]
        rfl
    omega
  unfold Base at hb
  cases hy : lim.hybrid
  · rw [hy] at hb none
    rw [ite_eq_right Bool.false_ne_true] at hb
    cases sm : lim.smoothed
    · rw [sm] at none
      exact Bool.false_ne_true (none.symm.trans hb.1.live)
    · rw [sm] at none hb
      exact zero (hb.2.trans none)
  · rw [hy] at hb none
    exact hb.2.2.1 none

theorem liveIsNewest : LiveIsNewest := fun _ _ _ _ sound good => (sound.2 good.live).1

theorem averageOnce : AverageOnlyMovesOnce := by
  intro s r a alpha dev slot h
  simp [average, h]

theorem seenGrows : SeenGrows := by
  intro s r slot
  unfold record
  split
  · exact UInt64.le_refl _
  · split
    · exact UInt64.le_refl _
    · rename_i older
      have le : s.seen ≤ r.id := UInt64.not_lt.mp older
      split <;> exact le

/-- A product that fits its word. -/
theorem mul_fits {a b e : UInt64} (small : a.toNat * b.toNat < 2 ^ 64) : (checkedMul a b e).eval = .ok (a * b) := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _
  rw [if_pos small]

theorem mul_nat {a b e r : UInt64} (h : (checkedMul a b e).eval = .ok r) : r.toNat = a.toNat * b.toNat := by
  change (if _ then _ else _ : Except UInt64 UInt64) = _ at h
  split at h
  · rename_i small
    rw [← Except.ok.inj h, UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt small
  · exact nomatch h

/-- What the market's rate allows since the last update. -/
theorem marketCap {m : CrankMarket} {slot delta : UInt64}
    (hd : (Scalar.ite
        ((if (if slot > m.lastSlot then slot - m.lastSlot else 0) < SLOTS_PER_8H * 10
          then (if slot > m.lastSlot then slot - m.lastSlot else 0) else SLOTS_PER_8H * 10) == 0)
        (Scalar.pure 0)
        (Scalar.mulDiv m.mark ((((m.fundCfg >>> 32) &&& 0xFFFF) * 100) *
          (if (if slot > m.lastSlot then slot - m.lastSlot else 0) < SLOTS_PER_8H * 10
            then (if slot > m.lastSlot then slot - m.lastSlot else 0) else SLOTS_PER_8H * 10) * K_SCALE)
          (POS_SCALE * SLOTS_PER_8H))).eval = .ok delta) :
    delta.toNat = m.mark.toNat * (rateCap m * min (slot.toNat - m.lastSlot.toNat) 720000 * 10000) /
      72000000000 := by
  have most : (((m.fundCfg >>> 32) &&& 0xFFFF) * 100).toNat = rateCap m := by
    rw [UInt64.toNat_mul, UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight,
      show (100 : UInt64).toNat = 100 by decide]
    unfold rateCap
    rw [show (32 : UInt64).toNat % 64 = 32 by decide, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have window : (SLOTS_PER_8H * 10).toNat = 720000 := by decide
  have span : (if (if slot > m.lastSlot then slot - m.lastSlot else 0) < SLOTS_PER_8H * 10
        then (if slot > m.lastSlot then slot - m.lastSlot else 0)
        else SLOTS_PER_8H * 10).toNat = min (slot.toNat - m.lastSlot.toNat) 720000 := by
    have dt : (if slot > m.lastSlot then slot - m.lastSlot else 0).toNat =
        slot.toNat - m.lastSlot.toNat := by
      split
      · rename_i gt
        exact UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt gt)
      · rename_i ng
        rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at ng
        rw [UInt64.toNat_zero]
        omega
    generalize (if slot > m.lastSlot then slot - m.lastSlot else 0) = d at dt ⊢
    split
    · rename_i lt
      have := UInt64.lt_iff_toNat_lt.mp lt
      omega
    · rename_i ge
      rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at ge
      omega
  generalize (((m.fundCfg >>> 32) &&& 0xFFFF) * 100) = rate at most hd
  generalize (if (if slot > m.lastSlot then slot - m.lastSlot else 0) < SLOTS_PER_8H * 10
        then (if slot > m.lastSlot then slot - m.lastSlot else 0)
        else SLOTS_PER_8H * 10) = capped at span hd
  cases z : (capped == 0)
  · rw [z] at hd
    have := mulDiv_ok hd
    have rateSmall : rate.toNat ≤ 6553500 := by
      rw [most]
      unfold rateCap
      omega
    have prod : rate.toNat * capped.toNat ≤ 6553500 * 720000 :=
      Nat.mul_le_mul rateSmall (by omega)
    rw [UInt64.toNat_mul, UInt64.toNat_mul, show K_SCALE.toNat = 10000 from rfl,
      Nat.mod_eq_of_lt (show rate.toNat * capped.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show rate.toNat * capped.toNat * 10000 < 2 ^ 64 by omega), most, span,
      show (POS_SCALE * SLOTS_PER_8H).toNat = 72000000000 by decide] at this
    exact this
  · rw [z] at hd
    have zero : delta = 0 := (Except.ok.inj hd).symm
    have c0 : capped = 0 := by simpa using z
    rw [c0, UInt64.toNat_zero] at span
    rw [zero, ← span]
    simp

theorem allowed_nat {m : CrankMarket} {slot al : UInt64} (ha : (Scalar.mulDiv m.mark
    (if slot == m.lastSlot + 1 && m.maxMove > 1 then m.maxMove >>> 1 else m.maxMove) BPS_DEN).eval = .ok al) :
    al.toNat = allowed m slot := by
  rw [mulDiv_ok ha, bps]
  unfold allowed
  congr 2
  by_cases c : slot = m.lastSlot + 1 ∧ 1 < m.maxMove
  · rw [ite_eq_left c, ite_eq_left (by simpa using c), UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  · rw [ite_eq_right c, ite_eq_right (by simpa using c)]

theorem gap_nat (mark target : UInt64) : (if target ≥ mark then target - mark else mark - target).toNat =
    target.toNat - mark.toNat + (mark.toNat - target.toNat) := by
  split
  · rename_i up
    have := UInt64.le_iff_toNat_le.mp up
    rw [UInt64.toNat_sub_of_le _ _ up]
    omega
  · rename_i up
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at up
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega

/-- The refusal of a crank that cannot move, on the words. -/
theorem goes {m : CrankMarket} {target slot al : UInt64} (hal : al.toNat = allowed m slot) :
    ((if target ≥ m.mark then target - m.mark else m.mark - target) == 0 || al != 0) = true ↔
      target = m.mark ∨ 0 < allowed m slot := by
  have g := gap_nat m.mark target
  generalize (if target ≥ m.mark then target - m.mark else m.mark - target) = gap at g ⊢
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ← hal]
  refine or_congr ?_ ?_
  · rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, g, UInt64.toNat_zero]
    omega
  · rw [Ne, ← UInt64.toNat_inj, UInt64.toNat_zero]
    omega

theorem step_goes {m : CrankMarket} {target fundBps slot : UInt64} {u : Update}
    (h : (step m target fundBps slot).eval = .ok u) : m.empty = true ∨ target = m.mark ∨ 0 < allowed m slot := by
  unfold step at h
  cases e : m.empty
  rotate_left
  · exact .inl rfl
  rw [e] at h
  change (Scalar.bind _ _).eval = .ok u at h
  obtain ⟨al, ha, h⟩ := Scalar.eval_ok_bind.mp h
  dsimp only at h
  obtain ⟨_, hr, -⟩ := Scalar.eval_ok_bind.mp h
  exact .inr ((goes (allowed_nat ha)).mp (Scalar.eval_ok_require.mp hr))

theorem steps : Steps := by
  intro m target fundBps slot u h
  unfold step at h
  cases e : m.empty
  rotate_left
  · rw [e] at h
    rw [ite_eq_left rfl]
    exact (Except.ok.inj h).symm
  rw [e] at h
  rw [ite_eq_right (by simp)]
  change (Scalar.bind _ _).eval = .ok u at h
  obtain ⟨al, ha, h⟩ := Scalar.eval_ok_bind.mp h
  have al_nat : al.toNat = allowed m slot := allowed_nat ha
  dsimp only at h
  obtain ⟨_, -, h⟩ := Scalar.eval_ok_bind.mp h
  have gap := gap_nat m.mark target
  generalize (if target ≥ m.mark then target - m.mark else m.mark - target) = g at gap h
  have s_nat : (if g < al then g else al).toNat = moved m target slot := by
    unfold moved
    rw [← gap, ← al_nat]
    split
    · rename_i lt
      have := UInt64.lt_iff_toNat_lt.mp lt
      omega
    · rename_i ge
      rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at ge
      omega
  generalize (if g < al then g else al) = s at s_nat h
  have sal : s.toNat ≤ al.toNat := by rw [s_nat, al_nat]; exact Nat.min_le_right _ _
  have sgap : s.toNat ≤ target.toNat - m.mark.toNat + (m.mark.toNat - target.toNat) := by
    rw [s_nat]; exact Nat.min_le_left _ _
  have tsmall := target.toNat_lt
  have next : (if target ≥ m.mark then m.mark + s else m.mark - s).toNat =
      if m.mark ≤ target then m.mark.toNat + moved m target slot
      else m.mark.toNat - moved m target slot := by
    rw [← s_nat]
    by_cases up : m.mark ≤ target
    · have := UInt64.le_iff_toNat_le.mp up
      rw [ite_eq_left (show target ≥ m.mark from up), ite_eq_left up, UInt64.toNat_add,
        Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right (show ¬ target ≥ m.mark from up), ite_eq_right up]
      rw [UInt64.le_iff_toNat_le] at up
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  generalize (if target ≥ m.mark then m.mark + s else m.mark - s) = nm at next h
  have left : (al - s).toNat = allowed m slot - moved m target slot := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr sal), al_nat, s_nat]
  generalize al - s = rest at left h
  cases c : (m.fundCfg != 0 && decide (fundBps > 0) && target != m.mark && decide (rest > 0))
  · rw [c] at h
    cases h
    have none : funding m target fundBps slot = 0 := by
      unfold funding
      split
      · rfl
      rename_i ne
      by_cases cfg : m.fundCfg = 0
      · simp [rateCap, cfg]
      by_cases rate : fundBps = 0
      · simp [rate]
      have r0 : rest = 0 := by
        have pos : fundBps > 0 := by
          refine UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun z => rate (UInt64.toNat_inj.mp z))
        rcases Nat.eq_zero_or_pos rest.toNat with z | z
        · exact UInt64.toNat_inj.mp z
        · have : rest > 0 := UInt64.lt_iff_toNat_lt.mpr z
          simp [cfg, pos, ne, this] at c
      rw [← left, r0]
      simp
    exact ⟨next, by rw [none]; rfl, by rw [ite_eq_left none]⟩
  · rw [c] at h
    change (Scalar.bind _ _).eval = .ok u at h
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at c
    obtain ⟨⟨⟨_, _⟩, ne⟩, _⟩ := c
    obtain ⟨delta, hd, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨room, hroom, h⟩ := Scalar.eval_ok_bind.mp h
    obtain ⟨raw, hr, h⟩ := Scalar.eval_ok_bind.mp h
    have h := Scalar.eval_ok_pure.mp h
    subst h
    have least : ∀ x y : UInt64, (if x < y then x else y).toNat = min x.toNat y.toNat := by
      intro x y
      split
      · rename_i lt
        have := UInt64.lt_iff_toNat_lt.mp lt
        omega
      · rename_i ge
        rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at ge
        omega
    have amount : (if raw < (if delta < room then delta else room) then raw
        else (if delta < room then delta else room)).toNat = funding m target fundBps slot := by
      rw [least, least, mul_nat hr, marketCap hd, mul_nat hroom, left, show K_SCALE.toNat = 10000 from rfl]
      unfold funding
      rw [ite_eq_right ne]
      omega
    dsimp only
    generalize (if raw < (if delta < room then delta else room) then raw
        else (if delta < room then delta else room)) = f at amount ⊢
    refine ⟨next, amount, ?_⟩
    rw [← amount]
    by_cases z : f = 0
    · subst z
      rfl
    · have nz : f.toNat ≠ 0 := fun e => z (UInt64.toNat_inj.mp e)
      rw [ite_eq_right nz, ite_eq_right (show ¬ (f == 0) = true by simpa using z)]


theorem averageRule : AverageRule := by
  intro s r a alpha dev slot mv am rm dv
  have new : average s r a alpha dev slot = ⟨Percolator.OracleAdapter.ewmaBlendU64 a.value
      (limitDeviation a.value r.price dev) alpha, slot⟩ := by simp [average, mv]
  rw [new]
  refine ⟨?_, rfl⟩
  dsimp only
  have a' := UInt64.le_iff_toNat_le.mp am
  have r' := UInt64.le_iff_toNat_le.mp rm
  have d' := UInt64.le_iff_toNat_le.mp dv
  rw [maxp] at a' r'
  rw [bps] at d'
  have eq0 : ∀ x : UInt64, x = 0 ↔ x.toNat = 0 :=
    fun x => ⟨fun h => by simp [h], fun h => UInt64.toNat_inj.mp h⟩
  -- the limited price
  have lim : (limitDeviation a.value r.price dev).toNat =
      capped a.value.toNat r.price.toNat dev.toNat := by
    unfold limitDeviation capped
    by_cases off : dev = 0 ∨ a.value = 0
    · rw [ite_eq_left (show (dev == 0 || a.value == 0) = true by simpa using off),
        ite_eq_left (show dev.toNat = 0 ∨ a.value.toNat = 0 by rw [← eq0, ← eq0]; exact off)]
    · rw [ite_eq_right (show ¬ (dev == 0 || a.value == 0) = true by simpa using off),
        ite_eq_right (show ¬ (dev.toNat = 0 ∨ a.value.toNat = 0) by rw [← eq0, ← eq0]; exact off)]
      have prod : a.value.toNat * dev.toNat ≤ 1000000000000 * 10000 := Nat.mul_le_mul a' d'
      have d : ((a.value * dev + (BPS_DEN - 1)) / BPS_DEN).toNat =
          (a.value.toNat * dev.toNat + 9999) / 10000 := by
        have small : a.value.toNat * dev.toNat < 2 ^ 64 := by omega
        rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt small,
          show (BPS_DEN - 1).toNat = 9999 by decide, Nat.mod_eq_of_lt (by omega), bps]
      dsimp only
      generalize (a.value * dev + (BPS_DEN - 1)) / BPS_DEN = l at d ⊢
      rw [← d]
      have small : l.toNat ≤ 1000000000000 := by rw [d]; omega
      split
      · rename_i gt
        have gt' := UInt64.lt_iff_toNat_lt.mp gt
        have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt gt)
        split
        · rename_i far
          have far' := UInt64.lt_iff_toNat_lt.mp far
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · rename_i near
          rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at near
          omega
      · rename_i ng
        rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at ng
        have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ng)
        split
        · rename_i far
          have far' := UInt64.lt_iff_toNat_lt.mp far
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
          omega
        · rename_i near
          rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at near
          omega
  have cm : capped a.value.toNat r.price.toNat dev.toNat ≤ 1000000000000 := by
    unfold capped
    split <;> omega
  rw [← lim] at cm ⊢
  generalize limitDeviation a.value r.price dev = c at cm ⊢
  -- the blend
  unfold Percolator.OracleAdapter.ewmaBlendU64 blended
  have plainNat : (a.value = 0 ∨ alpha = 0 ∨ alpha ≥ BPS_DEN) ↔
      (a.value.toNat = 0 ∨ alpha.toNat = 0 ∨ 10000 ≤ alpha.toNat) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, bps, eq0, eq0]
  by_cases plain : a.value = 0 ∨ alpha = 0 ∨ alpha ≥ BPS_DEN
  · rw [ite_eq_left (show (a.value == 0 || alpha == 0 || decide (alpha ≥ BPS_DEN)) = true by
        simpa [or_assoc] using plain), ite_eq_left (plainNat.mp plain)]
  · rw [ite_eq_right (show ¬ (a.value == 0 || alpha == 0 || decide (alpha ≥ BPS_DEN)) = true by
        simpa [or_assoc] using plain), ite_eq_right (fun h => plain (plainNat.mpr h))]
    have al : alpha.toNat < 10000 := by
      have : ¬ BPS_DEN ≤ alpha := fun h => plain (.inr (.inr h))
      rw [UInt64.le_iff_toNat_le, bps] at this
      omega
    have step : ∀ d : UInt64, d.toNat ≤ 1000000000000 →
        (if (d * alpha + (BPS_DEN - 1)) / BPS_DEN < d then (d * alpha + (BPS_DEN - 1)) / BPS_DEN
          else d).toNat = (d.toNat * alpha.toNat + 9999) / 10000 := by
      intro d small
      have prod : d.toNat * alpha.toNat ≤ 1000000000000 * 10000 :=
        Nat.mul_le_mul small (by omega)
      have within : d.toNat * alpha.toNat ≤ d.toNat * 10000 := Nat.mul_le_mul_left _ (by omega)
      have v : ((d * alpha + (BPS_DEN - 1)) / BPS_DEN).toNat =
          (d.toNat * alpha.toNat + 9999) / 10000 := by
        have p : d.toNat * alpha.toNat < 2 ^ 64 := by omega
        rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt p,
          show (BPS_DEN - 1).toNat = 9999 by decide, Nat.mod_eq_of_lt (by omega), bps]
      split
      · exact v
      · rename_i ge
        rw [UInt64.not_lt, UInt64.le_iff_toNat_le, v] at ge
        omega
    have bound : ∀ d : Nat, d * alpha.toNat ≤ d * 10000 := fun d =>
      Nat.mul_le_mul_left _ (by omega)
    split
    · rename_i gt
      have gt' := UInt64.lt_iff_toNat_lt.mp gt
      have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt gt)
      have st := step (c - a.value) (by omega)
      have := bound (c.toNat - a.value.toNat)
      dsimp only
      rw [UInt64.toNat_add, st, sub, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
    · rename_i ng
      rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le] at ng
      have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ng)
      have st := step (a.value - c) (by omega)
      have b := bound (a.value.toNat - c.toNat)
      dsimp only
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [st, sub]; omega)), st, sub]
      split
      · rename_i le
        have e : c.toNat = a.value.toNat := by omega
        simp [e]
      · rfl

theorem age : Age := by
  intro pyth now time maxAge
  have past : ∀ a b m : UInt64, (decide (a ≥ b) && decide (a - b ≤ m)) = true ↔
      b.toNat ≤ a.toNat ∧ a.toNat - b.toNat ≤ m.toNat := by
    intro a b m
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨h, k⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h] at k
      exact ⟨UInt64.le_iff_toNat_le.mp h, k⟩
    · rintro ⟨h, k⟩
      have h' : b ≤ a := UInt64.le_iff_toNat_le.mpr h
      exact ⟨h', by rwa [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h']⟩
  unfold freshAt
  cases pyth
  · simpa using past now.slot time maxAge
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    have t30 : (30 : UInt64).toNat = 30 := by decide
    by_cases h : time > now.time
    · have h' := UInt64.lt_iff_toNat_lt.mp h
      rw [ite_eq_left h, ite_eq_left h, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h), t30, UInt64.toNat_zero]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
      rw [gt_iff_lt, UInt64.not_lt] at h
      have h' := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h, t30,
        UInt64.toNat_zero]
      omega

theorem mulDiv_fits {a b d : UInt64} (nz : d ≠ 0) (small : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ r, (Scalar.mulDiv a b d).eval = .ok r ∧ r.toNat = a.toNat * b.toNat / d.toNat := by
  refine ⟨UInt64.ofNat (a.toNat * b.toNat / d.toNat), ?_, UInt64.toNat_ofNat_of_lt' small⟩
  change (if d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 then _ else _) = _
  rw [ite_eq_left ⟨nz, small⟩]

theorem live_of {s : Side} {pyth : Bool} {lim : CrankLimits} {now : Now} (conf : lim.maxConf ≤ BPS_DEN)
    (g : Good s pyth lim now) : liveNow s pyth lim now = true := by
  obtain ⟨looked, live, fresh, ⟨priced, le⟩, narrow⟩ := g
  have le' := UInt64.le_iff_toNat_le.mp le
  have conf' := UInt64.le_iff_toNat_le.mp conf
  rw [maxp] at le'
  rw [bps] at conf'
  have prod : s.price.toNat * lim.maxConf.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul le' conf') (by decide)
  have nz : s.price ≠ 0 := fun e => by rw [e] at priced; exact absurd priced (by decide)
  have n : s.conf ≤ s.price * lim.maxConf / BPS_DEN := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, bps]
    exact narrow
  simp only [liveNow, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨looked, live⟩, fresh⟩, nz⟩, le⟩, conf⟩, n⟩

theorem step_fits (m : CrankMarket) (target fundBps slot : UInt64) (mark : m.mark ≤ MAX_PRICE)
    (move : m.maxMove.toNat ≤ 10000) (rate : fundBps.toNat ≤ 10000)
    (go : m.empty = true ∨ target = m.mark ∨ 0 < allowed m slot) :
    ∃ u, (step m target fundBps slot).eval = .ok u := by
  have mk := UInt64.le_iff_toNat_le.mp mark
  rw [maxp] at mk
  unfold step
  cases e : m.empty
  rotate_left
  · exact ⟨_, rfl⟩
  have go : target = m.mark ∨ 0 < allowed m slot := go.resolve_left (by rw [e]; decide)
  have eff : (if slot == m.lastSlot + 1 && m.maxMove > 1 then m.maxMove >>> 1 else m.maxMove).toNat ≤ 10000 := by
    split
    · rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.le_trans (Nat.div_le_self _ _) move
    · exact move
  obtain ⟨al, ha, hav⟩ := mulDiv_fits (a := m.mark)
    (b := if slot == m.lastSlot + 1 && m.maxMove > 1 then m.maxMove >>> 1 else m.maxMove) (d := BPS_DEN)
    (by decide) (by
      rw [bps]
      have := Nat.mul_le_mul mk eff
      omega)
  change ∃ u, (Scalar.bind _ _).eval = .ok u
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr ⟨_, ha, h⟩) ?_
  dsimp only
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr
    ⟨(), Scalar.eval_ok_require.mpr ((goes (allowed_nat ha)).mpr go), h⟩) ?_
  generalize (if target ≥ m.mark then target - m.mark else m.mark - target) = gap
  generalize (if target ≥ m.mark then m.mark + (if gap < al then gap else al)
    else m.mark - (if gap < al then gap else al)) = next
  have leftSmall : (al - (if gap < al then gap else al)).toNat ≤ 1000000000000 := by
    have under : (if gap < al then gap else al) ≤ al := by
      split
      · exact UInt64.le_of_lt ‹_›
      · exact UInt64.le_refl _
    have most : al.toNat ≤ 1000000000000 := by
      rw [hav, bps]
      exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul mk eff) (by decide))
    rw [UInt64.toNat_sub_of_le _ _ under]
    omega
  generalize al - (if gap < al then gap else al) = left at leftSmall ⊢
  cases (m.fundCfg != 0 && fundBps > 0 && target != m.mark && left > 0)
  · exact ⟨_, rfl⟩
  have most : (((m.fundCfg >>> 32) &&& 0xFFFF) * 100).toNat ≤ 6553500 := by
    rw [UInt64.toNat_mul, UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show (100 : UInt64).toNat = 100 by decide]
    exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  have window : (SLOTS_PER_8H * 10).toNat = 720000 := by decide
  have span : ∀ d : UInt64, (if d < SLOTS_PER_8H * 10 then d else SLOTS_PER_8H * 10).toNat ≤ 720000 := by
    intro d
    split
    · rename_i lt
      have := UInt64.lt_iff_toNat_lt.mp lt
      omega
    · omega
  generalize (((m.fundCfg >>> 32) &&& 0xFFFF) * 100) = most' at most ⊢
  have capped := span (if slot > m.lastSlot then slot - m.lastSlot else 0)
  generalize (if (if slot > m.lastSlot then slot - m.lastSlot else 0) < SLOTS_PER_8H * 10
    then (if slot > m.lastSlot then slot - m.lastSlot else 0) else SLOTS_PER_8H * 10) = capped' at capped ⊢
  have delta : ∃ delta, (Scalar.ite (capped' == 0) (Scalar.pure 0)
      (Scalar.mulDiv m.mark (most' * capped' * K_SCALE) (POS_SCALE * SLOTS_PER_8H))).eval = .ok delta := by
    cases (capped' == 0)
    rotate_left
    · exact ⟨0, rfl⟩
    have prod : (most' * capped' * K_SCALE).toNat ≤ 6553500 * 720000 * 10000 := by
      rw [UInt64.toNat_mul, UInt64.toNat_mul]
      exact Nat.le_trans (Nat.mod_le _ _)
        (Nat.mul_le_mul (Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul most capped)) (Nat.le_refl 10000))
    obtain ⟨r, hr, _⟩ := mulDiv_fits (a := m.mark) (b := most' * capped' * K_SCALE) (d := POS_SCALE * SLOTS_PER_8H)
      (by decide) (by
        rw [show (POS_SCALE * SLOTS_PER_8H).toNat = 72000000000 by decide]
        have := Nat.mul_le_mul mk prod
        omega)
    exact ⟨r, hr⟩
  obtain ⟨delta, hd⟩ := delta
  have room : (checkedMul left K_SCALE Err.arithmeticOverflow).eval = .ok (left * K_SCALE) :=
    mul_fits (Nat.lt_of_le_of_lt (Nat.mul_le_mul leftSmall (Nat.le_refl 10000)) (by decide))
  have raw : (checkedMul m.mark fundBps Err.arithmeticOverflow).eval = .ok (m.mark * fundBps) :=
    mul_fits (Nat.lt_of_le_of_lt (Nat.mul_le_mul mk rate) (by decide))
  change ∃ u, (Scalar.bind _ _).eval = .ok u
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr ⟨_, hd, h⟩) ?_
  change ∃ u, (Scalar.bind _ _).eval = .ok u
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr ⟨_, room, h⟩) ?_
  change ∃ u, (Scalar.bind _ _).eval = .ok u
  refine Exists.imp (fun u h => Scalar.eval_ok_bind.mpr ⟨_, raw, h⟩) ?_
  exact ⟨_, rfl⟩

theorem base_ok {base : Side} {pyth : Bool} {a : Average} {lim : CrankLimits} {now : Now} {p : UInt64}
    (conf : lim.maxConf ≤ BPS_DEN) (h : Base base pyth a lim now p) :
    (basePrice base pyth a lim now).eval = .ok p := by
  unfold Base at h
  unfold basePrice
  cases hy : lim.hybrid
  · rw [hy] at h
    rw [ite_eq_right (by simp)] at h
    change (Scalar.bind _ _).eval = .ok p
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr (live_of conf h.1), ?_⟩
    exact Scalar.eval_ok_pure.mpr h.2.symm
  · rw [hy] at h
    rw [ite_eq_left rfl] at h
    obtain ⟨looked, rfl, nz, past, near⟩ := h
    change (Scalar.bind _ _).eval = .ok a.value
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, Scalar.eval_ok_pure.mpr rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, ge_iff_le]
    exact ⟨⟨⟨looked, nz⟩, past⟩, near⟩

theorem possible : Possible := by
  intro base basePyth hasQuote quote quotePyth a lim m fundBps now conf mark move rate
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨b, target, hb, hs, t0, tm, fl, hq⟩ := source_floor _ _ _ _ _ _ _ _ _ _ _ h
    unfold adapterCrank at h
    obtain ⟨t', ht, _⟩ := Scalar.eval_ok_bind.mp h
    unfold targetPrice at ht
    obtain ⟨b', hb', ht⟩ := Scalar.eval_ok_bind.mp ht
    obtain ⟨_, hz, _⟩ := Scalar.eval_ok_bind.mp ht
    have hz := Scalar.eval_ok_require.mp hz
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hz
    have same : b' = b := by
      have := base_ok conf hb
      rw [hb'] at this
      exact Except.ok.inj this
    subst same
    exact ⟨b', target, hb, Nat.pos_of_ne_zero fun e => hz.1 (UInt64.toNat_inj.mp e), hz.2, t0, tm, fl, step_goes hs, hq⟩
  · rintro ⟨b, target, hb, b0, bm, t0, tm, fl, go, hq⟩
    obtain ⟨u, hu⟩ := step_fits m target fundBps now.slot mark move rate go
    refine ⟨u, ?_⟩
    unfold adapterCrank
    have floor : (m.mark != 0 || (m.empty && decide (target >= BPS_DEN))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ge_iff_le, decide_eq_true_eq]
      by_cases z : m.mark = 0
      · exact .inr (fl z)
      · exact .inl z
    refine Scalar.eval_ok_bind.mpr
      ⟨target, ?_, Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr floor, hu⟩⟩
    unfold targetPrice
    refine Scalar.eval_ok_bind.mpr ⟨b, base_ok conf hb, ?_⟩
    have bz : b ≠ 0 := fun e => by rw [e] at b0; exact absurd b0 (by decide)
    refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨bz, bm⟩
    cases hasQuote
    · rw [ite_eq_right (by simp)] at hq
      exact Scalar.eval_ok_pure.mpr hq.symm
    · rw [ite_eq_left rfl] at hq
      obtain ⟨good, value⟩ := hq
      change (Scalar.bind _ _).eval = .ok target
      refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr (live_of conf good), ?_⟩
      have h2 := UInt64.le_iff_toNat_le.mp bm
      rw [maxp] at h2
      have prod : b.toNat * POS_SCALE.toNat < 2 ^ 64 := by rw [pos]; omega
      have v : (b * POS_SCALE / quote.price).toNat = b.toNat * 1000000 / quote.price.toNat := by
        rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt prod, pos]
      have e : b * POS_SCALE / quote.price = target := UInt64.toNat_inj.mp (by rw [v, value])
      refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, Scalar.eval_ok_pure.mpr e⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, e]
      exact ⟨UInt64.lt_iff_toNat_lt.mpr t0, tm⟩

theorem firstPrice : FirstPrice := by
  intro base basePyth hasQuote quote quotePyth a lim m fundBps now u zero h
  obtain ⟨b, target, hb, hs, _, _, floor, hq⟩ := source_floor _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨empty, big⟩ := floor zero
  have e := steps _ _ _ _ _ hs
  rw [ite_eq_left empty] at e
  subst e
  refine ⟨b, hb, empty, big, rfl, rfl, ?_⟩
  cases hasQuote
  · rw [ite_eq_right (by simp)] at hq ⊢
    exact hq
  · rw [ite_eq_left rfl] at hq ⊢
    exact hq.2

theorem crankPromises : CrankPromises :=
  { age, source, steps, liveIsNewest, averageOnce, averageRule, seenGrows, possible, firstPrice,
    notBefore }

end Percolator.Oracles.Proofs.AdapterCrank
