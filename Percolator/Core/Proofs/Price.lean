import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.Program

/-! # Proofs of `Percolator.Core.Audit.Cranks`: Op 4 -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith
open LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Impl
open Percolator.Core.Impl.NewPrice

/-- What Op 4 reads. -/
def priceSeen (d : Price) : Impl.NewPrice.Seen :=
  let m := d.mkt.before
  ⟨d.new, d.side, byteArrayReadU64 d.ix 10, m.lastOracleSlot, m.markPrice, m.maxMoveBps, m.fundingCfg,
    m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort, m.kLong, m.kShort, m.premiumEwma⟩

/-- The arithmetic of `Allowed`. -/
def Price.Calc (d : Price) : Prop :=
  let m := d.mkt.before
  m.lastOracleSlot < d.c.slot ∧ 0 < d.new ∧ d.new ≤ MAX_PRICE ∧
  (if d.empty then d.side = 0 ∧ d.funding = 0
   else Fits d.budget ∧ d.diff ≤ d.budget ∧
     (if m.fundingCfg = 0 then d.side = 0 ∧ d.funding = 0
      else d.side.toNat ≤ 1 ∧ Fits (d.budget * K_SCALE.toNat) ∧ Fits d.fundingCap ∧
        d.funding ≤ min d.fundingCap ((d.budget - d.diff) * K_SCALE.toNat))) ∧
  (max m.oiLong.toNat m.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
    MAX_MKT_NOTIONAL.toNat ∧
  Fits d.step ∧ 0 ≤ d.kLong ∧ 0 ≤ d.kShort ∧ Fits d.kLong.toNat ∧ Fits d.kShort.toNat

/-! ## The steps of the calculation -/

private theorem cond_eval {β : Type} (c : Bool) (a b : Scalar β) :
    (condScalar c a b).eval = if c then a.eval else b.eval := rfl

private theorem require_ok (b : Bool) (e : UInt64) (u : Unit) : (Scalar.require b e).eval = .ok u ↔ b = true :=
  Scalar.eval_ok_require

private theorem mulDiv_ok (a b d r : UInt64) : (Scalar.mulDiv a b d).eval = .ok r ↔
    d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ r = UInt64.ofNat (a.toNat * b.toNat / d.toNat) := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and, ne_eq, not_false_eq_true]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h ⟨c.1, c.2.1⟩

private theorem ceil_ok (a b d r : UInt64) : (mulDivCeil a b d).eval = .ok r ↔
    d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
      r = UInt64.ofNat ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and, ne_eq, not_false_eq_true]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h ⟨c.1, c.2.1⟩

private theorem times_ok (a b e r : UInt64) : (checkedMul a b e).eval = .ok r ↔
    a.toNat * b.toNat < 2 ^ 64 ∧ r = a * b := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h c.1

private theorem add_ok (a b r : UInt64) : (Scalar.add a b).eval = .ok r ↔
    a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, h, true_and]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h c.1

private theorem sub_ok (a b r : UInt64) : (Scalar.sub a b).eval = .ok r ↔ b.toNat ≤ a.toNat ∧ r = a - b := by
  show (if _ then _ else _ : Except UInt64 UInt64) = _ ↔ _
  split <;> rename_i h
  · simp only [Except.ok.injEq, eq_comm, UInt64.le_iff_toNat_le.mp h, true_and]
  · simp only [reduceCtorEq, false_iff]
    exact fun c => h (UInt64.le_iff_toNat_le.mpr c.1)

private theorem ofNat_toNat' {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem diff_lt (d : Price) : d.diff < 2 ^ 64 := by
  have a := UInt64.toNat_lt d.new
  have b := UInt64.toNat_lt d.mkt.before.markPrice
  unfold Price.diff
  omega

theorem empty_iff (d : Price) : (priceSeen d).empty = true ↔ d.empty := by
  simp only [Impl.NewPrice.Seen.empty, priceSeen, Price.empty, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- A side byte and a funding word that are 0. -/
private theorem noFunding (d : Price) :
    ((priceSeen d).side == 0 && (priceSeen d).funding == 0) = true ↔ d.side = 0 ∧ d.funding = 0 := by
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  refine and_congr Iff.rfl ?_
  show byteArrayReadU64 d.ix 10 = 0 ↔ (byteArrayReadU64 d.ix 10).toNat = 0
  exact UInt64.toNat_inj.symm

/-- The price change in index units, as a word. -/
private theorem movedNat (d : Price) (small : d.diff * K_SCALE.toNat < 2 ^ 64) :
    (UInt64.ofNat d.diff * K_SCALE).toNat = d.diff * K_SCALE.toNat := by
  rw [UInt64.toNat_mul, ofNat_toNat' (diff_lt d)]
  exact Nat.mod_eq_of_lt small

/-- What the move left of the budget, in index units. -/
private theorem leftIs (d : Price) (small : Fits d.budget) (within : d.diff ≤ d.budget)
    (room : d.budget * K_SCALE.toNat < 2 ^ 64) :
    (UInt64.ofNat d.budget * K_SCALE - UInt64.ofNat d.diff * K_SCALE).toNat = (d.budget - d.diff) * K_SCALE.toNat := by
  have le : d.diff * K_SCALE.toNat ≤ d.budget * K_SCALE.toNat := Nat.mul_le_mul_right _ within
  have moved := movedNat d (Nat.lt_of_le_of_lt le room)
  have most : (UInt64.ofNat d.budget * K_SCALE).toNat = d.budget * K_SCALE.toNat := by
    rw [UInt64.toNat_mul, ofNat_toNat' small]
    exact Nat.mod_eq_of_lt room
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [moved, most]; exact le)), moved, most,
    Nat.sub_mul]

/-- The handler's budget check is the one of the text. -/
theorem budget_iff (d : Price) (later : d.mkt.before.lastOracleSlot < d.c.slot) (u : Unit) :
    (Impl.NewPrice.withinBudget (priceSeen d) d.c.slot (UInt64.ofNat d.diff)).eval = .ok u ↔
      (if d.empty then d.side = 0 ∧ d.funding = 0
       else Fits d.budget ∧ d.diff ≤ d.budget ∧
         (if d.mkt.before.fundingCfg = 0 then d.side = 0 ∧ d.funding = 0
          else d.side.toNat ≤ 1 ∧ Fits (d.budget * K_SCALE.toNat) ∧ Fits d.fundingCap ∧
            d.funding ≤ min d.fundingCap ((d.budget - d.diff) * K_SCALE.toNat))) := by
  have later' := UInt64.lt_iff_toNat_lt.mp later
  have passed : (d.c.slot - d.mkt.before.lastOracleSlot).toNat = d.dt := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt later)]
    rfl
  have next : (d.c.slot == d.mkt.before.lastOracleSlot + 1) = decide (d.dt = 1) := by
    have top := UInt64.toNat_lt d.c.slot
    have after : (d.mkt.before.lastOracleSlot + 1).toNat = d.mkt.before.lastOracleSlot.toNat + 1 := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by change _ + 1 < _; omega)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, after]
    unfold Price.dt
    omega
  have half : ∀ x : UInt64, (x >>> 1).toNat = x.toNat / 2 := fun x => by
    rw [UInt64.toNat_shiftRight]
    exact Nat.shiftRight_eq_div_pow _ 1
  have step : (if d.c.slot == d.mkt.before.lastOracleSlot + 1 && decide (d.mkt.before.maxMoveBps > 1)
        then d.mkt.before.maxMoveBps >>> 1 else d.mkt.before.maxMoveBps).toNat =
      if d.dt = 1 ∧ 1 < d.mkt.before.maxMoveBps then d.mkt.before.maxMoveBps.toNat / 2
      else d.mkt.before.maxMoveBps.toNat := by
    rw [next]
    by_cases one : d.dt = 1 <;> by_cases big : 1 < d.mkt.before.maxMoveBps <;>
      simp [one, big, half]
  have budget : d.mkt.before.markPrice.toNat *
      (if d.c.slot == d.mkt.before.lastOracleSlot + 1 && decide (d.mkt.before.maxMoveBps > 1)
        then d.mkt.before.maxMoveBps >>> 1 else d.mkt.before.maxMoveBps).toNat / BPS_DEN.toNat = d.budget := by
    rw [step]
    rfl
  unfold Impl.NewPrice.withinBudget
  rw [cond_eval]
  by_cases nothing : d.empty
  · rw [ite_eq_left ((empty_iff d).mpr nothing), ite_eq_left nothing, require_ok, noFunding]
  rw [ite_eq_right (fun h => nothing ((empty_iff d).mp h)), ite_eq_right nothing]
  dsimp +zetaHave only [priceSeen]
  have fits : (UInt64.ofNat d.diff).toNat = d.diff := ofNat_toNat' (diff_lt d)
  have bps : BPS_DEN ≠ 0 := by decide
  have budgetIs : ∀ r, (Scalar.mulDiv d.mkt.before.markPrice
      (if d.c.slot == d.mkt.before.lastOracleSlot + 1 && decide (d.mkt.before.maxMoveBps > 1)
        then d.mkt.before.maxMoveBps >>> 1 else d.mkt.before.maxMoveBps) BPS_DEN).eval = .ok r ↔
      Fits d.budget ∧ r = UInt64.ofNat d.budget := fun r => by
    rw [mulDiv_ok, budget]
    exact ⟨fun h => h.2, fun h => ⟨bps, h⟩⟩
  simp only [Scalar.eval_ok_bind, require_ok, decide_eq_true_eq]
  have ten : (SLOTS_PER_8H * 10).toNat = SLOTS_PER_8H.toNat * 10 := by decide
  have counted : (if d.c.slot - d.mkt.before.lastOracleSlot < SLOTS_PER_8H * 10
        then d.c.slot - d.mkt.before.lastOracleSlot else SLOTS_PER_8H * 10).toNat =
      min d.dt (SLOTS_PER_8H.toNat * 10) := by
    split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt, passed, ten] at h
    · rw [passed]
      omega
    · rw [ten]
      omega
  have scale : (POS_SCALE * SLOTS_PER_8H).toNat = POS_SCALE.toNat * SLOTS_PER_8H.toNat := by decide
  have rate : ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ 65535 := by
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  have scaled : (((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF) * 100 *
        (if d.c.slot - d.mkt.before.lastOracleSlot < SLOTS_PER_8H * 10
          then d.c.slot - d.mkt.before.lastOracleSlot else SLOTS_PER_8H * 10) * K_SCALE).toNat =
      ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * min d.dt (SLOTS_PER_8H.toNat * 10) *
        K_SCALE.toNat := by
    have most : min d.dt (SLOTS_PER_8H.toNat * 10) ≤ 720000 := Nat.min_le_right _ _
    have first : ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 ≤ 6553500 := by omega
    have one : (((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF) * 100).toNat =
        ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 := by
      rw [UInt64.toNat_mul]
      exact Nat.mod_eq_of_lt (show _ * 100 < 2 ^ 64 by omega)
    have both := Nat.mul_le_mul first most
    have two : (((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF) * 100 *
          (if d.c.slot - d.mkt.before.lastOracleSlot < SLOTS_PER_8H * 10
            then d.c.slot - d.mkt.before.lastOracleSlot else SLOTS_PER_8H * 10)).toNat =
        ((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * min d.dt (SLOTS_PER_8H.toNat * 10) := by
      rw [UInt64.toNat_mul, one, counted]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt both (by decide))
    have ten' : K_SCALE.toNat = 10000 := rfl
    rw [UInt64.toNat_mul, two, ten']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 10000 both) (by decide))
  have cap : d.mkt.before.markPrice.toNat *
      (((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF) * 100 *
        (if d.c.slot - d.mkt.before.lastOracleSlot < SLOTS_PER_8H * 10
          then d.c.slot - d.mkt.before.lastOracleSlot else SLOTS_PER_8H * 10) * K_SCALE).toNat /
      (POS_SCALE * SLOTS_PER_8H).toNat = d.fundingCap := by
    rw [scaled, scale]
    rfl
  have nonzero : POS_SCALE * SLOTS_PER_8H ≠ 0 := by decide
  have capIs : ∀ r, (Scalar.mulDiv d.mkt.before.markPrice
      (((d.mkt.before.fundingCfg >>> 32) &&& 0xFFFF) * 100 *
        (if d.c.slot - d.mkt.before.lastOracleSlot < SLOTS_PER_8H * 10
          then d.c.slot - d.mkt.before.lastOracleSlot else SLOTS_PER_8H * 10) * K_SCALE)
      (POS_SCALE * SLOTS_PER_8H)).eval =
        .ok r ↔ Fits d.fundingCap ∧ r = UInt64.ofNat d.fundingCap := fun r => by
    rw [mulDiv_ok, cap]
    exact ⟨fun h => h.2, fun h => ⟨nonzero, h⟩⟩
  constructor
  · rintro ⟨b, got, _, within, rest⟩
    obtain ⟨small, rfl⟩ := (budgetIs b).mp got
    have value : (UInt64.ofNat d.budget).toNat = d.budget := ofNat_toNat' small
    rw [UInt64.le_iff_toNat_le, fits, value] at within
    refine ⟨small, within, ?_⟩
    rw [cond_eval] at rest
    by_cases none : d.mkt.before.fundingCfg = 0
    · rw [ite_eq_left (by rw [beq_iff_eq]; exact none), require_ok] at rest
      rw [ite_eq_left none]
      exact (noFunding d).mp rest
    rw [ite_eq_right (by rw [beq_iff_eq]; exact none)] at rest
    rw [ite_eq_right none]
    simp only [Scalar.eval_ok_bind, require_ok, Bool.and_eq_true] at rest
    obtain ⟨_, times, c, got, side, most⟩ := rest
    obtain ⟨roomSmall, rfl⟩ := (times_ok _ _ _ _).mp times
    rw [value] at roomSmall
    have left := leftIs d small within roomSmall
    obtain ⟨capSmall, rfl⟩ := (capIs c).mp got
    have capValue : (UInt64.ofNat d.fundingCap).toNat = d.fundingCap := ofNat_toNat' capSmall
    refine ⟨UInt8.le_iff_toNat_le.mp (of_decide_eq_true side), roomSmall, capSmall, ?_⟩
    have most' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true most)
    change d.funding ≤ _ at most'
    split at most' <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt, capValue, left] at h
    · rw [capValue] at most'
      omega
    · rw [left] at most'
      omega
  · rintro ⟨small, within, rest⟩
    have value : (UInt64.ofNat d.budget).toNat = d.budget := ofNat_toNat' small
    refine ⟨_, (budgetIs _).mpr ⟨small, rfl⟩, (), by rw [UInt64.le_iff_toNat_le, fits, value]; exact within, ?_⟩
    rw [cond_eval]
    by_cases none : d.mkt.before.fundingCfg = 0
    · rw [ite_eq_left (by rw [beq_iff_eq]; exact none), require_ok]
      rw [ite_eq_left none] at rest
      exact (noFunding d).mpr rest
    rw [ite_eq_right (by rw [beq_iff_eq]; exact none)]
    rw [ite_eq_right none] at rest
    obtain ⟨side, roomSmall, capSmall, most⟩ := rest
    have left := leftIs d small within roomSmall
    have capValue : (UInt64.ofNat d.fundingCap).toNat = d.fundingCap := ofNat_toNat' capSmall
    simp only [Scalar.eval_ok_bind, require_ok, Bool.and_eq_true]
    refine ⟨_, (times_ok _ _ _ _).mpr ⟨by rw [value]; exact roomSmall, rfl⟩,
      _, (capIs _).mpr ⟨capSmall, rfl⟩, decide_eq_true (UInt8.le_iff_toNat_le.mpr side), decide_eq_true ?_⟩
    rw [UInt64.le_iff_toNat_le]
    change d.funding ≤ _
    split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt, capValue, left] at h
    · rw [capValue]
      omega
    · rw [left]
      omega

/-- The index of a side that wins, and of one that pays. -/
theorem up_iff (d : Price) (fits : Fits d.step) (oi raw r : UInt64) :
    (Impl.NewPrice.up (UInt64.ofNat d.step) oi raw).eval = .ok r ↔ r = UInt64.ofNat (d.up oi raw) := by
  have value : (UInt64.ofNat d.step).toNat = d.step := ofNat_toNat' fits
  unfold Impl.NewPrice.up Price.up
  rw [cond_eval]
  by_cases all : raw = 0 ∨ raw ≤ oi
  · rw [ite_eq_left (by simpa only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le] using all),
      ite_eq_left all]
    show Except.ok _ = .ok r ↔ _
    rw [Except.ok.injEq, eq_comm]
  rw [ite_eq_right (by simpa only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le] using all),
    ite_eq_right all, mulDiv_ok, value]
  have nonzero : raw ≠ 0 := fun h => all (.inl h)
  have less : oi.toNat < raw.toNat := by
    have := mt UInt64.le_iff_toNat_le.mpr (fun h => all (.inr h))
    omega
  have small : oi.toNat * d.step / raw.toNat < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt ?_ fits
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.le_of_lt less))
  exact ⟨fun h => h.2.2, fun h => ⟨nonzero, small, h⟩⟩

theorem down_iff (d : Price) (fits : Fits d.step) (oi raw r : UInt64) :
    (Impl.NewPrice.down (UInt64.ofNat d.step) oi raw).eval = .ok r ↔
      Fits (d.down oi raw) ∧ r = UInt64.ofNat (d.down oi raw) := by
  have value : (UInt64.ofNat d.step).toNat = d.step := ofNat_toNat' fits
  unfold Impl.NewPrice.down Price.down
  rw [cond_eval]
  by_cases none : raw = 0
  · rw [ite_eq_left (by rw [beq_iff_eq]; exact none), ite_eq_left none]
    show Except.ok _ = .ok r ↔ _
    rw [Except.ok.injEq, eq_comm]
    exact ⟨fun h => ⟨fits, h⟩, fun h => h.2⟩
  rw [ite_eq_right (by rw [beq_iff_eq]; exact none), ite_eq_right none, ceil_ok, value]
  exact ⟨fun h => h.2, fun h => ⟨none, h⟩⟩

/-- Which branch the handler takes, and the size of the step. -/
theorem gain_facts (d : Price) (small : d.diff * K_SCALE.toNat < 2 ^ 64)
    (room : d.funding + d.diff * K_SCALE.toNat < 2 ^ 64) :
    (if (decide (d.new ≥ d.mkt.before.markPrice) == (d.side != 0)) = true then
        (UInt64.ofNat d.diff * K_SCALE) + byteArrayReadU64 d.ix 10
      else if (UInt64.ofNat d.diff * K_SCALE) ≥ byteArrayReadU64 d.ix 10 then
        (UInt64.ofNat d.diff * K_SCALE) - byteArrayReadU64 d.ix 10
      else byteArrayReadU64 d.ix 10 - (UInt64.ofNat d.diff * K_SCALE)).toNat = d.gain.natAbs ∧
    (if decide (if (decide (d.new ≥ d.mkt.before.markPrice) == (d.side != 0)) = true then
          d.new ≥ d.mkt.before.markPrice
        else if d.new ≥ d.mkt.before.markPrice then (UInt64.ofNat d.diff * K_SCALE) ≥ byteArrayReadU64 d.ix 10
        else byteArrayReadU64 d.ix 10 > (UInt64.ofNat d.diff * K_SCALE)) = true
      then 0 ≤ d.gain else d.gain ≤ 0) := by
  have diff : (UInt64.ofNat d.diff * K_SCALE).toNat = d.diff * 10000 := movedNat d small
  have ten : K_SCALE.toNat = 10000 := rfl
  have funding : (byteArrayReadU64 d.ix 10).toNat = d.funding := rfl
  rw [ten] at small room
  have shorts : (d.side != 0) = !decide (d.side = 0) := by
    by_cases h : d.side = 0 <;> simp [h]
  have gain : d.gain = ((d.new.toNat : Int) - d.mkt.before.markPrice.toNat) * 10000 +
      (if d.side = 0 then -(d.funding : Int) else d.funding) := rfl
  have gap : d.diff = (d.new.toNat - d.mkt.before.markPrice.toNat) +
      (d.mkt.before.markPrice.toNat - d.new.toNat) := rfl
  have order : d.new ≥ d.mkt.before.markPrice ↔ d.mkt.before.markPrice.toNat ≤ d.new.toNat := UInt64.le_iff_toNat_le
  rw [shorts]
  by_cases up : d.new ≥ d.mkt.before.markPrice <;> by_cases pays : d.side = 0 <;>
    by_cases less : d.funding ≤ d.diff * 10000 <;>
    simp only [up, pays, decide_true, decide_false, Bool.not_true, Bool.not_false, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte,
      show (true == false) = false from rfl, show (false == true) = false from rfl, ge_iff_le,
      gt_iff_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, diff, funding, decide_eq_true_eq] <;>
    rw [order] at up <;>
    (refine ⟨?_, ?_⟩
     · (try split) <;>
         (first
           | rw [UInt64.toNat_add, diff, funding, Nat.mod_eq_of_lt (show d.diff * 10000 + d.funding < 2 ^ 64 by rw [Nat.add_comm]; exact room)]
           | rw [UInt64.toNat_sub_of_le _ _ (show byteArrayReadU64 d.ix 10 ≤ UInt64.ofNat d.diff * K_SCALE by
                 rw [UInt64.le_iff_toNat_le, diff, funding]; omega), diff, funding]
           | rw [UInt64.toNat_sub_of_le _ _ (show UInt64.ofNat d.diff * K_SCALE ≤ byteArrayReadU64 d.ix 10 by
                 rw [UInt64.le_iff_toNat_le, diff, funding]; omega), diff, funding]) <;>
         rw [gain] <;> simp only [pays, ↓reduceIte] <;> omega
     · (try split) <;> rw [gain] <;> simp only [pays, ↓reduceIte] <;> omega)

/-- The indices of the text, by the branch that the handler takes. -/
theorem indices (d : Price) (wins : Bool) (sign : if wins = true then 0 ≤ d.gain else d.gain ≤ 0) :
    let m := d.mkt.before
    d.kLong = (if wins then (m.kLong.toNat : Int) + d.up m.oiLong m.rawBasisLong
      else m.kLong.toNat - d.down m.oiLong m.rawBasisLong) ∧
    d.kShort = (if wins then (m.kShort.toNat : Int) - d.down m.oiShort m.rawBasisShort
      else m.kShort.toNat + d.up m.oiShort m.rawBasisShort) := by
  have still : d.gain = 0 → ∀ oi raw : UInt64, d.up oi raw = 0 ∧ d.down oi raw = 0 := fun zero oi raw => by
    have step : d.step = 0 := by
      unfold Price.step
      rw [zero]
      rfl
    unfold Price.up Price.down
    rw [step]
    refine ⟨by split <;> simp, ?_⟩
    split
    · rfl
    · rename_i h
      have : raw.toNat ≠ 0 := fun z => h (UInt64.toNat_inj.mp z)
      rw [Nat.mul_zero, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)
  cases wins
  · simp only [Bool.false_eq_true, ↓reduceIte] at sign ⊢
    unfold Price.kLong Price.kShort
    by_cases h : 0 ≤ d.gain
    · have zero : d.gain = 0 := by omega
      simp only [h, ↓reduceIte, (still zero _ _).1, (still zero _ _).2, Int.natCast_zero, Int.add_zero,
        Int.sub_zero, and_self]
    · simp only [h, ↓reduceIte, and_self]
  · simp only [↓reduceIte] at sign ⊢
    unfold Price.kLong Price.kShort
    simp only [sign, ↓reduceIte, and_self]

theorem up_le (d : Price) (oi raw : UInt64) : d.up oi raw ≤ d.step := by
  unfold Price.up
  split
  · exact Nat.le_refl _
  · rename_i h
    have less : oi.toNat < raw.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr (fun l => h (.inr l))
      omega
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.le_of_lt less))

theorem premium_eq (d : Price) (later : d.mkt.before.lastOracleSlot < d.c.slot) :
    oraclePremiumPure (priceSeen d).empty d.mkt.before.fundingCfg (d.c.slot - d.mkt.before.lastOracleSlot)
      d.mkt.before.premiumEwma = d.premium := by
  have passed : d.c.slot - d.mkt.before.lastOracleSlot = UInt64.ofNat d.dt := by
    refine UInt64.toNat_inj.mp ?_
    have top := UInt64.toNat_lt d.c.slot
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt later), ofNat_toNat' (show d.dt < 2 ^ 64 by
      unfold Price.dt
      omega)]
    rfl
  have positive : UInt64.ofNat d.dt ≠ 0 := by
    rw [← passed]
    intro h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt later)] at this
    have := UInt64.lt_iff_toNat_lt.mp later
    change _ = 0 at *
    omega
  have empty : (priceSeen d).empty = decide d.empty := by
    rw [Bool.eq_iff_iff, empty_iff, decide_eq_true_eq]
  unfold oraclePremiumPure Price.premium
  rw [passed, empty]
  simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, positive, or_false, ge_iff_le]

/-- Both branches of the handler: the indices stay in their fields, and are those of the text. -/
theorem branches (d : Price) (fits : Fits d.step) (wins : Bool) (sign : if wins = true then 0 ≤ d.gain else d.gain ≤ 0)
    (r : Impl.NewPrice.Moved) :
    let m := d.mkt.before
    (condScalar wins
      (do
        let a ← Impl.NewPrice.up (UInt64.ofNat d.step) m.oiLong m.rawBasisLong
        let kLong ← Scalar.add m.kLong a
        let b ← Impl.NewPrice.down (UInt64.ofNat d.step) m.oiShort m.rawBasisShort
        let kShort ← Scalar.sub m.kShort b
        Pure.pure ⟨kLong, kShort, d.premium⟩)
      (do
        let a ← Impl.NewPrice.down (UInt64.ofNat d.step) m.oiLong m.rawBasisLong
        let kLong ← Scalar.sub m.kLong a
        let b ← Impl.NewPrice.up (UInt64.ofNat d.step) m.oiShort m.rawBasisShort
        let kShort ← Scalar.add m.kShort b
        Pure.pure (⟨kLong, kShort, d.premium⟩ : Impl.NewPrice.Moved))).eval = .ok r ↔
    (0 ≤ d.kLong ∧ 0 ≤ d.kShort ∧ Fits d.kLong.toNat ∧ Fits d.kShort.toNat) ∧
      r = ⟨UInt64.ofNat d.kLong.toNat, UInt64.ofNat d.kShort.toNat, d.premium⟩ := by
  intro m
  have stepSmall : ∀ oi raw, d.up oi raw < 2 ^ 64 := fun oi raw => Nat.lt_of_le_of_lt (up_le d oi raw) fits
  have index := indices d wins sign
  have topL := UInt64.toNat_lt d.mkt.before.kLong
  have topS := UInt64.toNat_lt d.mkt.before.kShort
  rw [cond_eval]
  cases wins <;> simp only [↓reduceIte, Bool.false_eq_true] at index ⊢ <;>
    simp only [Scalar.eval_ok_bind, up_iff d fits, down_iff d fits, add_ok, sub_ok, Scalar.eval_ok_pure, m]
  · constructor
    · rintro ⟨_, ⟨downSmall, rfl⟩, _, ⟨long, rfl⟩, _, rfl, _, ⟨short, rfl⟩, rfl⟩
      unfold Fits at downSmall
      rw [ofNat_toNat' downSmall] at long
      rw [ofNat_toNat' (stepSmall _ _)] at short
      have a : d.kLong.toNat = d.mkt.before.kLong.toNat - d.down d.mkt.before.oiLong d.mkt.before.rawBasisLong := by
        have := index.1
        omega
      have b : d.kShort.toNat = d.mkt.before.kShort.toNat + d.up d.mkt.before.oiShort d.mkt.before.rawBasisShort := by
        have := index.2
        omega
      have longIs : d.mkt.before.kLong - UInt64.ofNat (d.down d.mkt.before.oiLong d.mkt.before.rawBasisLong) =
          UInt64.ofNat d.kLong.toNat := by
        refine UInt64.toNat_inj.mp ?_
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [ofNat_toNat' downSmall]; exact long)),
          ofNat_toNat' downSmall, ofNat_toNat' (show d.kLong.toNat < 2 ^ 64 by omega), a]
      have shortIs : d.mkt.before.kShort + UInt64.ofNat (d.up d.mkt.before.oiShort d.mkt.before.rawBasisShort) =
          UInt64.ofNat d.kShort.toNat := by
        refine UInt64.toNat_inj.mp ?_
        rw [UInt64.toNat_add, ofNat_toNat' (stepSmall _ _), Nat.mod_eq_of_lt short,
          ofNat_toNat' (show d.kShort.toNat < 2 ^ 64 by omega), b]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, by rw [longIs, shortIs]⟩
      · have := index.1
        omega
      · have := index.2
        omega
      · show d.kLong.toNat < 2 ^ 64
        omega
      · show d.kShort.toNat < 2 ^ 64
        omega
    · rintro ⟨⟨longLow, shortLow, longHigh, shortHigh⟩, rfl⟩
      have longTop : d.kLong.toNat < 2 ^ 64 := longHigh
      have shortTop : d.kShort.toNat < 2 ^ 64 := shortHigh
      have long : d.down d.mkt.before.oiLong d.mkt.before.rawBasisLong ≤ d.mkt.before.kLong.toNat := by
        have := index.1
        omega
      have short : d.mkt.before.kShort.toNat + d.up d.mkt.before.oiShort d.mkt.before.rawBasisShort < 2 ^ 64 := by
        have := index.2
        omega
      have downSmall : d.down d.mkt.before.oiLong d.mkt.before.rawBasisLong < 2 ^ 64 :=
        Nat.lt_of_le_of_lt long topL
      refine ⟨_, ⟨downSmall, rfl⟩, _, ⟨by rw [ofNat_toNat' downSmall]; exact long, rfl⟩, _, rfl, _,
        ⟨by rw [ofNat_toNat' (stepSmall _ _)]; exact short, rfl⟩, ?_⟩
      congr 1
      · refine (UInt64.toNat_inj.mp ?_)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [ofNat_toNat' downSmall]; exact long)),
          ofNat_toNat' downSmall, ofNat_toNat' longTop]
        have := index.1
        omega
      · refine (UInt64.toNat_inj.mp ?_)
        rw [UInt64.toNat_add, ofNat_toNat' (stepSmall _ _), Nat.mod_eq_of_lt short, ofNat_toNat' shortTop]
        have := index.2
        omega
  · constructor
    · rintro ⟨_, rfl, _, ⟨long, rfl⟩, _, ⟨downSmall, rfl⟩, _, ⟨short, rfl⟩, rfl⟩
      rw [ofNat_toNat' (stepSmall _ _)] at long
      unfold Fits at downSmall
      rw [ofNat_toNat' downSmall] at short
      have a : d.kLong.toNat = d.mkt.before.kLong.toNat + d.up d.mkt.before.oiLong d.mkt.before.rawBasisLong := by
        have := index.1
        omega
      have b : d.kShort.toNat = d.mkt.before.kShort.toNat - d.down d.mkt.before.oiShort d.mkt.before.rawBasisShort := by
        have := index.2
        omega
      have longIs : d.mkt.before.kLong + UInt64.ofNat (d.up d.mkt.before.oiLong d.mkt.before.rawBasisLong) =
          UInt64.ofNat d.kLong.toNat := by
        refine UInt64.toNat_inj.mp ?_
        rw [UInt64.toNat_add, ofNat_toNat' (stepSmall _ _), Nat.mod_eq_of_lt long,
          ofNat_toNat' (show d.kLong.toNat < 2 ^ 64 by omega), a]
      have shortIs : d.mkt.before.kShort - UInt64.ofNat (d.down d.mkt.before.oiShort d.mkt.before.rawBasisShort) =
          UInt64.ofNat d.kShort.toNat := by
        refine UInt64.toNat_inj.mp ?_
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [ofNat_toNat' downSmall]; exact short)),
          ofNat_toNat' downSmall, ofNat_toNat' (show d.kShort.toNat < 2 ^ 64 by omega), b]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, by rw [longIs, shortIs]⟩
      · have := index.1
        omega
      · have := index.2
        omega
      · show d.kLong.toNat < 2 ^ 64
        omega
      · show d.kShort.toNat < 2 ^ 64
        omega
    · rintro ⟨⟨longLow, shortLow, longHigh, shortHigh⟩, rfl⟩
      have longTop : d.kLong.toNat < 2 ^ 64 := longHigh
      have shortTop : d.kShort.toNat < 2 ^ 64 := shortHigh
      have long : d.mkt.before.kLong.toNat + d.up d.mkt.before.oiLong d.mkt.before.rawBasisLong < 2 ^ 64 := by
        have := index.1
        omega
      have short : d.down d.mkt.before.oiShort d.mkt.before.rawBasisShort ≤ d.mkt.before.kShort.toNat := by
        have := index.2
        omega
      have downSmall : d.down d.mkt.before.oiShort d.mkt.before.rawBasisShort < 2 ^ 64 :=
        Nat.lt_of_le_of_lt short topS
      refine ⟨_, rfl, _, ⟨by rw [ofNat_toNat' (stepSmall _ _)]; exact long, rfl⟩, _, ⟨downSmall, rfl⟩, _,
        ⟨by rw [ofNat_toNat' downSmall]; exact short, rfl⟩, ?_⟩
      congr 1
      · refine (UInt64.toNat_inj.mp ?_)
        rw [UInt64.toNat_add, ofNat_toNat' (stepSmall _ _), Nat.mod_eq_of_lt long, ofNat_toNat' longTop]
        have := index.1
        omega
      · refine (UInt64.toNat_inj.mp ?_)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [ofNat_toNat' downSmall]; exact short)),
          ofNat_toNat' downSmall, ofNat_toNat' shortTop]
        have := index.2
        omega

theorem move_iff (d : Price) (r : Impl.NewPrice.Moved) :
    (Impl.NewPrice.move (priceSeen d) d.c.slot).eval = .ok r ↔
      d.Calc ∧ r = ⟨UInt64.ofNat d.kLong.toNat, UInt64.ofNat d.kShort.toNat, d.premium⟩ := by
  have diffIs : ∀ [Decidable (d.new ≥ d.mkt.before.markPrice)],
      (if d.new ≥ d.mkt.before.markPrice then d.new - d.mkt.before.markPrice
        else d.mkt.before.markPrice - d.new) = UInt64.ofNat d.diff := by
    intro _
    refine UInt64.toNat_inj.mp ?_
    rw [ofNat_toNat' (diff_lt d)]
    unfold Price.diff
    split <;> rename_i h
    · have := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.toNat_sub_of_le _ _ h]
      omega
    · have less : d.new ≤ d.mkt.before.markPrice := by
        rw [UInt64.le_iff_toNat_le]
        have := mt UInt64.le_iff_toNat_le.mpr h
        omega
      have := UInt64.le_iff_toNat_le.mp less
      rw [UInt64.toNat_sub_of_le _ _ less]
      omega
  have largest : (if d.mkt.before.oiLong > d.mkt.before.oiShort then d.mkt.before.oiLong
      else d.mkt.before.oiShort).toNat = max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat := by
    split <;> rename_i h <;> rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h <;> omega
  have price : (decide (d.new > 0) && decide (d.new ≤ MAX_PRICE)) = true ↔ 0 < d.new ∧ d.new ≤ MAX_PRICE := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  have scale : POS_SCALE ≠ 0 := by decide
  -- funding and price change fit together
  have room : d.mkt.before.lastOracleSlot < d.c.slot → d.diff * K_SCALE.toNat < 2 ^ 64 →
      (if d.empty then d.side = 0 ∧ d.funding = 0
       else Fits d.budget ∧ d.diff ≤ d.budget ∧
         (if d.mkt.before.fundingCfg = 0 then d.side = 0 ∧ d.funding = 0
          else d.side.toNat ≤ 1 ∧ Fits (d.budget * K_SCALE.toNat) ∧ Fits d.fundingCap ∧
            d.funding ≤ min d.fundingCap ((d.budget - d.diff) * K_SCALE.toNat))) →
      d.funding + d.diff * K_SCALE.toNat < 2 ^ 64 := fun _ moved h => by
    split at h
    · omega
    · obtain ⟨_, within, rest⟩ := h
      split at rest
      · omega
      · obtain ⟨-, small, -, most⟩ := rest
        unfold Fits at small
        have := Nat.le_trans most (Nat.min_le_right _ _)
        rw [Nat.sub_mul] at this
        have := Nat.mul_le_mul_right K_SCALE.toNat within
        omega
  -- and the price change alone does, whenever the step does
  have movedFits : d.mkt.before.lastOracleSlot < d.c.slot → Fits d.step →
      (if d.empty then d.side = 0 ∧ d.funding = 0
       else Fits d.budget ∧ d.diff ≤ d.budget ∧
         (if d.mkt.before.fundingCfg = 0 then d.side = 0 ∧ d.funding = 0
          else d.side.toNat ≤ 1 ∧ Fits (d.budget * K_SCALE.toNat) ∧ Fits d.fundingCap ∧
            d.funding ≤ min d.fundingCap ((d.budget - d.diff) * K_SCALE.toNat))) →
      d.diff * K_SCALE.toNat < 2 ^ 64 := fun _ fits h => by
    have none : d.funding = 0 → d.diff * K_SCALE.toNat < 2 ^ 64 := fun zero => by
      have same : d.diff * K_SCALE.toNat = d.step := by
        have ten : K_SCALE.toNat = 10000 := rfl
        unfold Price.step Price.gain Price.diff
        rw [zero, ten]
        split <;> omega
      rw [same]
      exact fits
    split at h
    · exact none h.2
    · obtain ⟨_, within, rest⟩ := h
      split at rest
      · exact none rest.2
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ within) rest.2.1
  unfold Impl.NewPrice.move
  dsimp +zetaHave +instances only [priceSeen]
  simp only [Scalar.eval_ok_bind, require_ok, diffIs]
  unfold Price.Calc
  constructor
  · rintro ⟨_, later, _, priced, u, budget, m, times, q, ceil, _, notional, branch⟩
    have later := of_decide_eq_true later
    have budget := (budget_iff d later u).mp budget
    obtain ⟨moved, rfl⟩ := (times_ok _ _ _ _).mp times
    rw [ofNat_toNat' (diff_lt d)] at moved
    obtain ⟨_, qSmall, rfl⟩ := (ceil_ok _ _ _ _).mp ceil
    have notional := UInt64.le_iff_toNat_le.mp (of_decide_eq_true notional)
    rw [ofNat_toNat' qSmall] at notional
    replace notional : (max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) /
        POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat := by
      rw [← largest]
      exact notional
    have facts := gain_facts d moved (room later moved budget)
    have fits : Fits d.step := by
      unfold Fits Price.step
      rw [← facts.1]
      exact UInt64.toNat_lt _
    have stepIs : (if (decide (d.new ≥ d.mkt.before.markPrice) == (d.side != 0)) = true then
          UInt64.ofNat d.diff * K_SCALE + byteArrayReadU64 d.ix 10
        else if UInt64.ofNat d.diff * K_SCALE ≥ byteArrayReadU64 d.ix 10 then
          UInt64.ofNat d.diff * K_SCALE - byteArrayReadU64 d.ix 10
        else byteArrayReadU64 d.ix 10 - UInt64.ofNat d.diff * K_SCALE) = UInt64.ofNat d.step := by
      refine UInt64.toNat_inj.mp ?_
      rw [ofNat_toNat' fits, facts.1]
      rfl
    erw [stepIs, premium_eq d later] at branch
    obtain ⟨⟨a, b, c, e⟩, rfl⟩ := (branches d fits _ facts.2 r).mp branch
    exact ⟨⟨later, (price.mp priced).1, (price.mp priced).2, budget, notional, fits, a, b, c, e⟩, rfl⟩
  · rintro ⟨⟨later, positive, most, budget, notional, fits, longLow, shortLow, longHigh, shortHigh⟩, rfl⟩
    have moved := movedFits later fits budget
    have facts := gain_facts d moved (room later moved budget)
    have qSmall : (max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat * d.new.toNat + POS_SCALE.toNat - 1) /
        POS_SCALE.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt notional (by decide)
    rw [← largest] at qSmall notional
    have budgetOk := (budget_iff d later ()).mpr budget
    refine ⟨(), decide_eq_true later, (), price.mpr ⟨positive, most⟩, (), budgetOk,
      _, (times_ok _ _ _ _).mpr ⟨by rw [ofNat_toNat' (diff_lt d)]; exact moved, rfl⟩,
      _, (ceil_ok _ _ _ _).mpr ⟨scale, qSmall, rfl⟩, (),
      decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq (ofNat_toNat' qSmall)) notional)), ?_⟩
    have stepIs : (if (decide (d.new ≥ d.mkt.before.markPrice) == (d.side != 0)) = true then
          UInt64.ofNat d.diff * K_SCALE + byteArrayReadU64 d.ix 10
        else if UInt64.ofNat d.diff * K_SCALE ≥ byteArrayReadU64 d.ix 10 then
          UInt64.ofNat d.diff * K_SCALE - byteArrayReadU64 d.ix 10
        else byteArrayReadU64 d.ix 10 - UInt64.ofNat d.diff * K_SCALE) = UInt64.ofNat d.step := by
      refine UInt64.toNat_inj.mp ?_
      rw [ofNat_toNat' fits, facts.1]
      rfl
    erw [stepIs, premium_eq d later]
    exact (branches d fits _ facts.2 _).mpr ⟨⟨longLow, shortLow, longHigh, shortHigh⟩, rfl⟩

/-! ## Op 4: the call -/

theorem priceEntry_eq : priceEntry =
    exactly Impl.NewPrice.Oracle.count (Handler.entry newPrice LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_price : Attempt.Routes Percolator.Core.program IxOp.updateOracle
    (exactly Impl.NewPrice.Oracle.count (Handler.entry newPrice LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  priceEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem price_safe (now : UInt64) : (newPrice now).toUpdateN.Safe := by
  refine (newPrice now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Market.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Rec.Market.set_fits _ _ (by decide)

theorem price_bounded (now : UInt64) : (newPrice now).toUpdateN.Bounded := by
  refine (newPrice now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [newPrice, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct Impl.NewPrice.Oracle.mkt).data.size = Rec.Market.size :=
      (sat _ (List.Mem.head _)).exactSize _ rfl
    simp only [newPrice]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct Impl.NewPrice.Oracle.mkt).data.size).toNat
         rw [held]
         decide)
      | exact Nat.le_trans (show _ ≤ UInt64.toNat 18 by decide) (by assumption)

private theorem price_reads (d : Price) (v : Impl.NewPrice.Seen)
    (read : (newPrice d.c.slot).read.eval d.inputs = .ok v) :
    (UInt64.ofNat d.ix.size = 18 ∧ d.mkt.before.status = STATUS_ACTIVE ∧ d.mkt.before.oracleAuth = d.oracle.key) ∧
      v = priceSeen d := by
  simp only [newPrice] at read
  reads_ok [Rec.Market.q.status, Rec.Market.q.oracleAuth, Rec.Market.q.lastOracleSlot, Rec.Market.q.markPrice,
    Rec.Market.q.maxMoveBps, Rec.Market.q.fundingCfg, Rec.Market.q.oiLong, Rec.Market.q.oiShort,
    Rec.Market.q.rawBasisLong, Rec.Market.q.rawBasisShort, Rec.Market.q.kLong, Rec.Market.q.kShort,
    Rec.Market.q.premiumEwma, Query.arg] at read
  obtain ⟨len, status, auth, _, _, _, value⟩ := read
  exact ⟨⟨len, status, auth⟩, value.symm⟩

private theorem price_reads_ok (d : Price) (len : UInt64.ofNat d.ix.size = 18)
    (status : d.mkt.before.status = STATUS_ACTIVE) (auth : d.mkt.before.oracleAuth = d.oracle.key) :
    (newPrice d.c.slot).read.eval d.inputs = .ok (priceSeen d) := by
  simp only [newPrice]
  reads_ok [Rec.Market.q.status, Rec.Market.q.oracleAuth, Rec.Market.q.lastOracleSlot, Rec.Market.q.markPrice,
    Rec.Market.q.maxMoveBps, Rec.Market.q.fundingCfg, Rec.Market.q.oiLong, Rec.Market.q.oiShort,
    Rec.Market.q.rawBasisLong, Rec.Market.q.rawBasisShort, Rec.Market.q.kLong, Rec.Market.q.kShort,
    Rec.Market.q.premiumEwma, Query.arg]
  exact ⟨len, status, auth, (), (), (), rfl⟩

private theorem price_meets_iff (d : Price) : d.Meets (newPrice d.c.slot) ↔
    d.metas.length = 2 ∧ d.Distinct ∧ ((d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧ d.oracle.signed) ∧
    (UInt64.ofNat d.ix.size = 18 ∧ d.mkt.before.status = STATUS_ACTIVE ∧ d.mkt.before.oracleAuth = d.oracle.key) ∧
    d.Calc := by
  have specs : (∀ p ∈ (newPrice d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      (d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧ d.oracle.signed := by
    spec_facts [newPrice, Rec.Market.account, Rec.Market.accountOf]
    exact Iff.rfl
  constructor
  · rintro ⟨count, distinct, sat, v, w, read, done⟩
    obtain ⟨checks, value⟩ := price_reads d v read
    rw [value] at done
    exact ⟨count, distinct, specs.mp sat, checks, ((move_iff d w).mp done).1⟩
  · rintro ⟨count, distinct, sat, ⟨len, status, auth⟩, calc_⟩
    exact ⟨count, distinct, specs.mpr sat, _, _, price_reads_ok d len status auth, (move_iff d _).mpr ⟨calc_, rfl⟩⟩

theorem price_met (d : Price) (ok : d.ok) : d.Meets (newPrice d.c.slot) :=
  d.met_routed newPrice routes_price (price_safe _) (price_bounded _) ok

theorem price_works : Price.Works := by
  intro d
  constructor
  · intro ok
    obtain ⟨count, distinct, ⟨⟨writable, record⟩, signed⟩, ⟨len, status, auth⟩, calc_⟩ :=
      (price_meets_iff d).mp (price_met d ok)
    exact ⟨count, distinct, (d.ix_size_iff 18 (by decide)).mp len, writable, signed, record, status, auth, calc_⟩
  · intro ⟨count, distinct, size, writable, signed, record, status, auth, calc_⟩
    refine d.meets_routed newPrice routes_price (price_safe _) (price_bounded _) (fun _ _ _ => rfl)
      (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 18 ≤ d.ix.size by rw [size]; decide) ?_
    exact (price_meets_iff d).mpr ⟨count, distinct, ⟨⟨writable, record⟩, signed⟩,
      ⟨(d.ix_size_iff 18 (by decide)).mpr size, status, auth⟩, calc_⟩

theorem price_effect : Price.Effect := by
  intro d ok
  have met := price_met d ok
  obtain ⟨_, _, ⟨⟨_, record⟩, _⟩, _, calc_⟩ := (price_meets_iff d).mp met
  have ran := d.ran_routed routes_price ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨count, v, w, saw, _, read, computed, _, _, wrote⟩ := Handler.ran_quiet newPrice (price_safe _)
    (price_bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 2 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have target : d.key Impl.NewPrice.Oracle.mkt =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 count) 2).key Impl.NewPrice.Oracle.mkt := key _
  have value : v = priceSeen d := (price_reads d v read).2
  subst value
  have moved := ((move_iff d w).mp computed).2
  obtain ⟨live, owned, size, marker⟩ := record
  have big : Rec.Market.size.toNat ≤ d.mkt.old.data.size := Nat.le_of_eq size.symm
  have listed : (d.key Impl.NewPrice.Oracle.mkt, (Rec.Market.set [.kLong w.kLong, .kShort w.kShort,
      .premiumEwma w.premium, .markPrice d.new, .lastOracleSlot d.c.slot]).words) ∈
      List.ofFn (fun i : Fin 1 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 2 count) 2).key
          ((newPrice d.c.slot).targets i),
         ((newPrice d.c.slot).fields i (priceSeen d) d.c.slot w).words)) := by
    rw [target]
    exact List.mem_cons_self
  have data := d.newData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes
  have newData := (congrArg ChainAcct.data data).trans (TypedRecord.afterWrites_eq _ _)
  have after : d.mkt.after = { d.mkt.before with
      markPrice := d.new, lastOracleSlot := d.c.slot, premiumEwma := d.premium,
      kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat } := by
    change Rec.Market.readBytes d.mkt.new.data = _
    rw [show d.mkt.new.data = _ from newData, Rec.Market.readBytes_set d.mkt.old.data _ big, moved]
    rfl
  refine ⟨after, d.onlyData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change d.mkt.new.lamports ≠ 0
    rw [data]
    exact live
  · rw [data]
    exact owned
  · rw [show d.mkt.new.data = _ from newData, DslLifecycle.applyWordsBytes_size]
    exact size
  · rw [show d.mkt.new.data = _ from newData]
    exact Rec.Market.set_marker _ _ big marker
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    change _ ∈ [d.key Impl.NewPrice.Oracle.mkt]
    rw [target]
    exact List.mem_singleton.mpr rfl

theorem price_money (d : Price) (ok : d.ok) (dex vault : Pubkey) :
    MoneyBooked d.pid dex vault [d.mkt.key] d.c d.after := by
  obtain ⟨after, _, record, only⟩ := price_effect d ok
  obtain ⟨_, _, ⟨⟨_, old⟩, _⟩, _, _⟩ := (price_meets_iff d).mp (price_met d ok)
  have changed : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = { d.mkt.before with
      markPrice := d.new, lastOracleSlot := d.c.slot, premiumEwma := d.premium,
      kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat } := after
  obtain ⟨_, owned, size, marker⟩ := record
  obtain ⟨_, oldOwned, oldSize, oldMarker⟩ := old
  refine Resolve.balanced_market d only ok (owned.trans oldOwned.symm) (size.trans oldSize.symm)
    ⟨oldOwned, oldSize, oldMarker⟩ marker ?_ ?_ ?_ dex vault
  · have same := congrArg Rec.Market.dex changed
    exact same
  · have key := congrArg Rec.Market.oracleAuth changed
    exact congrArg Pubkey.w2 key
  · simp only [changed]
    rfl

/-- The remembered premium stays where it was, or between there and neutral. -/
theorem premium_near (d : Price)
    (low : PREM_ZERO.toNat ≤ d.mkt.before.premiumEwma.toNat + 10 ^ 6)
    (high : d.mkt.before.premiumEwma.toNat ≤ PREM_ZERO.toNat + 10 ^ 6) :
    PREM_ZERO.toNat ≤ d.premium.toNat + 10 ^ 6 ∧ d.premium.toNat ≤ PREM_ZERO.toNat + 10 ^ 6 := by
  have neutral : PREM_ZERO.toNat ≤ PREM_ZERO.toNat + 10 ^ 6 ∧ PREM_ZERO.toNat ≤ PREM_ZERO.toNat + 10 ^ 6 :=
    ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  have zero : PREM_ZERO.toNat = 4611686018427387904 := rfl
  unfold Price.premium
  dsimp only
  split
  · exact neutral
  split
  · exact ⟨low, high⟩
  split
  · exact neutral
  rename_i fresh
  have less : UInt64.ofNat d.dt < (d.mkt.before.fundingCfg >>> 48) &&& 0xFFFF := by
    rw [UInt64.lt_iff_toNat_lt]
    have := mt UInt64.le_iff_toNat_le.mpr (fun h => fresh (.inl h))
    omega
  have slots : ((d.mkt.before.fundingCfg >>> 48) &&& 0xFFFF).toNat ≤ 65535 := by
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  generalize ((d.mkt.before.fundingCfg >>> 48) &&& 0xFFFF) = n at less slots ⊢
  have left : (n - UInt64.ofNat d.dt).toNat ≤ n.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt less)]
    exact Nat.sub_le _ _
  generalize n - UInt64.ofNat d.dt = k at left ⊢
  have shrink : ∀ x : UInt64, x.toNat ≤ 10 ^ 6 → (x * k / n).toNat ≤ x.toNat := fun x small => by
    have product : x.toNat * k.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul small (Nat.le_trans left slots)) (by decide)
    rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt product]
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm n.toNat]
      exact Nat.mul_le_mul_left _ left)
  split <;> rename_i side
  · have side' := UInt64.le_iff_toNat_le.mp side
    have gap : (d.mkt.before.premiumEwma - PREM_ZERO).toNat = d.mkt.before.premiumEwma.toNat - PREM_ZERO.toNat :=
      UInt64.toNat_sub_of_le _ _ side
    have new := shrink (d.mkt.before.premiumEwma - PREM_ZERO) (by omega)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)]
    omega
  · have side' : d.mkt.before.premiumEwma.toNat < PREM_ZERO.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr side
      omega
    have under : d.mkt.before.premiumEwma ≤ PREM_ZERO := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt side')
    have gap : (PREM_ZERO - d.mkt.before.premiumEwma).toNat = PREM_ZERO.toNat - d.mkt.before.premiumEwma.toNat :=
      UInt64.toNat_sub_of_le _ _ under
    have new := shrink (PREM_ZERO - d.mkt.before.premiumEwma) (by omega)
    have fit : PREM_ZERO - d.mkt.before.premiumEwma |> fun x => x * k / n ≤ PREM_ZERO :=
      UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le _ _ fit]
    omega

theorem price_sane : Price.KeepsSane := by
  intro d ok dex sane
  obtain ⟨_, _, ⟨⟨_, record⟩, _⟩, _, calc_⟩ := (price_meets_iff d).mp (price_met d ok)
  obtain ⟨_, positive, most, _, notional, _⟩ := calc_
  obtain ⟨after, _, record', only⟩ := price_effect d ok
  have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
  have size' : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record'.2.2.1
  have now : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data = { d.mkt.before with
      markPrice := d.new, lastOracleSlot := d.c.slot, premiumEwma := d.premium,
      kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat } := after
  have marker : byteArrayReadU32 (d.after.acctOrEmpty d.mkt.key).data 0 =
      byteArrayReadU32 (d.c.acctOrEmpty d.mkt.key).data 0 := record'.2.2.2.trans record.2.2.2.symm
  have owner : (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner :=
    record'.2.1.trans record.2.1.symm
  have new : marketAt d.after d.mkt.key = { marketAt d.c d.mkt.key with
      markPrice := d.new, lastOracleSlot := d.c.slot, premiumEwma := d.premium,
      kLong := UInt64.ofNat d.kLong.toNat, kShort := UInt64.ofNat d.kShort.toNat } := by
    exact now
  have same : MarketOf d.after d.pid dex d.mkt.key ↔ MarketOf d.c d.pid dex d.mkt.key := by
    unfold MarketOf
    rw [new, owner, size', size, marker]
  refine sane_market (m := d.mkt.key) sane size (.inl size')
    (fun k ne => .inl (d.after_of_onlyChanges ok only (by simpa using ne))) same.mp (fun h => ?_)
  have limits := sane.2.2.1 _ h
  refine ⟨same.mpr h, record'.1, ?_⟩
  rw [new]
  refine ⟨rfl, rfl, rfl, rfl, rfl, id, ?_⟩
  obtain ⟨a, b, c, e, f, g, i, _, k, l, m, n, o, p, _, lo, hi, _, lent, share⟩ := limits
  have near := premium_near d lo hi
  refine ⟨a, b, c, e, f, g, i, ?_, k, l, m, n, o, p, most, near.1, near.2, fun z => ?_, lent, share⟩
  · have scale : POS_SCALE.toNat = 1000000 := rfl
    change max d.mkt.before.oiLong.toNat d.mkt.before.oiShort.toNat * d.new.toNat ≤ _
    rw [scale] at notional ⊢
    omega
  · have zero : d.new = 0 := z
    rw [zero] at positive
    exact absurd positive (by decide)

end Percolator.Core.Audit.Cranks
