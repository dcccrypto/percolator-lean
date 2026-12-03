/-
  Percolator.RescueMath
  **M4 — Rescue tranche: senior shares bought at the certified IMPAIRED NAV (pure `Nat` kernel),
  the dilution lemma L-RES, the Pareto bound vs "hold through the loss", and insurance units.**

  Port of Percolator V2.2 `percolator-prog/src/p4_rescue_ins.rs` (`rescue_admitted`,
  `rescue_shares`, `rescue_claim_delta`, `rescue_value_no_dilution`, `rescue_claim_no_dilution`,
  `rescue_par_per_share_not_raised`, `rescue_bound_readings`, `vault_value_net_of_backstop`,
  `backstop_recovery_split`, `mul_div_ceil`, `ins_units_for_topup`, `ins_units_to_burn`,
  `ins_units_value`, `ins_mint_admissible`, `ins_burn_admissible`, `ins_mint_no_dilution`,
  `ins_burn_no_dilution`), `vault_lp_v18.rs` (`vault_lp_senior_pricing_claim`) and the tag-112
  `RescueDeposit` handler in `v16_program.rs` (`handle_rescue_deposit`, phases 1, 3, 3b, 4-6),
  proved against the DRAFT statements `port-notes/STATEMENTS-M4-rescue.md` (Parts L, A, P, U, B).
  Style: `Percolator.Verify.T6ShareMath`, M1 `Percolator.TrancheMath`.

  Upstream: rescue is OURS ALONE (no tag 112 in Toly's Rust; Lean master has only the flat
  `PercolatorVault` at one NAV). Nothing upstream to reuse.

  ## SPEC DEPARTURE
  **What departs.** Toly's `PercolatorVault` has ONE share class priced at ONE current NAV; there
  is no par, no claim and no "impaired" entry: a deposit at NAV is the only entry and it cannot
  change anyone's claim. V2.2 tag 112 lets a rescuer buy SENIOR shares while the senior is
  IMPAIRED (`v < C`), priced at the certified impaired value `v` (`m = floor(x*S/v)`), NOT par,
  AND (bound vaults) grows the pooled senior PAR claim by `dC = floor(m*C/S)`. Normal senior
  entry (tag 75) is refused while impaired; rescue is the only impaired entry.

  **What it gives up vs Toly (plain words).** In Toly's vault a realized loss stays where it fell:
  every holder carries it pro rata and every later entrant pays the post-loss NAV for a claim on
  post-loss value only. With rescue the rescuer pays the impaired price but receives PAR claim
  (`C/S` per share) on every share, i.e. a claim `dC ≈ x*C/v > x` for `x` paid (up to `2x` at
  the 50% NAV floor, `claim_growth_bound`). The loss is therefore NOT fully served at the impaired
  price: the gap `dC - x` is a senior claim nobody paid for, funded out of future recovery that
  without the rescue would have gone to the JUNIOR (creator) tranche (`junior_recovery_harm`,
  finding F-M4-2). The rescuer also shares pro rata in the seniors' recovery back to par, as any
  NAV-priced entry would (`senior_recovery_harm_bound`, finding F-M4-1). So the loss is partly
  socialised onto incumbents' FUTURE upside rather than masked at par.

  **What we prove instead (Part P).** Rescue is Pareto-nonnegative for incumbents (a) at the
  rescue reading itself (`pareto_at_rescue_reading`, L-RES) and (b) on every further-loss path
  (`pareto_on_further_loss`). It is NOT pathwise Pareto-nonnegative on recovery paths: the exact
  worst-case harm to incumbent seniors is `≤ x*(C-v)/(v+x) + 1` atom (`senior_recovery_harm_bound`,
  `senior_recovery_harm_floor`) and to the junior `≤ dC - x ≤ x*(C-v)/v ≤ x`
  (`junior_recovery_harm`, `junior_harm_le`); machine-checked witnesses
  (`senior_harm_witness`, `junior_harm_witness`, admitted at the Rust-test scale) show both are
  strictly positive. Logged as findings F-M4-1 / F-M4-2.

  **Spec-compliant alternative (documented, NOT adopted).** No rescue; recapitalisation only by a
  plain deposit at current NAV into a flat (Toly) vault, which carries no par claim. That removes
  F-M4-2; F-M4-1 remains (inherent to any NAV-priced entry, `flat_nav_deposit_equivalence`).

  Other port notes: `Nat` arithmetic drops the Rust u128 overflow arms (overflow = fail closed in
  Rust; every statement is about the `some`/`ok` path, RM6). The dead `|| v == 0` admission arm
  is proved redundant (`v_zero_branch_dead`, RM7), as is the `b > U` burn arm
  (`burn_cap_branch_dead`). The handler's slippage guard `shares < min_shares` only refuses more
  and is not modelled.

  Core-invariant ties (conservation `C+I+R+S+F = V ≤ T_actual`, footprint/isolation, insurance
  entitlement, can_always_withdraw Thm 4a/4b) are Part D (satellite, after statement review);
  this module is the pure arithmetic kernel they are stated over. Part U/B already give the
  kernel halves of the insurance-entitlement tie (`burn_backed`, `sequential_withdrawals_solvent`,
  `units_value_partition_le`).

  STRICTLY PURE KERNEL LEAN: no `sorry`, no custom axioms, no `native_decide`/`bv_decide`, no
  heartbeat bumps. Headline theorems print `[propext, Classical.choice, Quot.sound]` at most.
-/

namespace Percolator.RescueMath

/-! ===========================================================================
    SECTION 0: constants and generic floor/ceil facts (proved, not assumed)
    =========================================================================== -/

/-- Basis-point denominator. -/
def BPS : Nat := 10_000
/-- `RESCUE_NAV_FLOOR_BPS` (D23/#595: 50%; the handler doc's "5%" is stale, RM1). -/
def RESCUE_NAV_FLOOR_BPS : Nat := 5_000
/-- `RESCUE_MIN_ATOMS`. -/
def RESCUE_MIN_ATOMS : Nat := 100_000_000
/-- `RESCUE_MAX_MULT`. -/
def RESCUE_MAX_MULT : Nat := 10
/-- `INS_UNITS_GENESIS_MIN_ATOMS` (W-1). -/
def INS_UNITS_GENESIS_MIN_ATOMS : Nat := 1_000_000

/-- Floor division: `q * d ≤ a`. -/
theorem floor_mul_le (a d : Nat) : a / d * d ≤ a := Nat.div_mul_le_self a d

/-- Floor division is tight: `a < (a/d + 1) * d` for `d > 0`. -/
theorem lt_floor_succ_mul (a d : Nat) (hd : 0 < d) : a < a / d * d + d :=
  Nat.lt_div_mul_add hd

/-- Cross-multiplied comparison of two floors: `p*(S+m) ≤ q*S → p/S ≤ q/(S+m)`. -/
theorem div_le_div_of_cross (p q S m : Nat) (hS : 0 < S) (h : p * (S + m) ≤ q * S) :
    p / S ≤ q / (S + m) := by
  have hSm : 0 < S + m := by omega
  rw [Nat.le_div_iff_mul_le hSm]
  have h1 : p / S * S ≤ p := floor_mul_le p S
  have h2 : p / S * S * (S + m) ≤ p * (S + m) := Nat.mul_le_mul_right _ h1
  have h3 : p / S * (S + m) * S ≤ q * S := by
    calc p / S * (S + m) * S = p / S * S * (S + m) := by
          rw [Nat.mul_assoc, Nat.mul_comm (S + m) S, ← Nat.mul_assoc]
      _ ≤ p * (S + m) := h2
      _ ≤ q * S := h
  exact Nat.le_of_mul_le_mul_right h3 hS

/-- `ceil(a*b/d)` exactly as Rust `mul_div_ceil` (overflow arm dropped, RM6). -/
def mulDivCeil (a b d : Nat) : Option Nat :=
  if d = 0 then none else some (a * b / d + (if a * b % d ≠ 0 then 1 else 0))

theorem mulDivCeil_spec (a b d c : Nat) (h : mulDivCeil a b d = some c) :
    0 < d ∧ a * b ≤ c * d ∧ c * d < a * b + d := by
  unfold mulDivCeil at h
  generalize a * b = p at *
  by_cases hd : d = 0
  · simp [hd] at h
  · simp only [hd, ite_false, Option.some.injEq] at h
    have hdm := Nat.div_add_mod p d
    have hlt := Nat.mod_lt p (Nat.pos_of_ne_zero hd)
    have hc : (p / d) * d = d * (p / d) := Nat.mul_comm _ _
    refine ⟨Nat.pos_of_ne_zero hd, ?_⟩
    by_cases hr : p % d = 0
    · simp only [hr, ne_eq, not_true_eq_false, ite_false, Nat.add_zero] at h
      subst h; omega
    · simp only [hr, ne_eq, not_false_eq_true, ite_true] at h
      subst h; rw [Nat.add_mul]; omega

theorem mulDivCeil_some (a b d : Nat) (hd : 0 < d) : ∃ c, mulDivCeil a b d = some c := by
  unfold mulDivCeil; simp [Nat.pos_iff_ne_zero.mp hd]

/-! ===========================================================================
    PART A: admission (`rescue_admitted`)
    =========================================================================== -/

/-- Why a rescue is refused (`RescueRefusal`; processor maps to Custom 114 / 115). -/
inductive Refusal | notImpaired | navFloor | amount | shape
  deriving DecidableEq, Repr

/-- `rescue_admitted x v par s` (u128 overflow arms dropped, RM6). -/
def rescueAdmitted (x v par s : Nat) : Except Refusal Unit :=
  if s = 0 ∨ par = 0 then .error .shape
  else if par ≤ v then .error .notImpaired
  else if v * BPS < par * RESCUE_NAV_FLOOR_BPS ∨ v = 0 then .error .navFloor
  else if x < RESCUE_MIN_ATOMS ∨ v * RESCUE_MAX_MULT < x then .error .amount
  else .ok ()

/-- A1: exact admission characterisation. -/
theorem admitted_iff (x v par s : Nat) :
    rescueAdmitted x v par s = .ok () ↔
      0 < s ∧ 0 < par ∧ v < par ∧ par * 5000 ≤ v * BPS ∧ RESCUE_MIN_ATOMS ≤ x ∧ x ≤ 10 * v := by
  unfold rescueAdmitted RESCUE_NAV_FLOOR_BPS RESCUE_MAX_MULT BPS RESCUE_MIN_ATOMS
  by_cases h1 : s = 0 ∨ par = 0
  · simp only [h1, ite_true]; constructor
    · intro h; cases h
    · intro h; omega
  · simp only [h1, ite_false]
    by_cases h2 : par ≤ v
    · simp only [h2, ite_true]; constructor
      · intro h; cases h
      · intro h; omega
    · simp only [h2, ite_false]
      by_cases h3 : v * 10000 < par * 5000 ∨ v = 0
      · simp only [h3, ite_true]; constructor
        · intro h; cases h
        · intro h; omega
      · simp only [h3, ite_false]
        by_cases h4 : x < 100000000 ∨ v * 10 < x
        · simp only [h4, ite_true]; constructor
          · intro h; cases h
          · intro h; omega
        · simp only [h4, ite_false]; constructor
          · intro _; omega
          · intro _; trivial

/-- A2: a non-impaired vault is refused with `notImpaired` (tag 75 is the entry). -/
theorem not_impaired_refused (x v par s : Nat) (hle : par ≤ v) (hs : 0 < s) (hp : 0 < par) :
    rescueAdmitted x v par s = .error .notImpaired := by
  unfold rescueAdmitted
  have : ¬ (s = 0 ∨ par = 0) := by omega
  simp [this, hle]

/-- A3 (RM7): the Rust `|| v == 0` arm is dead given `par > 0` (the floor arm already fires). -/
theorem v_zero_branch_dead (v par : Nat) (hp : 0 < par) (hv : v = 0) :
    v * BPS < par * RESCUE_NAV_FLOOR_BPS := by
  subst hv; unfold BPS RESCUE_NAV_FLOOR_BPS; omega

/-- A4: an admitted rescue has `0 < v`, `C ≤ 2v` (50% floor) and `v < par`. -/
theorem admitted_v_pos (x v par s : Nat) (h : rescueAdmitted x v par s = .ok ()) :
    0 < v ∧ par ≤ 2 * v ∧ v < par ∧ 0 < s := by
  have := (admitted_iff x v par s).mp h
  unfold BPS at this; omega

/-- Rust test `rescue_rules` reading is admitted (non-vacuity of every `admitted` hypothesis). -/
theorem rust_test_admitted :
    rescueAdmitted 310_000_000 620_000_000 1_000_000_000 1_000_000_000 = .ok () := by
  rw [admitted_iff]; unfold BPS RESCUE_MIN_ATOMS; omega

example : rescueAdmitted 310_000_000 1_000_000_000 1_000_000_000 1 = .error .notImpaired :=
  not_impaired_refused _ _ _ _ (by omega) (by omega) (by omega)
example : rescueAdmitted 310_000_000 400_000_000 1_000_000_000 1 = .error .navFloor := by
  unfold rescueAdmitted BPS RESCUE_NAV_FLOOR_BPS; simp
example : (0 : Nat) * BPS < 7 * RESCUE_NAV_FLOOR_BPS := v_zero_branch_dead 0 7 (by omega) rfl

/-! ===========================================================================
    PART L: L-RES, the dilution lemma (rescue at impaired NAV cannot dilute incumbents)
    =========================================================================== -/

/-- `rescue_shares x s v = floor(x*s/v)`. -/
def rescueShares (x s v : Nat) : Option Nat := if s = 0 ∨ v = 0 then none else some (x * s / v)

/-- `rescue_claim_delta m c s = floor(m*c/s)`. -/
def rescueClaimDelta (m c s : Nat) : Option Nat := if s = 0 then none else some (m * c / s)

/-- L1 `rescue_value_no_dilution`: for every `m` with `m*v ≤ x*S` (in particular the floored
`rescueShares`), per-share value at the rescue reading does not fall:
`(v + x) * S ≥ v * (S + m)`. (Strengthened: `0 < S`, `0 < v` not needed.) -/
theorem rescue_value_no_dilution (v x S m : Nat) (h : m * v ≤ x * S) :
    v * (S + m) ≤ (v + x) * S := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm v m, Nat.mul_comm v S]; omega

/-- L1 negative control (Rust test): one share too many breaks the inequality. -/
theorem rescue_value_negative_control : ¬ ((1 + 1) * 1 ≥ 1 * (1 + 3)) := by decide

example : (62 : Nat) * (100 + 50) ≤ (62 + 31) * 100 :=
  rescue_value_no_dilution 62 31 100 50 (by decide)

/-- L2 `rescue_claim_no_dilution`: `(C + dC) * S ≥ v * (S + m)` whenever `v < C`,
`dC = floor(m*C/S)`. (Strengthened: the `m*v ≤ x*S` hypothesis is not needed — the par top-up
alone already covers the impaired value.) -/
theorem rescue_claim_no_dilution (v C S m dC : Nat) (hS : 0 < S) (hv : v < C)
    (hdC : dC = m * C / S) : v * (S + m) ≤ (C + dC) * S := by
  have hfl := lt_floor_succ_mul (m * C) S hS
  rw [← hdC] at hfl
  have h1 : v * m ≤ C * m := Nat.mul_le_mul_right m (Nat.le_of_lt hv)
  have h2 : (v + 1) * S ≤ C * S := Nat.mul_le_mul_right S hv
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm v S]
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm v S] at h2
  rw [Nat.mul_comm C m] at h1
  omega

/-- L1 + L2 as stated in the draft (all hypotheses kept, so this is the frozen form). -/
theorem rescue_claim_no_dilution_frozen (v C S m x dC : Nat) (hS : 0 < S) (hv : v < C)
    (_hm : m * v ≤ x * S) (hdC : dC = m * C / S) : (C + dC) * S ≥ v * (S + m) :=
  rescue_claim_no_dilution v C S m dC hS hv hdC

example : (62 : Nat) * (100 + 50) ≤ (100 + 50) * 100 :=
  rescue_claim_no_dilution 62 100 100 50 50 (by decide) (by decide) (by decide)

/-- L3 `rescue_par_per_share_not_raised` (I-RS2) and the total par-per-share loss is < 1 share's
worth: `(C+dC)*S ≤ C*(S+m) < (C+dC)*S + S`. -/
theorem par_per_share_not_raised (C S m dC : Nat) (hS : 0 < S) (hdC : dC = m * C / S) :
    (C + dC) * S ≤ C * (S + m) ∧ C * (S + m) < (C + dC) * S + S := by
  have hfl := lt_floor_succ_mul (m * C) S hS
  have hle := floor_mul_le (m * C) S
  rw [← hdC] at hfl hle
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm C S, Nat.mul_comm C m]
  omega

example : (100 + 50) * 100 ≤ 100 * (100 + 50) ∧ 100 * (100 + 50) < (100 + 50) * 100 + 100 :=
  par_per_share_not_raised 100 100 50 50 (by decide) (by decide)

/-- L6 `rescuer_pays_at_least_impaired_price`: rounding is against the rescuer, and tight. -/
theorem rescuer_pays_at_least_impaired_price (x S v m : Nat) (h : rescueShares x S v = some m) :
    m * v ≤ x * S ∧ x * S < (m + 1) * v := by
  unfold rescueShares at h
  by_cases h0 : S = 0 ∨ v = 0
  · simp [h0] at h
  · simp only [h0, ite_false, Option.some.injEq] at h
    subst h
    have hv : 0 < v := by omega
    refine ⟨floor_mul_le _ _, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]; exact lt_floor_succ_mul _ _ hv

example : (50 : Nat) * 62 ≤ 31 * 100 ∧ 31 * 100 < (50 + 1) * 62 :=
  rescuer_pays_at_least_impaired_price 31 100 62 50 (by decide)

/-- L6w (the departure, machine-checked): an ADMITTED rescue (Rust test `rescue_rules` scale)
buys shares strictly BELOW par: `m * C > x * S`. -/
theorem rescue_below_par_witness :
    ∃ x v C S m, rescueAdmitted x v C S = .ok () ∧ rescueShares x S v = some m ∧ m * C > x * S :=
  ⟨310_000_000, 620_000_000, 1_000_000_000, 1_000_000_000, 500_000_000,
    rust_test_admitted, by unfold rescueShares; simp, by decide⟩

/-- L7 `claim_growth_bound` (D23 comment, RM8): at the 50% floor `dC * v ≤ x * C` and
`dC ≤ 2 x`. -/
theorem claim_growth_bound (x v C S m dC : Nat) (hS : 0 < S)
    (hfloor : C * RESCUE_NAV_FLOOR_BPS ≤ v * BPS) (hm : m * v ≤ x * S) (hdC : dC = m * C / S) :
    dC * v ≤ x * C ∧ dC ≤ 2 * x := by
  have hle := floor_mul_le (m * C) S
  rw [← hdC] at hle
  -- dC*S*v ≤ m*C*v = (m*v)*C ≤ (x*S)*C
  have h1 : dC * S * v ≤ m * C * v := Nat.mul_le_mul_right v hle
  have h2 : m * v * C ≤ x * S * C := Nat.mul_le_mul_right C hm
  have h3 : dC * v * S ≤ x * C * S := by
    calc dC * v * S = dC * S * v := by rw [Nat.mul_assoc, Nat.mul_comm v S, ← Nat.mul_assoc]
      _ ≤ m * C * v := h1
      _ = m * v * C := by rw [Nat.mul_assoc, Nat.mul_comm C v, ← Nat.mul_assoc]
      _ ≤ x * S * C := h2
      _ = x * C * S := by rw [Nat.mul_assoc, Nat.mul_comm S C, ← Nat.mul_assoc]
  have h4 : dC * v ≤ x * C := Nat.le_of_mul_le_mul_right h3 hS
  refine ⟨h4, ?_⟩
  unfold RESCUE_NAV_FLOOR_BPS BPS at hfloor
  have hC2 : C ≤ 2 * v := by omega
  by_cases hv : v = 0
  · have : C = 0 := by omega
    subst this; rw [hdC]; simp
  · have h5 : dC * v ≤ (2 * x) * v := by
      calc dC * v ≤ x * C := h4
        _ ≤ x * (2 * v) := Nat.mul_le_mul_left x hC2
        _ = (2 * x) * v := by rw [← Nat.mul_assoc, Nat.mul_comm x 2]
    exact Nat.le_of_mul_le_mul_right h5 (Nat.pos_of_ne_zero hv)

example : 50 * 62 ≤ 31 * 100 ∧ 50 ≤ 2 * 31 :=
  claim_growth_bound 31 62 100 100 50 50 (by decide) (by decide) (by decide) (by decide)

/-- L8 (part 1): shares are monotone in the paid amount (so `m(x_eff) ≤ m(x)`). -/
theorem rescueShares_mono (x₁ x₂ S v : Nat) (h : x₁ ≤ x₂) : x₁ * S / v ≤ x₂ * S / v :=
  Nat.div_le_div_right (Nat.mul_le_mul_right S h)

/-- L8 `x_eff_le_x`: pricing on `x_eff ≤ x` (Rust phase 3b) only helps incumbents:
`(v + x) * S ≥ v * (S + m(x_eff))` and `m(x_eff) ≤ m(x)`. -/
theorem x_eff_no_dilution (v x xe S : Nat) (hxe : xe ≤ x) :
    v * (S + xe * S / v) ≤ (v + x) * S ∧ xe * S / v ≤ x * S / v := by
  have hm : xe * S / v * v ≤ xe * S := floor_mul_le _ _
  have h1 := rescue_value_no_dilution v xe S (xe * S / v) hm
  have h2 : (v + xe) * S ≤ (v + x) * S := Nat.mul_le_mul_right S (by omega)
  exact ⟨Nat.le_trans h1 h2, rescueShares_mono xe x S v hxe⟩

example : 62 * (100 + 30 * 100 / 62) ≤ (62 + 31) * 100 ∧ 30 * 100 / 62 ≤ 31 * 100 / 62 :=
  x_eff_no_dilution 62 31 30 100 (by decide)

end Percolator.RescueMath
