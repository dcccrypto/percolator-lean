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
  without the rescue would have gone to the JUNIOR (creator) tranche and THEN — when a bond
  tranche exists (tag 112 admits a tranche-0 rescue while bonds are outstanding; M3 recovery
  order seniors → bonds → junior) — to the BOND holders once the junior's recovery is exhausted
  (`junior_recovery_harm`; three-way `junior_bond_recovery_harm` (a) bonds + junior lose at most
  `dC - x`, (b) `b1 < b0 → j1 = 0`; admitted witness `bond_harm_witness`: bonds `500e6 → 310e6`;
  finding F-M4-2). The rescuer also shares pro rata in the seniors' recovery back to par, as any
  NAV-priced entry would (`senior_recovery_harm_bound`, finding F-M4-1). So the loss is partly
  socialised onto incumbents' FUTURE upside rather than masked at par.

  **KHUBAIR DECISION 05:06 GMT 4 Dec 2026 (frozen): JUNIORS BEAR THE EXTRA PAR.** F-M4-2 (the
  rescuer's unfunded par gap `dC − x`) is ACCEPTED AS DESIGN and borne by the junior (creator)
  tranche on the frozen 3-way statement P4-3way: junior first, then bond holders once the
  junior's recovery is exhausted. Recovery order unchanged. Proved: `junior_bears_extra_par`
  (exact accounting identity `b0 + j0 + x = b1 + j1 + dC`; junior charged `min(j0, dC − x)`, bonds
  the rest) + admitted witness `junior_bears_extra_par_witness`. The Gemini 100% bond-wipeout
  witness (`bond_wipeout_witness`) stays logged as a finding under this decision; the decision
  stands.

  **F-M4-3 (Gemini P1-2, flagged for Khubair, design fix open).** A rescue is a FIXED POINT of
  the impairment ratio (`rescue_ratio_fixed_point`: `v/C` unchanged up to floor dust), so a
  still-impaired vault re-admits a rescue of up to `10 v'` at once (`rescue_readmissible`);
  `RESCUE_MAX_MULT` bounds only ONE call. `k` rescues grow the claim up to `11^k`
  (`chain_claim_bound`), attained (`iterated_rescue_witness`: `1e9 → 1331e9` in 3 calls).
  Every P3/P4/P4-3way bound above is per rescue (with cumulative totals it still holds, but `x`
  is then unbounded relative to `v`): `iterated_senior_harm_witness` (incumbents recover 0.075% of
  their gap), `iterated_bond_wipeout_witness` (a 40e9 bond tranche wiped). Candidate Rust fixes
  (not decided here): a per-impairment-episode cap on cumulative rescue claim growth, a cooldown,
  or a recorded episode ceiling on `C`.

  **P1-6 (documented, flagged for Khubair).** Tag 112 does not halt while
  `senior_draw_outstanding > 0`; `vault_lp_restore_seniors_first` later restores that outstanding
  draw into the POOLED claim, so the rescuer takes a pro-rata part of the incumbents' booked draw
  recovery (`draw_restore_windfall`, witness `draw_restore_windfall_witness`: rescuer par
  `800e6 → 900e6`, incumbents `900e6` instead of `1e9`). L3 (I-RS2) holds at the rescue instant
  only. Options for Khubair: halt tag 112 while a draw is outstanding, or scale/zero it into `C`
  before pricing `dC`, or accept.

  **What we prove instead (Part P).** Rescue is Pareto-nonnegative for incumbents (a) at the
  rescue reading itself (`pareto_at_rescue_reading`, L-RES) and (b) on every further-loss path
  (`pareto_on_further_loss`). It is NOT pathwise Pareto-nonnegative on recovery paths: the exact
  worst-case harm to incumbent seniors is `≤ x*(C-v)/(v+x) + 1` atom (`senior_recovery_harm_bound`,
  `senior_recovery_harm_floor`) and to the junior + bond holders together `≤ dC - x ≤
  x*(C-v)/v ≤ x` (`junior_recovery_harm`, `junior_bond_recovery_harm`, `junior_harm_le`);
  machine-checked witnesses (`senior_harm_witness`, `junior_harm_witness`, `bond_harm_witness`,
  admitted at the Rust-test scale) show all three are strictly positive. Logged as findings
  F-M4-1 / F-M4-2.

  **Reading (review fix 3).** The rescue prices at the BETTER reading (`lp_equity_better`, the
  tag-75 entry-fairness rule); incumbents EXIT (tag 77) at the WORSE reading (`lp_equity_worse`).
  L4/L5 (`rescue_lres_full`, `incumbent_redemption_not_lowered`) are at the rescue reading;
  L4w/L5w (`rescue_lres_worse`, `incumbent_redemption_not_lowered_worse`) prove the same
  no-dilution at EVERY reading with signed equity ≤ the rescue's, in particular the exit reading.

  **Spec-compliant alternative (documented, NOT adopted).** No rescue; recapitalisation only by a
  plain deposit at current NAV into a flat (Toly) vault, which carries no par claim. That removes
  F-M4-2 (for junior AND bond holders); F-M4-1 remains (inherent to any NAV-priced entry,
  `flat_nav_deposit_equivalence`, under the model's absolute-Δ assumption).

  Bond three-way split: M3 `BondMath` Part A (`sen`/`bnd`/`jun`/`split3`) is COPIED verbatim
  (M3 worktree f7d03a1, not imported); the one M3 fact used is re-proved locally (`bnd_add_jun`).

  Insurance units (Gemini P0-2 / P1-4): the GH#654 genesis (`insGenesisDue`) and the reset
  (`insResetNeeded`) are ported; `topup_no_capture` / `genesis_topup_no_capture` are the kernel
  halves of the strengthened D3. F-M4-W1 (V2.2 Rust, logged, dead-unit floor is a follow-up
  decision): W-1's 1e6 genesis minimum bounds only the first top-up — a partial burn leaves
  `U = 1` (`w1_partial_burn_to_dust`), after which any top-up worth less than the whole fund is
  refused (`topup_below_unit_refused`, `w1_dust_admissible_mod`, `w1_dos_witness`).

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

/-! ===========================================================================
    PART P: Pareto bound vs "hold through the loss without the rescue" (THE departure)

    Model (bound vault, lp-equity ≥ 0 branch, no backstop, so the rescue reading is `v = V < C`;
    junior = 0 at the rescue instant). After the rescue the vault's existing inventory moves by
    the SAME absolute amount in both worlds: recovery `Δ` (`V ↦ V + Δ`) or loss `L ≤ v`.
    Senior pool = `min(V, C)` (M1 `split`), junior = `V - min(V, C)`.
    =========================================================================== -/

/-- Incumbent seniors' value WITHOUT the rescue, after recovery `Δ`. -/
def incSen0 (v C Δ : Nat) : Nat := min (v + Δ) C
/-- Junior value WITHOUT the rescue, after recovery `Δ`. -/
def jun0 (v C Δ : Nat) : Nat := (v + Δ) - min (v + Δ) C
/-- Incumbent seniors' (floored, pro-rata) value WITH the rescue, after recovery `Δ`. -/
def incSen1 (v C S x m dC Δ : Nat) : Nat := S * min (v + x + Δ) (C + dC) / (S + m)
/-- Junior value WITH the rescue, after recovery `Δ`. -/
def jun1 (v C x dC Δ : Nat) : Nat := (v + x + Δ) - min (v + x + Δ) (C + dC)
/-- Rescuer's (floored, pro-rata) senior value WITH the rescue. -/
def rescuerVal (v C S x m dC Δ : Nat) : Nat := m * min (v + x + Δ) (C + dC) / (S + m)

/-- Key cross fact: the rescue pool covers incumbents' pre-rescue value `v` per `S` shares. -/
theorem pool_cover (v C S x m dC : Nat) (hS : 0 < S) (hv : v < C) (hm : m * v ≤ x * S)
    (hdC : dC = m * C / S) : v * (S + m) ≤ S * min (v + x) (C + dC) := by
  have h1 := rescue_value_no_dilution v x S m hm
  have h2 := rescue_claim_no_dilution v C S m dC hS hv hdC
  rw [Nat.mul_comm S]
  rcases Nat.le_total (v + x) (C + dC) with h | h
  · rw [Nat.min_eq_left h]; exact h1
  · rw [Nat.min_eq_right h]; exact h2

/-- P1 `pareto_at_rescue_reading` (= L-RES instantiated): with no further move, incumbent seniors
and the junior are both no worse off with the rescue. -/
theorem pareto_at_rescue_reading (v C S x m dC : Nat) (hS : 0 < S) (hv : v < C)
    (hm : m * v ≤ x * S) (hdC : dC = m * C / S) :
    incSen0 v C 0 ≤ incSen1 v C S x m dC 0 ∧ jun0 v C 0 ≤ jun1 v C x dC 0 := by
  unfold incSen0 incSen1 jun0 jun1
  simp only [Nat.add_zero]
  refine ⟨?_, ?_⟩
  · rw [Nat.min_eq_left (Nat.le_of_lt hv), Nat.le_div_iff_mul_le (by omega)]
    exact pool_cover v C S x m dC hS hv hm hdC
  · omega

example : incSen0 62 100 0 ≤ incSen1 62 100 100 31 50 50 0 ∧ jun0 62 100 0 ≤ jun1 62 100 31 50 0 :=
  pareto_at_rescue_reading 62 100 100 31 50 50 (by decide) (by decide) (by decide) (by decide)

/-- P2 `pareto_on_further_loss`: on every further loss `L ≤ v` the incumbents (seniors: floored
pro-rata share; junior: 0 either way) are no worse off with the rescue. No rounding slack. -/
theorem pareto_on_further_loss (v C S x m dC L : Nat) (hS : 0 < S) (hv : v < C)
    (hm : m * v ≤ x * S) (hdC : dC = m * C / S) (hL : L ≤ v) :
    v - L ≤ S * min (v + x - L) (C + dC) / (S + m) ∧
      (v - L) - min (v - L) C ≤ (v + x - L) - min (v + x - L) (C + dC) := by
  refine ⟨?_, by omega⟩
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hw : v + x - L = (v - L) + x := by omega
  rw [hw]
  generalize hW : v - L = w
  have hwv : w ≤ v := by omega
  have h2 := rescue_claim_no_dilution v C S m dC hS hv hdC
  have h3 : w * (S + m) ≤ v * (S + m) := Nat.mul_le_mul_right _ hwv
  have h4 : m * w ≤ m * v := Nat.mul_le_mul_left _ hwv
  have h1 : w * (S + m) ≤ (w + x) * S := by
    apply rescue_value_no_dilution; exact Nat.le_trans h4 hm
  rw [Nat.mul_comm S]
  rcases Nat.le_total (w + x) (C + dC) with h | h
  · rw [Nat.min_eq_left h]; exact h1
  · rw [Nat.min_eq_right h]; omega

example : 62 - 20 ≤ 100 * min (62 + 31 - 20) (100 + 50) / (100 + 50) ∧
    (62 - 20) - min (62 - 20) 100 ≤ (62 + 31 - 20) - min (62 + 31 - 20) (100 + 50) :=
  pareto_on_further_loss 62 100 100 31 50 50 20 (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Core polynomial inequality behind P3 (uncapped case). With `J = v + δ`:
`(v+x)(S+m)(v+δ) ≤ (v+x)S(v+x+δ) + (S+m)xδ` whenever `m*v ≤ x*S`. -/
theorem p3_core (v x S m δ : Nat) (hm : m * v ≤ x * S) :
    (v + x) * (S + m) * (v + δ) ≤ (v + x) * S * (v + x + δ) + (S + m) * x * δ := by
  have h1 : (v + x) * (m * v) ≤ (v + x) * (x * S) := Nat.mul_le_mul_left _ hm
  have h2 : δ * (m * v) ≤ δ * (x * S) := Nat.mul_le_mul_left _ hm
  grind

/-- P3 (FINDING F-M4-1) `senior_recovery_harm_bound`, cross-multiplied frozen form:
`(v+x)(S+m)·incSen0 ≤ (v+x)·S·min(v+x+Δ, C+dC) + (S+m)·x·(C-v) + (v+x)(S+m)`, i.e. incumbent
seniors lose at most the fraction `x/(v+x)` of their impairment gap `C - v`, plus 1 atom. -/
theorem senior_recovery_harm_bound (v C S x m dC Δ : Nat) (hS : 0 < S) (_hv0 : 0 < v)
    (hv : v < C) (hm : m * v ≤ x * S) (hdC : dC = m * C / S) :
    (v + x) * (S + m) * incSen0 v C Δ ≤
      (v + x) * S * min (v + x + Δ) (C + dC) + (S + m) * x * (C - v) + (v + x) * (S + m) := by
  unfold incSen0
  rcases Nat.le_total (v + x + Δ) (C + dC) with hcap | hcap
  · -- cap does not bind: J = min(v+Δ, C) = v + δ, δ ≤ Δ, δ ≤ C - v
    rw [Nat.min_eq_left hcap]
    obtain ⟨δ, hδ1, hδ2, hJ⟩ : ∃ δ, δ ≤ Δ ∧ δ ≤ C - v ∧ min (v + Δ) C = v + δ :=
      ⟨min Δ (C - v), by omega, by omega, by omega⟩
    rw [hJ]
    have hc := p3_core v x S m δ hm
    have e1 : (v + x) * S * (v + x + δ) ≤ (v + x) * S * (v + x + Δ) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : (S + m) * x * δ ≤ (S + m) * x * (C - v) := Nat.mul_le_mul_left _ hδ2
    omega
  · -- cap binds: incSen0 ≤ C and C(S+m) ≤ S(C+dC) + (S+m)
    rw [Nat.min_eq_right hcap]
    have ⟨_, hpar⟩ := par_per_share_not_raised C S m dC hS hdC
    have hJ : min (v + Δ) C ≤ C := Nat.min_le_right _ _
    have e1 : (v + x) * (S + m) * min (v + Δ) C ≤ (v + x) * (S + m) * C :=
      Nat.mul_le_mul_left _ hJ
    have e2 : (v + x) * (C * (S + m)) ≤ (v + x) * ((C + dC) * S + (S + m)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e3 : (v + x) * (S + m) * C = (v + x) * (C * (S + m)) := by
      rw [Nat.mul_assoc, Nat.mul_comm (S + m) C]
    have e4 : (v + x) * ((C + dC) * S + (S + m)) = (v + x) * S * (C + dC) + (v + x) * (S + m) := by
      rw [Nat.mul_add, Nat.mul_comm (C + dC) S, ← Nat.mul_assoc]
    omega

example : (62 + 31) * (100 + 50) * incSen0 62 100 38 ≤
    (62 + 31) * 100 * min (62 + 31 + 38) (100 + 50) + (100 + 50) * 31 * (100 - 62) +
      (62 + 31) * (100 + 50) :=
  senior_recovery_harm_bound 62 100 100 31 50 50 38 (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- P3' (STRENGTHENING, floored form of F-M4-1): `incSen0 ≤ incSen1 + floor(x(C-v)/(v+x)) + 1`. -/
theorem senior_recovery_harm_floor (v C S x m dC Δ : Nat) (hS : 0 < S) (hv0 : 0 < v)
    (hv : v < C) (hm : m * v ≤ x * S) (hdC : dC = m * C / S) :
    incSen0 v C Δ ≤ incSen1 v C S x m dC Δ + x * (C - v) / (v + x) + 1 := by
  unfold incSen1
  have hSm : 0 < S + m := by omega
  have hvx : 0 < v + x := by omega
  generalize hM : min (v + x + Δ) (C + dC) = M
  generalize hA : S * M / (S + m) = A
  generalize hB : x * (C - v) / (v + x) = B
  have hAf : S * M < A * (S + m) + (S + m) := by rw [← hA]; exact lt_floor_succ_mul _ _ hSm
  have hBf : x * (C - v) < B * (v + x) + (v + x) := by rw [← hB]; exact lt_floor_succ_mul _ _ hvx
  rcases Nat.le_total (v + x + Δ) (C + dC) with hcap | hcap
  · -- uncapped: (v+x)(S+m) I0 ≤ (v+x) S M + (S+m) x (C-v)  (no +1 needed)
    have hM' : M = v + x + Δ := by rw [← hM]; exact Nat.min_eq_left hcap
    obtain ⟨δ, hδ1, hδ2, hJ⟩ : ∃ δ, δ ≤ Δ ∧ δ ≤ C - v ∧ incSen0 v C Δ = v + δ :=
      ⟨min Δ (C - v), by omega, by omega, by unfold incSen0; omega⟩
    rw [hJ]
    have hc := p3_core v x S m δ hm
    have e1 : (v + x) * S * (v + x + δ) ≤ (v + x) * S * M :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : (S + m) * x * δ ≤ (S + m) * x * (C - v) := Nat.mul_le_mul_left _ hδ2
    -- (v+x)(S+m)(v+δ) < (v+x)(S+m)(A+B+2)
    have e3 : (v + x) * (S * M) ≤ (v + x) * (A * (S + m) + (S + m)) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hAf)
    have e4 : (S + m) * (x * (C - v)) < (S + m) * (B * (v + x) + (v + x)) :=
      Nat.mul_lt_mul_of_pos_left hBf hSm
    have key : (v + x) * (S + m) * (v + δ) < (v + x) * (S + m) * (A + B + 2) := by
      have r1 : (v + x) * S * M = (v + x) * (S * M) := Nat.mul_assoc _ _ _
      have r2 : (S + m) * x * (C - v) = (S + m) * (x * (C - v)) := Nat.mul_assoc _ _ _
      have r3 : (v + x) * (S + m) * (A + B + 2) =
          (v + x) * (A * (S + m) + (S + m)) + (S + m) * (B * (v + x) + (v + x)) := by grind
      omega
    have := Nat.lt_of_mul_lt_mul_left key
    omega
  · -- capped: A + 1 ≥ C ≥ incSen0
    have hM' : M = C + dC := by rw [← hM]; exact Nat.min_eq_right hcap
    have ⟨_, hpar⟩ := par_per_share_not_raised C S m dC hS hdC
    have hJ : incSen0 v C Δ ≤ C := by unfold incSen0; exact Nat.min_le_right _ _
    have hAC : C ≤ A + 1 := by
      rw [hM'] at hAf
      have h5 : C * (S + m) < (A + 2) * (S + m) := by
        have : (A + 2) * (S + m) = A * (S + m) + (S + m) + (S + m) := by grind
        rw [Nat.mul_comm S (C + dC)] at hAf
        omega
      have := Nat.lt_of_mul_lt_mul_right h5
      omega
    omega

example : incSen0 62 100 38 ≤ incSen1 62 100 100 31 50 50 38 + 31 * (100 - 62) / (62 + 31) + 1 :=
  senior_recovery_harm_floor 62 100 100 31 50 50 38 (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- P3w `senior_harm_witness` (F-M4-1 is REAL, machine-checked): small scale
`S=C=100, v=62, x=31, m=50, dC=50, Δ=38` (recovery to par): incumbents 100 without the rescue,
87 with it. -/
theorem senior_harm_witness_small :
    incSen0 62 100 38 = 100 ∧ incSen1 62 100 100 31 50 50 38 = 87 := by decide

/-- P3w at the ADMITTED Rust-test scale (`rescue_rules`): incumbents `1e9 → 873_333_333`. -/
theorem senior_harm_witness :
    ∃ v C S x m dC Δ, rescueAdmitted x v C S = .ok () ∧ rescueShares x S v = some m ∧
      dC = m * C / S ∧ incSen1 v C S x m dC Δ < incSen0 v C Δ :=
  ⟨620_000_000, 1_000_000_000, 1_000_000_000, 310_000_000, 500_000_000, 500_000_000, 380_000_000,
    rust_test_admitted, by unfold rescueShares; simp, by decide,
    by unfold incSen1 incSen0; decide⟩

theorem senior_harm_witness_values :
    incSen0 620_000_000 1_000_000_000 380_000_000 = 1_000_000_000 ∧
      incSen1 620_000_000 1_000_000_000 1_000_000_000 310_000_000 500_000_000 500_000_000
        380_000_000 = 873_333_333 := by
  unfold incSen0 incSen1; decide

/-- P4 (FINDING F-M4-2) `junior_recovery_harm`: the junior loses at most `dC - x` on any
recovery, and exactly that (`jun1 + dC = jun0 + x`) on a full recovery. -/
theorem junior_recovery_harm (v C x dC Δ : Nat) :
    jun0 v C Δ ≤ jun1 v C x dC Δ + (dC - x) ∧
      (C ≤ v + Δ → C + dC ≤ v + x + Δ → jun1 v C x dC Δ + dC = jun0 v C Δ + x) := by
  unfold jun0 jun1; omega

example : jun0 62 100 88 ≤ jun1 62 100 31 50 88 + (50 - 31) ∧
    (100 ≤ 62 + 88 → 100 + 50 ≤ 62 + 31 + 88 → jun1 62 100 31 50 88 + 50 = jun0 62 100 88 + 31) :=
  junior_recovery_harm 62 100 31 50 88

/-- P4 with L7: the junior's harm `dC - x` is at most `x*(C-v)/v` (cross-multiplied) and `≤ x`. -/
theorem junior_harm_le (x v C S m dC : Nat) (hS : 0 < S) (_hv : v < C)
    (hfloor : C * RESCUE_NAV_FLOOR_BPS ≤ v * BPS) (hm : m * v ≤ x * S) (hdC : dC = m * C / S) :
    (dC - x) * v ≤ x * (C - v) ∧ dC - x ≤ x := by
  have ⟨h1, h2⟩ := claim_growth_bound x v C S m dC hS hfloor hm hdC
  refine ⟨?_, by omega⟩
  rw [Nat.sub_mul, Nat.mul_sub]; omega

example : (50 - 31) * 62 ≤ 31 * (100 - 62) ∧ 50 - 31 ≤ 31 :=
  junior_harm_le 31 62 100 100 50 50 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- P4w `junior_harm_witness` small scale: `Δ = 88`: junior 50 without, 31 with (harm 19 = dC-x). -/
theorem junior_harm_witness_small : jun0 62 100 88 = 50 ∧ jun1 62 100 31 50 88 = 31 := by decide

/-- P4w at the ADMITTED Rust-test scale: junior `500e6 → 310e6`. -/
theorem junior_harm_witness :
    ∃ v C S x m dC Δ, rescueAdmitted x v C S = .ok () ∧ rescueShares x S v = some m ∧
      dC = m * C / S ∧ jun1 v C x dC Δ < jun0 v C Δ :=
  ⟨620_000_000, 1_000_000_000, 1_000_000_000, 310_000_000, 500_000_000, 500_000_000, 880_000_000,
    rust_test_admitted, by unfold rescueShares; simp, by decide, by unfold jun1 jun0; decide⟩

theorem junior_harm_witness_values :
    jun0 620_000_000 1_000_000_000 880_000_000 = 500_000_000 ∧
      jun1 620_000_000 1_000_000_000 310_000_000 500_000_000 880_000_000 = 310_000_000 := by
  unfold jun0 jun1; decide

/-! ### P4-3way (review fix 1): with a bond tranche the F-M4-2 transfer is paid by the junior,
then by the bond holders. The three-way split is M3 `BondMath` Part A, COPIED here verbatim
(definitions `sen`/`bnd`/`jun`/`split3`, M3 `wt-m3-bonds` f7d03a1) and the one M3 fact used
(`two_way_reductions` (b)) re-proved locally as `bnd_add_jun`; M3's worktree is not imported. -/

/-- M3 senior layer `min V Cs`. -/
def sen (V Cs : Nat) : Nat := min V Cs
/-- M3 bond layer `min (V − senior) K`. -/
def bnd (V Cs K : Nat) : Nat := min (V - sen V Cs) K
/-- M3 junior residual `V − senior − bond`. -/
def jun (V Cs K : Nat) : Nat := V - sen V Cs - bnd V Cs K
/-- M3 `split3` = Rust `tranche_split3`: `(senior, bond, junior)`; recovery order seniors →
bonds (up to `K`) → junior. -/
def split3 (V Cs K : Nat) : Nat × Nat × Nat := (sen V Cs, bnd V Cs K, jun V Cs K)

/-- Local copy of M3 `two_way_reductions` (b): bonds + junior = the two-way junior. -/
theorem bnd_add_jun (V Cs K : Nat) : bnd V Cs K + jun V Cs K = V - min V Cs := by
  simp only [jun, bnd, sen]; omega

example : bnd 150 100 20 + jun 150 100 20 = 150 - min 150 100 := bnd_add_jun 150 100 20

/-- **P4-3way (FINDING F-M4-2 with bonds) `junior_bond_recovery_harm`**: with
`(_, b0, j0) = split3 (v+Δ) C K` (no rescue) and `(_, b1, j1) = split3 (v+x+Δ) (C+dC) K`
(rescue), (a) bonds + junior together lose at most `dC − x`; (b) bonds are hit only once the
junior's recovery is exhausted (`b1 < b0 → j1 = 0`). STRENGTHENING: (c) the combined layer-wise
harm `(b0 − b1) + (j0 − j1) ≤ dC − x`, and (d) the bond harm alone `b0 − b1 ≤ dC − x`. -/
theorem junior_bond_recovery_harm (v C K x dC Δ : Nat) :
    (split3 (v + Δ) C K).2.1 + (split3 (v + Δ) C K).2.2 ≤
        (split3 (v + x + Δ) (C + dC) K).2.1 + (split3 (v + x + Δ) (C + dC) K).2.2 + (dC - x) ∧
      ((split3 (v + x + Δ) (C + dC) K).2.1 < (split3 (v + Δ) C K).2.1 →
        (split3 (v + x + Δ) (C + dC) K).2.2 = 0) ∧
      ((split3 (v + Δ) C K).2.1 - (split3 (v + x + Δ) (C + dC) K).2.1) +
          ((split3 (v + Δ) C K).2.2 - (split3 (v + x + Δ) (C + dC) K).2.2) ≤ dC - x ∧
      (split3 (v + Δ) C K).2.1 - (split3 (v + x + Δ) (C + dC) K).2.1 ≤ dC - x := by
  simp only [split3, jun, bnd, sen]; omega

example : (split3 (62 + 88) 100 20).2.1 + (split3 (62 + 88) 100 20).2.2 ≤
      (split3 (62 + 31 + 88) (100 + 50) 20).2.1 + (split3 (62 + 31 + 88) (100 + 50) 20).2.2 +
        (50 - 31) :=
  (junior_bond_recovery_harm 62 100 20 31 50 88).1

/-- P4-3way reduces to P4 when there are no bonds (`K = 0`): bonds 0, junior = `jun0`/`jun1`. -/
theorem p4_3way_no_bonds (v C x dC Δ : Nat) :
    split3 (v + Δ) C 0 = (incSen0 v C Δ, 0, jun0 v C Δ) ∧
      split3 (v + x + Δ) (C + dC) 0 = (min (v + x + Δ) (C + dC), 0, jun1 v C x dC Δ) := by
  simp [split3, jun, bnd, sen, incSen0, jun0, jun1]

example : split3 (62 + 88) 100 0 = (incSen0 62 100 88, 0, jun0 62 100 88) :=
  (p4_3way_no_bonds 62 100 31 50 88).1

/-- P4-3w `bond_harm_witness` (ADMITTED, Rust-test scale, bond tranche `K = 500e6`): on a
recovery `Δ = 880e6` the BOND holders lose `190e6 = dC − x` (bonds `500e6 → 310e6`, junior 0 in
both worlds): with bonds, F-M4-2 is paid by bond holders once the junior is exhausted. -/
theorem bond_harm_witness :
    ∃ v C S K x m dC Δ, rescueAdmitted x v C S = .ok () ∧ rescueShares x S v = some m ∧
      dC = m * C / S ∧ 0 < K ∧
      (split3 (v + x + Δ) (C + dC) K).2.1 < (split3 (v + Δ) C K).2.1 :=
  ⟨620_000_000, 1_000_000_000, 1_000_000_000, 500_000_000, 310_000_000, 500_000_000,
    500_000_000, 880_000_000, rust_test_admitted, by unfold rescueShares; simp, by decide,
    by decide, by simp only [split3, bnd, sen]; decide⟩

theorem bond_harm_witness_values :
    split3 (620_000_000 + 880_000_000) 1_000_000_000 500_000_000 =
        (1_000_000_000, 500_000_000, 0) ∧
      split3 (620_000_000 + 310_000_000 + 880_000_000) (1_000_000_000 + 500_000_000) 500_000_000 =
        (1_500_000_000, 310_000_000, 0) := by
  simp only [split3, jun, bnd, sen]; decide

/-- Two floors of a split numerator: `a/n + b/n ≤ (a+b)/n ≤ a/n + b/n + 1`. -/
theorem floor_add_split (a b n : Nat) (hn : 0 < n) :
    a / n + b / n ≤ (a + b) / n ∧ (a + b) / n ≤ a / n + b / n + 1 := by
  have ha := Nat.div_add_mod a n
  have hb := Nat.div_add_mod b n
  have hra := Nat.mod_lt a hn
  have hrb := Nat.mod_lt b hn
  constructor
  · rw [Nat.le_div_iff_mul_le hn, Nat.add_mul, Nat.mul_comm (a / n), Nat.mul_comm (b / n)]; omega
  · have : (a + b) < (a / n + b / n + 1 + 1) * n := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / n),
        Nat.mul_comm (b / n)]; omega
    have := (Nat.div_lt_iff_lt_mul hn).mpr this
    omega

/-- P5 `rescuer_gain_is_junior_loss`: on a full recovery nothing is created; at most 1 atom of
floor dust stays in the pool; the rescuer holds at most `dC` of par, incumbents at most `C`. -/
theorem rescuer_gain_is_junior_loss (v C S x m dC Δ : Nat) (hS : 0 < S) (hdC : dC = m * C / S)
    (hfull : C + dC ≤ v + x + Δ) :
    rescuerVal v C S x m dC Δ ≤ dC ∧ incSen1 v C S x m dC Δ ≤ C ∧
      incSen1 v C S x m dC Δ + rescuerVal v C S x m dC Δ + jun1 v C x dC Δ ≤ v + x + Δ ∧
      v + x + Δ ≤ incSen1 v C S x m dC Δ + rescuerVal v C S x m dC Δ + jun1 v C x dC Δ + 1 := by
  unfold rescuerVal incSen1 jun1
  rw [Nat.min_eq_right hfull]
  have hSm : 0 < S + m := by omega
  have ⟨hpar1, _⟩ := par_per_share_not_raised C S m dC hS hdC
  have hfl := lt_floor_succ_mul (m * C) S hS
  rw [← hdC] at hfl
  have hsum : S * (C + dC) + m * (C + dC) = (C + dC) * (S + m) := by
    rw [← Nat.add_mul, Nat.mul_comm]
  have ⟨f1, f2⟩ := floor_add_split (S * (C + dC)) (m * (C + dC)) (S + m) hSm
  rw [hsum, Nat.mul_div_cancel _ hSm] at f1 f2
  refine ⟨?_, ?_, by omega, by omega⟩
  · -- m(C+dC) < (dC+1)(S+m)
    have : m * (C + dC) < (dC + 1) * (S + m) := by
      have e : (dC + 1) * (S + m) = dC * S + S + dC * m + m := by grind
      rw [e, Nat.mul_add, Nat.mul_comm m dC]; omega
    have := (Nat.div_lt_iff_lt_mul hSm).mpr this
    omega
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (S + m) C, Nat.mul_comm S (C + dC)]; exact hpar1

example : rescuerVal 62 100 100 31 50 50 88 ≤ 50 ∧ incSen1 62 100 100 31 50 50 88 ≤ 100 ∧
    incSen1 62 100 100 31 50 50 88 + rescuerVal 62 100 100 31 50 50 88 + jun1 62 100 31 50 88 ≤
      62 + 31 + 88 ∧
    62 + 31 + 88 ≤ incSen1 62 100 100 31 50 50 88 + rescuerVal 62 100 100 31 50 50 88 +
      jun1 62 100 31 50 88 + 1 :=
  rescuer_gain_is_junior_loss 62 100 100 31 50 50 88 (by decide) (by decide) (by decide)

/-- Incumbents' value after a Toly-style plain deposit of `x` (same `m` shares) into a FLAT pool
worth `pool` (no par, no claim, no cap). -/
def flatIncumbent (S m pool : Nat) : Nat := S * pool / (S + m)

/-- P6 `flat_nav_deposit_equivalence`: when the cap does not bind, the rescue gives incumbents
exactly what a plain NAV deposit into a flat pool would. Hence F-M4-1 is NOT specific to the
departure; F-M4-2 IS (it comes only from `dC`). -/
theorem flat_nav_deposit_equivalence (v C S x m dC Δ : Nat) (hcap : v + x + Δ ≤ C + dC) :
    incSen1 v C S x m dC Δ = flatIncumbent S m (v + x + Δ) := by
  unfold incSen1 flatIncumbent; rw [Nat.min_eq_left hcap]

example : incSen1 62 100 100 31 50 50 38 = flatIncumbent 100 50 (62 + 31 + 38) :=
  flat_nav_deposit_equivalence 62 100 100 31 50 50 38 (by decide)

/-- P7 `nonbound_entry_reading_dilution` (non-bound vaults, RM4): priced at the EXIT reading
`v < par`, the rescue dilutes the ENTRY reading by at most `m*(par - v)`. -/
theorem nonbound_entry_reading_dilution (par v S x m : Nat) (hv : v ≤ par) (hm : m * v ≤ x * S) :
    par * (S + m) ≤ (par + x) * S + m * (par - v) := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_sub, Nat.mul_comm par S, Nat.mul_comm m par]
  have : m * v ≤ par * m := by rw [Nat.mul_comm par m]; exact Nat.mul_le_mul_left _ hv
  omega

example : 100 * (100 + 50) ≤ (100 + 31) * 100 + 50 * (100 - 62) :=
  nonbound_entry_reading_dilution 100 62 100 31 50 (by decide) (by decide)

/-- P7w: the entry-reading per-share value does fall (1.00 → 0.873). -/
theorem nonbound_entry_dilution_witness : (100 + 31) * 100 < 100 * (100 + 50) := by decide

/-! ===========================================================================
    PART U: insurance units (item 6): mint/burn no-dilution, entitlement
    =========================================================================== -/

/-- `ins_units_for_topup x U I_mint`: `floor(x*U/I_mint)`, genesis 1:1. -/
def unitsForTopup (x U Imint : Nat) : Option Nat :=
  if U = 0 then some x else if Imint = 0 then none else some (x * U / Imint)

/-- `ins_units_to_burn a U I_free`: `ceil(a*U/I_free)` (Rust `mul_div_ceil`). -/
def unitsToBurn (a U Ifree : Nat) : Option Nat :=
  if U = 0 ∨ Ifree = 0 ∨ Ifree < a then none
  else match mulDivCeil a U Ifree with
    | none => none
    | some b => if U < b then none else some b

/-- `ins_units_value u U I`: `floor(u*I/U)`, 0 when `U = 0`. -/
def unitsValue (u U I : Nat) : Option Nat :=
  if U = 0 then some 0 else if U < u then none else some (u * I / U)

/-- `ins_mint_admissible` (W-1). -/
def mintAdmissible (x minted U Imint : Nat) : Bool :=
  if x = 0 then true
  else if minted = 0 then false
  else if U = 0 then decide (INS_UNITS_GENESIS_MIN_ATOMS ≤ x)
  else decide (x - minted * Imint / U ≤ x / BPS + 1)

/-- `ins_burn_admissible` (R-2). -/
def burnAdmissible (a burned U Ifree cls : Nat) : Bool :=
  if a = 0 ∨ burned = cls then true
  else if U = 0 then false
  else decide (burned * Ifree / U - a ≤ a / BPS + 1)

/-- U1 `topup_no_dilution` (`ins_mint_no_dilution`, Kani `kani_s3_units_mint_burn_no_dilution`). -/
theorem topup_no_dilution (x U Imint minted : Nat) (_hU : 0 < U) (_hI : 0 < Imint)
    (hmint : minted = x * U / Imint) : Imint * (U + minted) ≤ (Imint + x) * U := by
  have h := floor_mul_le (x * U) Imint
  rw [← hmint] at h
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm Imint minted]; omega

example : 200 * (100 + 31 * 100 / 200) ≤ (200 + 31) * 100 :=
  topup_no_dilution 31 100 200 _ (by decide) (by decide) rfl

/-- U2 genesis / reset. -/
theorem topup_genesis (x I : Nat) : unitsForTopup x 0 I = some x := by simp [unitsForTopup]
theorem topup_reset_needed (x U : Nat) (hU : 0 < U) : unitsForTopup x U 0 = none := by
  simp [unitsForTopup, Nat.pos_iff_ne_zero.mp hU]
example : unitsForTopup 5 3 0 = none := topup_reset_needed 5 3 (by decide)

/-- Unfolding the burn on its `some` path. -/
theorem unitsToBurn_spec (a U Ifree b : Nat) (h : unitsToBurn a U Ifree = some b) :
    0 < U ∧ 0 < Ifree ∧ a ≤ Ifree ∧ b ≤ U ∧ a * U ≤ b * Ifree ∧ b * Ifree < a * U + Ifree := by
  unfold unitsToBurn at h
  by_cases h0 : U = 0 ∨ Ifree = 0 ∨ Ifree < a
  · simp [h0] at h
  · simp only [h0, ite_false] at h
    split at h
    · cases h
    · rename_i c hc
      by_cases hb : U < c
      · simp [hb] at h
      · simp only [hb, ite_false, Option.some.injEq] at h
        subst h
        have := mulDivCeil_spec a U Ifree c hc
        omega

/-- U3 `burn_no_dilution` (`ins_burn_no_dilution`). -/
theorem burn_no_dilution (a U Ifree b : Nat) (h : unitsToBurn a U Ifree = some b) :
    Ifree * (U - b) ≤ (Ifree - a) * U ∧ a ≤ Ifree ∧ b ≤ U := by
  have ⟨_, _, ha, hb, hab, _⟩ := unitsToBurn_spec a U Ifree b h
  refine ⟨?_, ha, hb⟩
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm Ifree b]; omega

example : 10 * (100 - 30) ≤ (10 - 3) * 100 ∧ 3 ≤ 10 ∧ 30 ≤ 100 :=
  burn_no_dilution 3 100 10 30 (by decide)

/-- U4 `burn_backed`: a withdrawer never takes more than its burned units are worth. -/
theorem burn_backed (a U Ifree b : Nat) (h : unitsToBurn a U Ifree = some b) :
    a * U ≤ b * Ifree := (unitsToBurn_spec a U Ifree b h).2.2.2.2.1

example : 3 * 100 ≤ 30 * 10 := burn_backed 3 100 10 30 (by decide)

/-- U5 `burn_cap_branch_dead` (RM6): the Rust `b > U` arm cannot fire. -/
theorem burn_cap_branch_dead (a U Ifree c : Nat) (_hI : 0 < Ifree) (ha : a ≤ Ifree)
    (hc : mulDivCeil a U Ifree = some c) : c ≤ U := by
  have ⟨_, _, h2⟩ := mulDivCeil_spec a U Ifree c hc
  have h3 : a * U ≤ Ifree * U := Nat.mul_le_mul_right U ha
  have h4 : c * Ifree < (U + 1) * Ifree := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm U Ifree]; omega
  have := Nat.lt_of_mul_lt_mul_right h4
  omega

example : 30 ≤ 100 := burn_cap_branch_dead 3 100 10 30 (by decide) (by decide) (by decide)

/-- U6 `burn_some_iff`. -/
theorem burn_some_iff (a U Ifree : Nat) :
    unitsToBurn a U Ifree ≠ none ↔ 0 < U ∧ 0 < Ifree ∧ a ≤ Ifree := by
  constructor
  · intro h
    match hb : unitsToBurn a U Ifree with
    | none => exact absurd hb h
    | some b => have := unitsToBurn_spec a U Ifree b hb; omega
  · intro ⟨hU, hI, ha⟩
    obtain ⟨c, hc⟩ := mulDivCeil_some a U Ifree hI
    have hcU := burn_cap_branch_dead a U Ifree c hI ha hc
    unfold unitsToBurn
    have h0 : ¬ (U = 0 ∨ Ifree = 0 ∨ Ifree < a) := by omega
    simp only [h0, ite_false, hc]
    simp [Nat.not_lt.mpr hcU]

example : unitsToBurn 3 100 10 ≠ none := (burn_some_iff 3 100 10).mpr (by decide)

/-- Sequential burns: `(U, I)` updated by each admitted burn; `none` if any is refused. Returns
`(U', I', paid)`. -/
def burnFold : Nat → Nat → List Nat → Option (Nat × Nat × Nat)
  | U, I, [] => some (U, I, 0)
  | U, I, a :: as =>
    match unitsToBurn a U I with
    | none => none
    | some b =>
      match burnFold (U - b) (I - a) as with
      | none => none
      | some (U', I', p) => some (U', I', a + p)

/-- U7 `sequential_withdrawals_solvent`: any list of admitted sequential burns pays exactly
`I - I'` (so in total ≤ the initial fund), never burns more units than exist, and the per-unit
value of the remaining units never falls: `I * U' ≤ I' * U`. -/
theorem sequential_withdrawals_solvent (as : List Nat) :
    ∀ U I U' I' p, burnFold U I as = some (U', I', p) →
      p + I' = I ∧ U' ≤ U ∧ I * U' ≤ I' * U := by
  induction as with
  | nil => intro U I U' I' p h; simp [burnFold] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | cons a as ih =>
    intro U I U' I' p h
    simp only [burnFold] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i U2 I2 p2 hf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ⟨hU, hI, ha, hbU, hab, _⟩ := unitsToBurn_spec a U I b hb
        have ⟨hnd, _, _⟩ := burn_no_dilution a U I b hb
        have ⟨e1, e2, e3⟩ := ih (U - b) (I - a) U2 I2 p2 hf
        refine ⟨by omega, by omega, ?_⟩
        -- I*U2 ≤ I2*U  from  (I-a)*U2 ≤ I2*(U-b)  and  I*(U-b) ≤ (I-a)*U
        by_cases hUb : U - b = 0
        · -- then U2 = 0
          have : U2 = 0 := by omega
          subst this; simp
        · have hpos : 0 < U - b := Nat.pos_of_ne_zero hUb
          have f1 : I * U2 * (U - b) ≤ I2 * U * (U - b) := by
            calc I * U2 * (U - b) = I * (U - b) * U2 := by
                  rw [Nat.mul_assoc, Nat.mul_comm U2, ← Nat.mul_assoc]
              _ ≤ (I - a) * U * U2 := Nat.mul_le_mul_right _ hnd
              _ = (I - a) * U2 * U := by
                  rw [Nat.mul_assoc, Nat.mul_comm U U2, ← Nat.mul_assoc]
              _ ≤ I2 * (U - b) * U := Nat.mul_le_mul_right _ e3
              _ = I2 * U * (U - b) := by
                  rw [Nat.mul_assoc, Nat.mul_comm (U - b) U, ← Nat.mul_assoc]
          exact Nat.le_of_mul_le_mul_right f1 hpos

example : ∃ r, burnFold 100 10 [3, 2] = some r := ⟨_, rfl⟩
example (U' I' p : Nat) (h : burnFold 100 10 [3, 2] = some (U', I', p)) :
    p + I' = 10 ∧ U' ≤ 100 ∧ 10 * U' ≤ I' * 100 :=
  sequential_withdrawals_solvent [3, 2] 100 10 U' I' p h

/-- U8 `mint_admissible_loss_bound` (W-1): an admitted top-up mints something and loses at most
1 bp + 1 atom to rounding. -/
theorem mint_admissible_loss_bound (x minted U I : Nat) (hU : 0 < U)
    (h : mintAdmissible x minted U I = true) (hx : 0 < x) :
    0 < minted ∧ x ≤ minted * I / U + x / BPS + 1 := by
  unfold mintAdmissible at h
  have hx0 : x ≠ 0 := by omega
  have hU0 : U ≠ 0 := by omega
  by_cases hm : minted = 0
  · simp [hx0, hm] at h
  · simp only [hx0, hm, hU0, ite_false, decide_eq_true_eq] at h
    omega

example : 0 < 31 ∧ 31 ≤ 31 * 200 / 200 + 31 / BPS + 1 :=
  mint_admissible_loss_bound 31 31 200 200 (by decide) (by decide) (by decide)

/-- U8 genesis arm. -/
theorem mint_admissible_genesis (x minted I : Nat) :
    mintAdmissible x minted 0 I = true ↔ x = 0 ∨ (0 < minted ∧ INS_UNITS_GENESIS_MIN_ATOMS ≤ x) := by
  unfold mintAdmissible
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hm : minted = 0
    · simp [hx, hm]
    · simp [hx, hm]; omega

example : mintAdmissible 1_000_000 1_000_000 0 0 = true :=
  (mint_admissible_genesis _ _ _).mpr (Or.inr ⟨by decide, by decide⟩)

/-- U9 `burn_admissible_overpay_bound` (R-2): a partial-class burn overpays at most 1 bp + 1. -/
theorem burn_admissible_overpay_bound (a b U I cls : Nat)
    (h : burnAdmissible a b U I cls = true) (ha : 0 < a) (hcls : b ≠ cls) (hU : 0 < U) :
    b * I / U ≤ a + a / BPS + 1 := by
  unfold burnAdmissible at h
  have h0 : ¬ (a = 0 ∨ b = cls) := by omega
  have hU0 : U ≠ 0 := by omega
  simp only [h0, hU0, ite_false, decide_eq_true_eq] at h
  omega

example : 30 * 10 / 100 ≤ 3 + 3 / BPS + 1 :=
  burn_admissible_overpay_bound 3 30 100 10 50 (by decide) (by decide) (by decide) (by decide)

/-- U10 `units_value_le_fund` (single holding). -/
theorem units_value_le_fund (u U I w : Nat) (h : unitsValue u U I = some w) : w ≤ I := by
  unfold unitsValue at h
  by_cases hU : U = 0
  · simp [hU] at h; omega
  · by_cases hu : U < u
    · simp [hU, hu] at h
    · simp only [hU, hu, ite_false, Option.some.injEq] at h
      subst h
      have hu' : u * I ≤ U * I := Nat.mul_le_mul_right I (by omega)
      exact Nat.div_le_of_le_mul hu'

example : 3 ≤ 10 := units_value_le_fund 30 100 10 3 (by decide)

/-- Sum of floored values over a list of holdings. -/
def sumFloor (U I : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => u * I / U + sumFloor U I us

theorem sumFloor_mul_le (U I : Nat) (us : List Nat) : sumFloor U I us * U ≤ us.sum * I := by
  induction us with
  | nil => simp [sumFloor]
  | cons u us ih =>
    simp only [sumFloor, List.sum_cons, Nat.add_mul]
    have := floor_mul_le (u * I) U
    omega

/-- U10 (partition): the values of any holdings summing to `U` total at most `I` (no unit
holder can be paid out of another's entitlement). -/
theorem units_value_partition_le (U I : Nat) (us : List Nat) (hU : 0 < U) (hsum : us.sum = U) :
    sumFloor U I us ≤ I := by
  have h := sumFloor_mul_le U I us
  rw [hsum, Nat.mul_comm U I] at h
  exact Nat.le_of_mul_le_mul_right h hU

example : sumFloor 100 10 [30, 70] ≤ 10 :=
  units_value_partition_le 100 10 [30, 70] (by decide) (by decide)

/-! ===========================================================================
    PART B: backstop netting (the G9 receivable is senior to the rescue)
    =========================================================================== -/

/-- `vault_value_net_of_backstop` (saturating). -/
def netOfBackstop (V b : Nat) : Nat := V - b

/-- `vault_lp_senior_pricing_claim c d jsur = c - (d - jsur)` (saturating). -/
def pricingClaim (c d jsur : Nat) : Nat := c - (d - jsur)

/-- `rescue_bound_readings c nav lp_equity_better backstop`; the signed `i128` equity is
`(neg, e)`: `+e` when `neg = false`, `-e` when `neg = true`. Returns `(uncapped V, v)`. -/
def boundReadings (c nav e : Nat) (neg : Bool) (b : Nat) : Nat × Nat :=
  if !neg then
    let vr := netOfBackstop (nav + e) b
    (vr, min vr c)
  else
    let cp := pricingClaim c e (nav - c)
    let vr := netOfBackstop (nav - e) b
    (vr, min vr cp)

/-- `backstop_recovery_split`. -/
def backstopRecoverySplit (r o : Nat) : Nat × Nat := (min r o, r - min r o)

/-- B1 `rescue_prices_net_of_backstop`: the rescuer's reading never counts the receivable. -/
theorem rescue_prices_net_of_backstop (c nav e : Nat) (neg : Bool) (b : Nat) :
    (boundReadings c nav e neg b).1 = (boundReadings c nav e neg 0).1 - b ∧
      (boundReadings c nav e neg b).2 ≤ (boundReadings c nav e neg 0).2 := by
  cases neg <;> simp [boundReadings, netOfBackstop] <;> omega

example : (boundReadings 100 70 5 false 10).1 = (boundReadings 100 70 5 false 0).1 - 10 ∧
    (boundReadings 100 70 5 false 10).2 ≤ (boundReadings 100 70 5 false 0).2 :=
  rescue_prices_net_of_backstop 100 70 5 false 10

/-- B3 `recovery_split_exact`: backstop repaid first, exact split. -/
theorem recovery_split_exact (r o : Nat) :
    (backstopRecoverySplit r o).1 + (backstopRecoverySplit r o).2 = r ∧
      (backstopRecoverySplit r o).1 = min r o := by
  simp [backstopRecoverySplit]; omega

example : (backstopRecoverySplit 7 3).1 + (backstopRecoverySplit 7 3).2 = 7 ∧
    (backstopRecoverySplit 7 3).1 = min 7 3 := recovery_split_exact 7 3

/-! ===========================================================================
    PART L (full reading): the tag-112 handler step, L4 / L5 / B2
    =========================================================================== -/

/-- Bound-vault state read by the rescue: senior claim `c`, combined NAV `nav`, vault-LP equity
at the better price `(neg, e)`, backstop receivable `b`, senior shares outstanding `S`. -/
structure RS where
  c : Nat
  nav : Nat
  e : Nat
  neg : Bool
  b : Nat
  S : Nat
  deriving Repr

/-- `rescue_readings` on the bound path: `(uncapped V, v)`. -/
def RS.readings (st : RS) : Nat × Nat := boundReadings st.c st.nav st.e st.neg st.b

/-- `handle_rescue_deposit`, bound path, phases 1 (readings + admission), 3 (pot deposit:
`nav += x`), 3b (`x_eff = min(V_after - V_before, x)`), 4-5 (mint `m = floor(x_eff*S/v)`,
refuse `m = 0`, fail-closed L-RES value check) and 6 (`dC = floor(m*C/S)`, fail-closed claim
check, `C += dC`). Returns `(state', m, dC)`; `none` = refused. -/
def rescueStep (st : RS) (x : Nat) : Option (RS × Nat × Nat) :=
  match rescueAdmitted x st.readings.2 st.c st.S with
  | .error _ => none
  | .ok () =>
    let st1 : RS := { st with nav := st.nav + x }
    let xe := min (st1.readings.1 - st.readings.1) x
    match rescueShares xe st.S st.readings.2 with
    | none => none
    | some m =>
      if m = 0 then none
      else if ¬ (st.readings.2 * (st.S + m) ≤ (st.readings.2 + xe) * st.S) then none
      else match rescueClaimDelta m st.c st.S with
        | none => none
        | some dC =>
          if ¬ (st.readings.2 * (st.S + m) ≤ (st.c + dC) * st.S) then none
          else some ({ st1 with c := st.c + dC, S := st.S + m }, m, dC)

/-- Everything a successful rescue step establishes (the unpacking lemma). -/
theorem rescueStep_spec (st : RS) (x : Nat) (st' : RS) (m dC : Nat)
    (h : rescueStep st x = some (st', m, dC)) :
    rescueAdmitted x st.readings.2 st.c st.S = .ok () ∧
      m * st.readings.2 ≤ min ((({ st with nav := st.nav + x } : RS)).readings.1 - st.readings.1) x * st.S ∧
      0 < m ∧ dC = m * st.c / st.S ∧
      st' = { st with nav := st.nav + x, c := st.c + dC, S := st.S + m } := by
  unfold rescueStep at h
  split at h
  · cases h
  · rename_i hadm
    simp only at h
    split at h
    · cases h
    · rename_i m0 hm0
      have ⟨hmv, _⟩ := rescuer_pays_at_least_impaired_price _ _ _ _ hm0
      by_cases hz : m0 = 0
      · simp [hz] at h
      · simp only [hz, ite_false] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i d0 hd0
            split at h
            · cases h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              unfold rescueClaimDelta at hd0
              have hS : st.S ≠ 0 := by
                have := admitted_v_pos _ _ _ _ hadm; omega
              simp only [hS, ite_false, Option.some.injEq] at hd0
              exact ⟨hadm, hmv, Nat.pos_of_ne_zero hz, hd0.symm, rfl⟩

/-- Linear core of L4: after the rescue the capped reading is at least `min(v + x_eff, C + dC)`. -/
theorem reading_after_ge (st : RS) (x dC : Nat) (hv : 0 < st.readings.2) :
    min (st.readings.2 + min ((({ st with nav := st.nav + x } : RS)).readings.1 - st.readings.1) x)
        (st.c + dC) ≤
      (({ st with nav := st.nav + x, c := st.c + dC } : RS)).readings.2 := by
  obtain ⟨c, nav, e, neg, b, S⟩ := st
  simp only [RS.readings, boundReadings, netOfBackstop, pricingClaim] at hv ⊢
  cases neg <;> simp at hv ⊢ <;> omega

/-- L4 `rescue_lres_full` (STRENGTHENING, the property L-RES is named for, on the FULL certified
reading incl. the `lp_equity_better < 0` pricing-claim branch, RM3): incumbents' per-share exit
value at the SAME reading is not lower after a rescue: `v * (S + m) ≤ S * v'`. -/
theorem rescue_lres_full (st st' : RS) (x m dC : Nat) (h : rescueStep st x = some (st', m, dC)) :
    st.readings.2 * (st.S + m) ≤ st.S * st'.readings.2 := by
  have ⟨hadm, hmv, _, hdC, hst'⟩ := rescueStep_spec st x st' m dC h
  have ⟨hv0, _, hvc, hS⟩ := admitted_v_pos _ _ _ _ hadm
  have hcover := pool_cover st.readings.2 st.c st.S
    (min ((({ st with nav := st.nav + x } : RS)).readings.1 - st.readings.1) x) m dC hS hvc hmv hdC
  have hge := reading_after_ge st x dC hv0
  subst hst'
  exact Nat.le_trans hcover (Nat.mul_le_mul_left _ hge)

/-- L5 `incumbent_redemption_not_lowered`: every incumbent's floored redemption payout
(M1 `seniorRedeem` = `k * v / S`) is not lowered by a rescue at the rescue reading.
(Strengthened: `k ≤ S` not needed.) -/
theorem incumbent_redemption_not_lowered (st st' : RS) (x m dC k : Nat)
    (h : rescueStep st x = some (st', m, dC)) :
    k * st.readings.2 / st.S ≤ k * st'.readings.2 / (st.S + m) := by
  have hl := rescue_lres_full st st' x m dC h
  have ⟨hadm, _⟩ := rescueStep_spec st x st' m dC h
  have ⟨_, _, _, hS⟩ := admitted_v_pos _ _ _ _ hadm
  apply div_le_div_of_cross _ _ _ _ hS
  rw [Nat.mul_assoc, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm st'.readings.2]; exact hl

/-- B2 `rescue_leaves_backstop` (+ frame of the step: equity reading untouched). -/
theorem rescue_leaves_backstop (st st' : RS) (x m dC : Nat)
    (h : rescueStep st x = some (st', m, dC)) :
    st'.b = st.b ∧ st'.e = st.e ∧ st'.neg = st.neg ∧ st'.nav = st.nav + x ∧
      st'.c = st.c + dC ∧ st'.S = st.S + m := by
  have ⟨_, _, _, _, hst'⟩ := rescueStep_spec st x st' m dC h
  subst hst'; simp

/-- RM3 coverage / liveness of the fail-closed checks: on an admitted input with a positive
mint, the two on-chain L-RES checks NEVER refuse (they are redundant given L1/L2). -/
theorem rescueStep_some_of_admitted (st : RS) (x : Nat)
    (hadm : rescueAdmitted x st.readings.2 st.c st.S = .ok ())
    (hm : min ((({ st with nav := st.nav + x } : RS)).readings.1 - st.readings.1) x * st.S /
      st.readings.2 ≠ 0) :
    ∃ r, rescueStep st x = some r := by
  have ⟨hv0, _, hvc, hS⟩ := admitted_v_pos _ _ _ _ hadm
  generalize hxe : min ((({ st with nav := st.nav + x } : RS)).readings.1 - st.readings.1) x = xe
    at hm
  have hS0 : st.S ≠ 0 := by omega
  have hv00 : st.readings.2 ≠ 0 := by omega
  have hmv := floor_mul_le (xe * st.S) st.readings.2
  have c1 := rescue_value_no_dilution st.readings.2 xe st.S _ hmv
  have c2 := rescue_claim_no_dilution st.readings.2 st.c st.S (xe * st.S / st.readings.2)
    (xe * st.S / st.readings.2 * st.c / st.S) hS hvc rfl
  unfold rescueStep
  simp only [hadm]
  rw [hxe]
  simp only [rescueShares, hS0, hv00, or_self, ite_false, hm, rescueClaimDelta]
  simp only [c1, c2, not_true_eq_false, ite_false]
  exact ⟨_, rfl⟩

/-- Rust-test state (`rescue_rules` scale): bound, lp equity ≥ 0, no backstop. -/
def rustSt : RS := ⟨1_000_000_000, 620_000_000, 0, false, 0, 1_000_000_000⟩
/-- Same economics on the `lp_equity_better < 0` branch with a backstop receivable outstanding. -/
def negSt : RS := ⟨1_000_000_000, 1_100_000_000, 400_000_000, true, 50_000_000, 1_000_000_000⟩

theorem rustSt_step :
    rescueStep rustSt 310_000_000 =
      some (⟨1_500_000_000, 930_000_000, 0, false, 0, 1_500_000_000⟩, 500_000_000, 500_000_000) :=
  rfl

theorem negSt_readings : negSt.readings = (650_000_000, 650_000_000) := by decide

theorem negSt_step_some : ∃ r, rescueStep negSt 310_000_000 = some r := ⟨_, rfl⟩

-- non-vacuity of L4 / L5 / B2 on both branches
example : rustSt.readings.2 * (rustSt.S + 500_000_000) ≤
    rustSt.S * (⟨1_500_000_000, 930_000_000, 0, false, 0, 1_500_000_000⟩ : RS).readings.2 :=
  rescue_lres_full _ _ _ _ _ rustSt_step
example : ∃ st' m dC, rescueStep negSt 310_000_000 = some (st', m, dC) ∧
    negSt.readings.2 * (negSt.S + m) ≤ negSt.S * st'.readings.2 := by
  obtain ⟨⟨st', m, dC⟩, h⟩ := negSt_step_some
  exact ⟨st', m, dC, h, rescue_lres_full _ _ _ _ _ h⟩
example (k : Nat) : k * rustSt.readings.2 / rustSt.S ≤
    k * (⟨1_500_000_000, 930_000_000, 0, false, 0, 1_500_000_000⟩ : RS).readings.2 /
      (rustSt.S + 500_000_000) :=
  incumbent_redemption_not_lowered _ _ _ _ _ k rustSt_step
example : (⟨1_500_000_000, 930_000_000, 0, false, 0, 1_500_000_000⟩ : RS).b = rustSt.b :=
  (rescue_leaves_backstop _ _ _ _ _ rustSt_step).1
example : ∃ r, rescueStep rustSt 310_000_000 = some r :=
  rescueStep_some_of_admitted rustSt 310_000_000
    (by
      show rescueAdmitted 310_000_000 rustSt.readings.2 1_000_000_000 1_000_000_000 = _
      rw [show rustSt.readings.2 = 620_000_000 by decide]; exact rust_test_admitted)
    (by decide)


/-! ===========================================================================
    PART L (exit reading, review fix 3): L4w / L5w — the rescue prices at the BETTER
    (`lp_equity_better`, tag-75 entry-fairness) reading, incumbents EXIT (tag 77) at the WORSE
    reading (`lp_equity_worse`, `live_exit_senior_value_net_backstop`). L4/L5 above are stated
    at the rescue reading; L4w/L5w restate them at EVERY reading whose signed LP equity is ≤
    the rescue's, in particular the exit reading.
    =========================================================================== -/

/-- The signed `i128` LP equity `(neg, e)` as an integer. -/
def sgnEq (e : Nat) (neg : Bool) : Int := if neg then -(e : Int) else (e : Int)

/-- The bound reading of the same vault state at another LP equity `(e, neg)` (same `c`, `nav`,
backstop): with the worse equity this is the tag-77 exit reading. -/
def RS.readingsAt (st : RS) (e : Nat) (neg : Bool) : Nat × Nat :=
  boundReadings st.c st.nav e neg st.b

/-- The capped reading is monotone in the signed LP equity. -/
theorem reading_mono_equity (c nav b e e' : Nat) (neg neg' : Bool)
    (h : sgnEq e' neg' ≤ sgnEq e neg) :
    (boundReadings c nav e' neg' b).2 ≤ (boundReadings c nav e neg b).2 := by
  cases neg <;> cases neg' <;>
    simp [sgnEq, boundReadings, netOfBackstop, pricingClaim] at h ⊢ <;> omega

example : (boundReadings 100 70 9 true 0).2 ≤ (boundReadings 100 70 5 false 0).2 :=
  reading_mono_equity 100 70 0 5 9 false true (by decide)

/-- Linear core of L4w: at ANY equity, after `nav += x`, `c += dC` the capped reading is at least
`min(v_e + x, c + dC)` when `v_e > 0`. -/
theorem reading_after_ge_at (c nav e : Nat) (neg : Bool) (b x dC : Nat)
    (hv : 0 < (boundReadings c nav e neg b).2) :
    min ((boundReadings c nav e neg b).2 + x) (c + dC) ≤
      (boundReadings (c + dC) (nav + x) e neg b).2 := by
  cases neg <;> simp [boundReadings, netOfBackstop, pricingClaim] at hv ⊢ <;> omega

example : min ((boundReadings 100 70 5 false 0).2 + 31) (100 + 50) ≤
    (boundReadings (100 + 50) (70 + 31) 5 false 0).2 :=
  reading_after_ge_at 100 70 5 false 0 31 50 (by decide)

/-- Below the senior claim the cap never binds at ANY equity, so the reading rises by at most
`x` when `nav += x` (whatever `dC` is). -/
theorem reading_rise_le_at (c nav e : Nat) (neg : Bool) (b x dC : Nat)
    (hvc : (boundReadings c nav e neg b).2 < c) :
    (boundReadings (c + dC) (nav + x) e neg b).2 ≤ (boundReadings c nav e neg b).2 + x := by
  cases neg <;> simp [boundReadings, netOfBackstop, pricingClaim] at hvc ⊢ <;> omega

example : (boundReadings (100 + 50) (62 + 31) 0 false 0).2 ≤
    (boundReadings 100 62 0 false 0).2 + 31 :=
  reading_rise_le_at 100 62 0 false 0 31 50 (by decide)

/-- **L4w `rescue_lres_worse`** (review fix 3; STRENGTHENING of L4 to the exit reading): for
every LP equity `(ew, negw)` with signed `ew ≤` the rescue's better equity, the incumbents'
per-share value at that reading is not lowered by the rescue:
`vw * (S + m) ≤ S * vw'`, `vw = (boundReadings c nav ew b).2`,
`vw' = (boundReadings (c+dC) (nav+x) ew b).2`, with `m`, `dC` from `rescueStep` at the better
reading. With `ew = eb` this is L4. -/
theorem rescue_lres_worse (st st' : RS) (x m dC : Nat) (h : rescueStep st x = some (st', m, dC))
    (ew : Nat) (negw : Bool) (hw : sgnEq ew negw ≤ sgnEq st.e st.neg) :
    (st.readingsAt ew negw).2 * (st.S + m) ≤ st.S * (st'.readingsAt ew negw).2 := by
  have ⟨hadm, hmv, _, hdC, hst'⟩ := rescueStep_spec st x st' m dC h
  have ⟨_, _, hvc, hS⟩ := admitted_v_pos _ _ _ _ hadm
  have hmono := reading_mono_equity st.c st.nav st.b st.e ew st.neg negw hw
  generalize hvw : (st.readingsAt ew negw).2 = vw
  have hvw' : (boundReadings st.c st.nav ew negw st.b).2 = vw := hvw
  rw [hvw'] at hmono
  have hle : vw ≤ st.readings.2 := hmono
  rcases Nat.eq_zero_or_pos vw with h0 | hpos
  · subst h0; simp
  · -- m * vw ≤ m * v ≤ xe * S ≤ x * S
    have hxe : min ((({ st with nav := st.nav + x } : RS)).readings.1 - st.readings.1) x ≤ x :=
      Nat.min_le_right _ _
    have hmw : m * vw ≤ x * st.S :=
      Nat.le_trans (Nat.mul_le_mul_left m hle)
        (Nat.le_trans hmv (Nat.mul_le_mul_right _ hxe))
    have hcov := pool_cover vw st.c st.S x m dC hS (Nat.lt_of_le_of_lt hle hvc) hmw hdC
    have hge := reading_after_ge_at st.c st.nav ew negw st.b x dC (by rw [hvw']; exact hpos)
    rw [hvw'] at hge
    subst hst'
    exact Nat.le_trans hcov (Nat.mul_le_mul_left _ hge)

/-- **L5w `incumbent_redemption_not_lowered_worse`**: every incumbent's floored redemption payout
`k * vw / S` at the exit (worse) reading is not lowered by a rescue. -/
theorem incumbent_redemption_not_lowered_worse (st st' : RS) (x m dC k : Nat)
    (h : rescueStep st x = some (st', m, dC))
    (ew : Nat) (negw : Bool) (hw : sgnEq ew negw ≤ sgnEq st.e st.neg) :
    k * (st.readingsAt ew negw).2 / st.S ≤ k * (st'.readingsAt ew negw).2 / (st.S + m) := by
  have hl := rescue_lres_worse st st' x m dC h ew negw hw
  have ⟨hadm, _⟩ := rescueStep_spec st x st' m dC h
  have ⟨_, _, _, hS⟩ := admitted_v_pos _ _ _ _ hadm
  apply div_le_div_of_cross _ _ _ _ hS
  rw [Nat.mul_assoc, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm (st'.readingsAt ew negw).2]; exact hl

/-- At the exit (worse) reading a rescue of `x` raises the capped reading by at most `x`. -/
theorem rescue_reading_rise_le_worse (st st' : RS) (x m dC : Nat)
    (h : rescueStep st x = some (st', m, dC))
    (ew : Nat) (negw : Bool) (hw : sgnEq ew negw ≤ sgnEq st.e st.neg) :
    (st'.readingsAt ew negw).2 ≤ (st.readingsAt ew negw).2 + x := by
  have ⟨hadm, _, _, _, hst'⟩ := rescueStep_spec st x st' m dC h
  have ⟨_, _, hvc, _⟩ := admitted_v_pos _ _ _ _ hadm
  have hmono := reading_mono_equity st.c st.nav st.b st.e ew st.neg negw hw
  have hlt : (boundReadings st.c st.nav ew negw st.b).2 < st.c :=
    Nat.lt_of_le_of_lt hmono hvc
  subst hst'
  exact reading_rise_le_at st.c st.nav ew negw st.b x dC hlt

/-- Optional review note: on EVERY admitted step `x_eff = x` (the reading is uncapped and
unsaturated while impaired, so the pot deposit adds exactly `x`): the `min` in phase 3b and L8
are never exercised in the model; they are a Rust defence only. -/
theorem x_eff_eq_x (st : RS) (x : Nat)
    (hadm : rescueAdmitted x st.readings.2 st.c st.S = .ok ()) :
    min ((({ st with nav := st.nav + x } : RS)).readings.1 - st.readings.1) x = x := by
  have ⟨hv0, _⟩ := admitted_v_pos _ _ _ _ hadm
  obtain ⟨c, nav, e, neg, b, S⟩ := st
  simp only [RS.readings, boundReadings, netOfBackstop, pricingClaim] at hv0 ⊢
  cases neg <;> simp at hv0 ⊢ <;> omega

-- non-vacuity of L4w / L5w / rise / x_eff on the Rust-test state, exit equity strictly worse
-- (`-50e6` vs the rescue's `0`) and on the negative branch (`negSt`, exit equity `-450e6`)
example : (rustSt.readingsAt 50_000_000 true).2 * (rustSt.S + 500_000_000) ≤
    rustSt.S * (RS.readingsAt ⟨1_500_000_000, 930_000_000, 0, false, 0, 1_500_000_000⟩
      50_000_000 true).2 :=
  rescue_lres_worse _ _ _ _ _ rustSt_step 50_000_000 true (by decide)
example : ∃ st' m dC, rescueStep negSt 310_000_000 = some (st', m, dC) ∧
    (negSt.readingsAt 450_000_000 true).2 * (negSt.S + m) ≤
      negSt.S * (st'.readingsAt 450_000_000 true).2 := by
  obtain ⟨⟨st', m, dC⟩, h⟩ := negSt_step_some
  exact ⟨st', m, dC, h, rescue_lres_worse _ _ _ _ _ h 450_000_000 true (by decide)⟩
example (k : Nat) : k * (rustSt.readingsAt 50_000_000 true).2 / rustSt.S ≤
    k * (RS.readingsAt ⟨1_500_000_000, 930_000_000, 0, false, 0, 1_500_000_000⟩
      50_000_000 true).2 / (rustSt.S + 500_000_000) :=
  incumbent_redemption_not_lowered_worse _ _ _ _ _ k rustSt_step 50_000_000 true (by decide)
example : (RS.readingsAt ⟨1_500_000_000, 930_000_000, 0, false, 0, 1_500_000_000⟩
      50_000_000 true).2 ≤ (rustSt.readingsAt 50_000_000 true).2 + 310_000_000 :=
  rescue_reading_rise_le_worse _ _ _ _ _ rustSt_step 50_000_000 true (by decide)
example : min ((({ rustSt with nav := rustSt.nav + 310_000_000 } : RS)).readings.1 -
    rustSt.readings.1) 310_000_000 = 310_000_000 :=
  x_eff_eq_x rustSt 310_000_000
    (by
      show rescueAdmitted 310_000_000 rustSt.readings.2 1_000_000_000 1_000_000_000 = _
      rw [show rustSt.readings.2 = 620_000_000 by decide]; exact rust_test_admitted)
-- the exit reading is STRICTLY worse in the witness (so L4w is not just L4 restated)
example : (rustSt.readingsAt 50_000_000 true).2 < rustSt.readings.2 := by decide

/-! ===========================================================================
    GEMINI REVIEW FIXES (4 Dec 2026, seat port-m4-gfix) — kernel half
    P0-2 GH#654 genesis/reset · F-M4-3 iterated rescue (P1-2) · Khubair decision 05:06 GMT
    `junior_bears_extra_par` · P1-1 bond wipeout · F-M4-W1 (P1-4) · P1-6 draw-restore windfall
    =========================================================================== -/

/-- `ins_units_reset_needed` (p4_rescue_ins.rs): units outstanding while the MINT reading is 0
(every unit is worth exactly 0); `ins_units_apply_mint` then zeroes the ledger first. -/
def insResetNeeded (U Imint : Nat) : Bool := U != 0 && Imint == 0

/-- `ins_units_genesis_due` (GH#654): the fund holds value while NO unit exists; the unit hook
(`ins_units_pre_op`) re-runs the genesis BEFORE any mint or burn, crediting that value to the
CREATOR class 1:1 at the mint reading. W-1: on Live it needs `I_mint + x ≥ 1_000_000`. -/
def insGenesisDue (U Imint : Nat) (live : Bool) (x : Nat) : Bool :=
  U == 0 && Imint != 0 && (!live || decide (INS_UNITS_GENESIS_MIN_ATOMS ≤ Imint + x))

/-- Live genesis condition, unfolded. -/
theorem genesis_due_live_iff (U Im x : Nat) :
    insGenesisDue U Im true x = true ↔ U = 0 ∧ 0 < Im ∧ INS_UNITS_GENESIS_MIN_ATOMS ≤ Im + x := by
  unfold insGenesisDue; simp; omega

/-- Reset condition, unfolded. -/
theorem reset_needed_iff (U Im : Nat) : insResetNeeded U Im = true ↔ 0 < U ∧ Im = 0 := by
  unfold insResetNeeded; simp; omega

/-- Genesis and reset never both fire (`U = 0` vs `U ≠ 0`), so their order in the hook is irrelevant. -/
theorem genesis_reset_disjoint (U Im x : Nat) (live : Bool) (h : insGenesisDue U Im live x = true) :
    insResetNeeded U Im = false := by
  unfold insGenesisDue at h; unfold insResetNeeded; simp at h ⊢; omega

/-- While a Live genesis waits (ununitised value below the W-1 minimum together with the
top-up), a unit-less top-up is REFUSED: nobody can mint against ununitised insurance. -/
theorem live_genesis_waits_refused (Im x : Nat) (hx : 0 < x)
    (hnd : insGenesisDue 0 Im true x = false) (hIm : 0 < Im) :
    mintAdmissible x x 0 Im = false := by
  have : ¬ (INS_UNITS_GENESIS_MIN_ATOMS ≤ Im + x) := by
    intro h; have := (genesis_due_live_iff 0 Im x).mpr ⟨rfl, hIm, h⟩; rw [this] at hnd; cases hnd
  unfold mintAdmissible
  have hx0 : x ≠ 0 := by omega
  simp only [hx0, ite_false, ite_true, decide_eq_false_iff_not]
  omega

/-- **P0-2 kernel `genesis_topup_no_capture`**: after the GH#654 genesis (`U := I_mint = I + b`, all
creator) a top-up of `x` mints exactly `x`, the top-upper's units are worth at most `x` at the free
reading, and the creator's units are worth at least the pre-existing free insurance `I`. -/
theorem genesis_topup_no_capture (I b x : Nat) (hIm : 0 < I + b) :
    x * (I + b) / (I + b) = x ∧ x * (I + x) / ((I + b) + x) ≤ x ∧
      I ≤ (I + b) * (I + x) / ((I + b) + x) := by
  refine ⟨Nat.mul_div_cancel x hIm, ?_, ?_⟩
  · apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm ((I + b) + x) x]
    exact Nat.mul_le_mul_left x (by omega)
  · rw [Nat.le_div_iff_mul_le (by omega)]
    simp only [Nat.mul_add, Nat.mul_comm]
    omega

/-- **P0-2 kernel `topup_no_capture`** (D3 strengthening): a top-up of `x` minting `m` units
(priced at the mint reading `Im ≥ I`, `m*Im ≤ x*U`) raises its class's entitlement (free reading)
by at most `x`: `(u+m)(I+x)/(U+m) ≤ u*I/U + x`. Nobody captures value they did not pay. -/
theorem topup_no_capture (u U I Im x m : Nat) (hu : u ≤ U) (hU : 0 < U) (hm : m * Im ≤ x * U)
    (hI : I ≤ Im) : (u + m) * (I + x) / (U + m) ≤ u * I / U + x := by
  have hmI : m * I ≤ x * U := Nat.le_trans (Nat.mul_le_mul_left m hI) hm
  obtain ⟨d, rfl⟩ : ∃ d, U = u + d := ⟨U - u, by omega⟩
  have key : (u + d) * ((u + m) * (I + x)) ≤ (u * I + x * (u + d)) * (u + d + m) := by
    have h1 : d * (m * I) ≤ d * (x * (u + d)) := Nat.mul_le_mul_left d hmI
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] at h1 ⊢
    omega
  have hq := lt_floor_succ_mul (u * I) (u + d) hU
  generalize u * I / (u + d) = q at hq ⊢
  have h2 : (u * I + x * (u + d)) * (u + d + m) < ((q + 1 + x) * (u + d)) * (u + d + m) := by
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hq ⊢
    omega
  have h3 : (u + d) * ((u + m) * (I + x)) < (u + d) * ((q + 1 + x) * (u + d + m)) := by
    have : ((q + 1 + x) * (u + d)) * (u + d + m) = (u + d) * ((q + 1 + x) * (u + d + m)) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    omega
  have h4 := Nat.lt_of_mul_lt_mul_left h3
  have h5 : (u + m) * (I + x) / (u + d + m) < q + 1 + x := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; exact h4
  omega

/-- The rescue mint is exactly the floor `m = floor(x_eff * S / v)` (unpacking lemma). -/
theorem rescueStep_m_eq (st : RS) (x : Nat) (st' : RS) (m dC : Nat)
    (h : rescueStep st x = some (st', m, dC)) :
    m = min ((({ st with nav := st.nav + x } : RS)).readings.1 - st.readings.1) x * st.S /
      st.readings.2 := by
  unfold rescueStep at h
  split at h
  · cases h
  · rename_i hadm
    simp only at h
    split at h
    · cases h
    · rename_i m0 hm0
      unfold rescueShares at hm0
      have hS : ¬ (st.S = 0 ∨ st.readings.2 = 0) := by
        have := admitted_v_pos _ _ _ _ hadm; omega
      simp only [hS, ite_false, Option.some.injEq] at hm0
      by_cases hz : m0 = 0
      · simp [hz] at h
      · simp only [hz, ite_false] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl, _⟩ := h
              exact hm0.symm

/-- **F-M4-3 `rescue_ratio_fixed_point`** (Gemini P1-2): a rescue is a FIXED POINT of the
impairment ratio `v / C` up to floor dust: (a) `v * C' ≤ v' * C` — the ratio never falls (so the
50% NAV floor still holds afterwards), and (b) `v' * C * S < v * C' * S + v * S + v * C` — it
rises by less than `v/C + v/S` (one atom of each floor). Rescue does NOT cure impairment. -/
theorem rescue_ratio_fixed_point (st st' : RS) (x m dC : Nat)
    (h : rescueStep st x = some (st', m, dC)) :
    st.readings.2 * st'.c ≤ st'.readings.2 * st.c ∧
      st'.readings.2 * st.c * st.S <
        st.readings.2 * st'.c * st.S + st.readings.2 * st.S + st.readings.2 * st.c := by
  have ⟨hadm, hmv, _, hdC, hst'⟩ := rescueStep_spec st x st' m dC h
  have hm := rescueStep_m_eq st x st' m dC h
  have hxe := x_eff_eq_x st x hadm
  rw [hxe] at hmv hm
  have ⟨hv0, _, hvc, hS⟩ := admitted_v_pos _ _ _ _ hadm
  have hfl : st.c * RESCUE_NAV_FLOOR_BPS ≤ st.readings.2 * BPS := by
    have := (admitted_iff _ _ _ _).mp hadm; unfold RESCUE_NAV_FLOOR_BPS; omega
  have ⟨hg, _⟩ := claim_growth_bound x st.readings.2 st.c st.S m dC hS hfl hmv hdC
  have hge := reading_after_ge st x dC hv0
  rw [hxe] at hge
  have hrise := rescue_reading_rise_le_worse st st' x m dC h st.e st.neg (Int.le_refl _)
  have hc' : st'.c = st.c + dC := by rw [hst']
  have hv'eq : st'.readings.2 = (({ st with nav := st.nav + x, c := st.c + dC } : RS)).readings.2 := by
    rw [hst']; rfl
  have hrd : (st'.readingsAt st.e st.neg).2 = st'.readings.2 := by
    rw [hst']; rfl
  have hrd0 : (st.readingsAt st.e st.neg).2 = st.readings.2 := rfl
  rw [hrd, hrd0] at hrise
  rw [← hv'eq] at hge
  rw [hc']
  generalize st.readings.2 = v at *
  generalize st'.readings.2 = v' at *
  generalize st.c = C at *
  generalize st.S = S at *
  have hq1 := lt_floor_succ_mul (x * S) v hv0
  rw [← hm] at hq1
  have hq2 := lt_floor_succ_mul (m * C) S hS
  rw [← hdC] at hq2
  constructor
  · by_cases hcap : C + dC ≤ v'
    · have e1 : v * (C + dC) ≤ C * (C + dC) := Nat.mul_le_mul_right _ (by omega)
      have e2 : (C + dC) * C ≤ v' * C := Nat.mul_le_mul_right _ hcap
      rw [Nat.mul_comm C (C + dC)] at e1
      omega
    · have hvx : v + x ≤ v' := by omega
      have e2 : (v + x) * C ≤ v' * C := Nat.mul_le_mul_right _ hvx
      simp only [Nat.mul_add, Nat.mul_comm] at e2 hg ⊢
      omega
  · have h1 : x * S * C < (m * v + v) * C := Nat.mul_lt_mul_of_pos_right hq1 (by omega)
    have h2 : m * C * v < (dC * S + S) * v := Nat.mul_lt_mul_of_pos_right hq2 hv0
    have h3 : v' * C * S ≤ (v + x) * C * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrise)
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] at h1 h2 h3 ⊢
    omega


/-- **F-M4-3 `rescue_readmissible`**: if a vault is still impaired after an admitted rescue, a
SECOND rescue of any `x2 ∈ [RESCUE_MIN_ATOMS, RESCUE_MAX_MULT * v']` is admitted at once (even in
the same transaction): the per-call cap `RESCUE_MAX_MULT` is measured against the NEW reading. -/
theorem rescue_readmissible (st st' : RS) (x m dC x2 : Nat)
    (h : rescueStep st x = some (st', m, dC)) (himp : st'.readings.2 < st'.c)
    (hmin : RESCUE_MIN_ATOMS ≤ x2) (hmax : x2 ≤ RESCUE_MAX_MULT * st'.readings.2) :
    rescueAdmitted x2 st'.readings.2 st'.c st'.S = .ok () := by
  have ⟨hfp, _⟩ := rescue_ratio_fixed_point st st' x m dC h
  have ⟨hadm, _, _, _, hst'⟩ := rescueStep_spec st x st' m dC h
  have hA := (admitted_iff _ _ _ _).mp hadm
  have hS' : st'.S = st.S + m := by rw [hst']
  rw [admitted_iff]
  unfold RESCUE_MAX_MULT at hmax
  refine ⟨by omega, by omega, himp, ?_, hmin, by omega⟩
  -- c' * 5000 * c ≤ v * c' * BPS ≤ v' * c * BPS
  have hc0 : 0 < st.c := by omega
  have e1 : st'.c * 5000 * st.c ≤ st'.c * (st.readings.2 * BPS) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by rw [Nat.mul_comm]; exact hA.2.2.2.1)
  have e2 : st.readings.2 * st'.c * BPS ≤ st'.readings.2 * st.c * BPS := Nat.mul_le_mul_right _ hfp
  have e3 : st'.c * 5000 * st.c ≤ st'.readings.2 * BPS * st.c := by
    simp only [Nat.mul_comm, Nat.mul_left_comm] at e1 e2 ⊢; omega
  exact Nat.le_of_mul_le_mul_right e3 hc0

/-- **F-M4-3 per-step bound**: one rescue multiplies the senior claim by at most
`RESCUE_MAX_MULT + 1 = 11` (`dC ≤ 10 C`). -/
theorem rescue_claim_le_mult (st st' : RS) (x m dC : Nat)
    (h : rescueStep st x = some (st', m, dC)) : st'.c ≤ (RESCUE_MAX_MULT + 1) * st.c := by
  have ⟨hadm, hmv, _, hdC, hst'⟩ := rescueStep_spec st x st' m dC h
  have hxe := x_eff_eq_x st x hadm
  rw [hxe] at hmv
  have hA := (admitted_iff _ _ _ _).mp hadm
  have ⟨hv0, _, _, hS⟩ := admitted_v_pos _ _ _ _ hadm
  have hfl : st.c * RESCUE_NAV_FLOOR_BPS ≤ st.readings.2 * BPS := by
    unfold RESCUE_NAV_FLOOR_BPS; omega
  have ⟨hg, _⟩ := claim_growth_bound x st.readings.2 st.c st.S m dC hS hfl hmv hdC
  have hc' : st'.c = st.c + dC := by rw [hst']
  have hx10 : x * st.c ≤ (10 * st.c) * st.readings.2 :=
    calc x * st.c ≤ 10 * st.readings.2 * st.c := Nat.mul_le_mul_right st.c hA.2.2.2.2.2
      _ = 10 * st.c * st.readings.2 := by
        rw [Nat.mul_assoc, Nat.mul_comm st.readings.2, ← Nat.mul_assoc]
  have hd : dC ≤ 10 * st.c := Nat.le_of_mul_le_mul_right (Nat.le_trans hg hx10) hv0
  unfold RESCUE_MAX_MULT; omega

/-- `k` consecutive tag-112 rescues (bound path) on one vault. -/
def rescueChain : RS → List Nat → Option RS
  | st, [] => some st
  | st, x :: xs => match rescueStep st x with
    | none => none
    | some (st', _, _) => rescueChain st' xs

/-- **F-M4-3 iterated bound `chain_claim_bound`**: after `k` rescues the claim is at most
`11^k` times the initial claim — and `iterated_rescue_witness` ATTAINS `11^3`: the cap has no
multi-transaction teeth, only a per-call exponential. -/
theorem chain_claim_bound (xs : List Nat) :
    ∀ st st', rescueChain st xs = some st' → st'.c ≤ (RESCUE_MAX_MULT + 1) ^ xs.length * st.c := by
  induction xs with
  | nil => intro st st' h; simp only [rescueChain, Option.some.injEq] at h; subst h; simp
  | cons x xs ih =>
    intro st st' h
    simp only [rescueChain] at h
    split at h
    · cases h
    · rename_i st1 m dC hs
      have h1 := rescue_claim_le_mult st st1 x m dC hs
      have h2 := ih st1 st' h
      rw [List.length_cons, Nat.pow_succ]
      calc st'.c ≤ (RESCUE_MAX_MULT + 1) ^ xs.length * st1.c := h2
        _ ≤ (RESCUE_MAX_MULT + 1) ^ xs.length * ((RESCUE_MAX_MULT + 1) * st.c) :=
          Nat.mul_le_mul_left _ h1
        _ = (RESCUE_MAX_MULT + 1) ^ xs.length * (RESCUE_MAX_MULT + 1) * st.c :=
          (Nat.mul_assoc _ _ _).symm

/-- Chain states of the max-multiplier witness (impairment ratio 62% at every step). -/
def chainSt1 : RS := ⟨11_000_000_000, 6_820_000_000, 0, false, 0, 11_000_000_000⟩
def chainSt2 : RS := ⟨121_000_000_000, 75_020_000_000, 0, false, 0, 121_000_000_000⟩
def chainSt3 : RS := ⟨1_331_000_000_000, 825_220_000_000, 0, false, 0, 1_331_000_000_000⟩

theorem chain_step1 :
    rescueStep rustSt 6_200_000_000 = some (chainSt1, 10_000_000_000, 10_000_000_000) := rfl
theorem chain_step2 :
    rescueStep chainSt1 68_200_000_000 = some (chainSt2, 110_000_000_000, 110_000_000_000) := rfl
theorem chain_step3 :
    rescueStep chainSt2 750_200_000_000 = some (chainSt3, 1_210_000_000_000, 1_210_000_000_000) := rfl

/-- **F-M4-3 witness `iterated_rescue_witness`** (Rust-test vault, every step at the cap
`x_k = 10 * v_k`): three admitted rescues pump `C` from `1e9` to `1331e9 = 11^3 * C`, the
unfunded gap `C - v` by the same `11^3`, keep the ratio `v/C = 62%` EXACTLY, and a fourth rescue of
`7.5022e12` is admitted. -/
theorem iterated_rescue_witness :
    rescueChain rustSt [6_200_000_000, 68_200_000_000, 750_200_000_000] = some chainSt3 ∧
      6_200_000_000 = RESCUE_MAX_MULT * rustSt.readings.2 ∧
      68_200_000_000 = RESCUE_MAX_MULT * chainSt1.readings.2 ∧
      750_200_000_000 = RESCUE_MAX_MULT * chainSt2.readings.2 ∧
      chainSt3.c = (RESCUE_MAX_MULT + 1) ^ 3 * rustSt.c ∧
      chainSt3.c - chainSt3.readings.2 = (RESCUE_MAX_MULT + 1) ^ 3 * (rustSt.c - rustSt.readings.2) ∧
      chainSt3.readings.2 * rustSt.c = rustSt.readings.2 * chainSt3.c ∧
      rescueAdmitted 7_502_200_000_000 chainSt3.readings.2 chainSt3.c chainSt3.S = .ok () := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [admitted_iff]; decide

/-- F-M4-3 x F-M4-1: after the 3-rescue chain (totals `x = 824.6e9`, `m = dC = 1330e9`) a
recovery of the ORIGINAL loss (`Δ = 380e6`) returns incumbents `620_285_499` instead of `1e9`:
they recover 0.075% of their impairment gap (the single-rescue bound `x(C-v)/(v+x)` with the
cumulative `x` tends to the whole gap). -/
theorem iterated_senior_harm_witness :
    incSen0 620_000_000 1_000_000_000 380_000_000 = 1_000_000_000 ∧
      incSen1 620_000_000 1_000_000_000 1_000_000_000 824_600_000_000 1_330_000_000_000
        1_330_000_000_000 380_000_000 = 620_285_499 := by decide

/-- F-M4-3 x F-M4-2: after the same chain a 40e9 bond tranche that a `40.38e9` recovery would
make whole without rescue receives 0. -/
theorem iterated_bond_wipeout_witness :
    split3 (620_000_000 + 40_380_000_000) 1_000_000_000 40_000_000_000 =
        (1_000_000_000, 40_000_000_000, 0) ∧
      split3 (620_000_000 + 824_600_000_000 + 40_380_000_000)
        (1_000_000_000 + 1_330_000_000_000) 40_000_000_000 = (865_600_000_000, 0, 0) := by
  simp only [split3, jun, bnd, sen]; decide

/-- **KHUBAIR DECISION 05:06 GMT 4 Dec — `junior_bears_extra_par`** (F-M4-2 accepted as
design, on the frozen 3-way statement P4-3way). On any recovery where the seniors are whole in
both worlds (`C ≤ v+Δ`, `C+dC ≤ v+x+Δ`): the senior layer pays par on the rescuer's claim too
(`sen1 = sen0 + dC`), and the EXACT accounting identity `b0 + j0 + x = b1 + j1 + dC` holds — the
rescuer's unfunded par gap `dC − x` is charged entirely to the sub-senior layers; when `x ≤ dC`
the JUNIOR is charged first, exactly `min(j0, dC − x)` (`j1 = j0 − (dC − x)`), and the BOND
holders only the remainder (`b1 = b0 − ((dC − x) − j0)`). Recovery order unchanged. -/
theorem junior_bears_extra_par (v C K x dC Δ : Nat) (hs0 : C ≤ v + Δ) (hs1 : C + dC ≤ v + x + Δ) :
    (split3 (v + x + Δ) (C + dC) K).1 = (split3 (v + Δ) C K).1 + dC ∧
      (split3 (v + Δ) C K).2.1 + (split3 (v + Δ) C K).2.2 + x =
        (split3 (v + x + Δ) (C + dC) K).2.1 + (split3 (v + x + Δ) (C + dC) K).2.2 + dC ∧
      (x ≤ dC →
        (split3 (v + Δ) C K).2.1 + (split3 (v + Δ) C K).2.2 =
          (split3 (v + x + Δ) (C + dC) K).2.1 + (split3 (v + x + Δ) (C + dC) K).2.2 + (dC - x) ∧
        (split3 (v + x + Δ) (C + dC) K).2.2 = (split3 (v + Δ) C K).2.2 - (dC - x) ∧
        (split3 (v + x + Δ) (C + dC) K).2.1 =
          (split3 (v + Δ) C K).2.1 - ((dC - x) - (split3 (v + Δ) C K).2.2)) := by
  simp only [split3, jun, bnd, sen]; omega

/-- Admitted witness (Rust-test scale, `K = 100e6`, `Δ = 880e6`): junior `400e6 → 210e6`
(charged the whole `190e6 = dC − x`), bonds `100e6 → 100e6`. -/
theorem junior_bears_extra_par_witness :
    rescueAdmitted 310_000_000 620_000_000 1_000_000_000 1_000_000_000 = .ok () ∧
      rescueShares 310_000_000 1_000_000_000 620_000_000 = some 500_000_000 ∧
      500_000_000 = 500_000_000 * 1_000_000_000 / 1_000_000_000 ∧
      split3 (620_000_000 + 880_000_000) 1_000_000_000 100_000_000 =
        (1_000_000_000, 100_000_000, 400_000_000) ∧
      split3 (620_000_000 + 310_000_000 + 880_000_000) (1_000_000_000 + 500_000_000) 100_000_000 =
        (1_500_000_000, 100_000_000, 210_000_000) := by
  refine ⟨rust_test_admitted, by unfold rescueShares; simp, by decide, ?_, ?_⟩ <;>
    simp only [split3, jun, bnd, sen] <;> decide

/-- **P1-1 `bond_wipeout_witness`** (Gemini, ADMITTED, Rust-test scale; logged as a finding under
the Khubair 05:06 decision, which stands): `K = 190e6`, `Δ = 570e6` — without rescue bonds recover
100% (`190e6`), with one rescue they get `0` (100% bond-recovery wipeout; junior 0 in both). -/
theorem bond_wipeout_witness :
    ∃ v C S K x m dC Δ, rescueAdmitted x v C S = .ok () ∧ rescueShares x S v = some m ∧
      dC = m * C / S ∧ 0 < K ∧
      (split3 (v + Δ) C K).2.1 = K ∧ (split3 (v + x + Δ) (C + dC) K).2.1 = 0 :=
  ⟨620_000_000, 1_000_000_000, 1_000_000_000, 190_000_000, 310_000_000, 500_000_000,
    500_000_000, 570_000_000, rust_test_admitted, by unfold rescueShares; simp, by decide,
    by decide, by simp only [split3, bnd, sen]; decide, by simp only [split3, bnd, sen]; decide⟩

/-- **F-M4-W1 `w1_partial_burn_to_dust`** (Gemini P1-4, V2.2 Rust): the W-1 genesis minimum
bounds only the FIRST top-up: from the minimal genesis (`U = I = 1e6`, one class) a partial burn
of `999_999` is admitted (burn and R-2) and leaves `U = 1`. -/
theorem w1_partial_burn_to_dust :
    unitsToBurn 999_999 1_000_000 1_000_000 = some 999_999 ∧
      burnAdmissible 999_999 999_999 1_000_000 1_000_000 1_000_000 = true ∧
      mintAdmissible 1_000_000 1_000_000 0 0 = true ∧ 1_000_000 - 999_999 = 1 := by decide

/-- F-M4-W1 DoS: a top-up worth less than one unit (`x*U < I_mint`) mints 0 and is refused. With
`U = 1` one unit is ALL of `I`. -/
theorem topup_below_unit_refused (x U Im minted : Nat) (hx : 0 < x) (hU : 0 < U) (h : x * U < Im)
    (hm : unitsForTopup x U Im = some minted) : mintAdmissible x minted U Im = false := by
  unfold unitsForTopup at hm
  have hU0 : U ≠ 0 := by omega
  have hI0 : Im ≠ 0 := by omega
  simp only [hU0, hI0, ite_false, Option.some.injEq] at hm
  have : minted = 0 := by rw [← hm]; exact Nat.div_eq_of_lt h
  subst this
  unfold mintAdmissible
  have hx0 : x ≠ 0 := by omega
  simp [hx0]

/-- F-M4-W1 DoS (exact): at `U = 1` a top-up is admitted only if `x mod I_mint ≤ x/10_000 + 1`,
i.e. only within a 1-bp window just above a multiple of the whole fund. -/
theorem w1_dust_admissible_mod (x J : Nat) (_hJ : 0 < J)
    (h : mintAdmissible x (x * 1 / J) 1 J = true) : x % J ≤ x / BPS + 1 := by
  rw [Nat.mul_one] at h
  unfold mintAdmissible at h
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hm : x / J = 0
    · simp [hx, hm] at h
    · have h1 : (1 : Nat) ≠ 0 := by decide
      simp only [hx, hm, h1, ite_false, decide_eq_true_eq, Nat.div_one] at h
      have e := Nat.div_add_mod x J
      have e2 : x / J * J = J * (x / J) := Nat.mul_comm _ _
      omega

/-- F-M4-W1 witness: `U = 1`, `I = 15e6` (fees): top-ups of `5e6` and `100e6` are both refused. -/
theorem w1_dos_witness :
    unitsForTopup 5_000_000 1 15_000_000 = some 0 ∧
      mintAdmissible 5_000_000 0 1 15_000_000 = false ∧
      unitsForTopup 100_000_000 1 15_000_000 = some 6 ∧
      mintAdmissible 100_000_000 6 1 15_000_000 = false := by decide

/-- **P1-6 `draw_restore_windfall`** (documented, flagged): when `vault_lp_restore_seniors_first`
later restores `D` of the incumbents' booked `senior_draw_outstanding` into the POOLED claim, the
rescuer's `m` shares take at least `floor(m*D/(S+m))` of it on top of their par. -/
theorem draw_restore_windfall (m S Cp D : Nat) (hS : 0 < S + m) :
    m * Cp / (S + m) + m * D / (S + m) ≤ m * (Cp + D) / (S + m) := by
  rw [Nat.mul_add]; exact (floor_add_split _ _ _ hS).1

/-- P1-6 witness (Gemini numbers: `C = 800e6`, `S = 1e9`, net reading `v = 500e6`, outstanding draw
`200e6`, `x = 500e6`, admitted): rescuer par `800e6 → 900e6` after restoration; incumbents get
`900e6` instead of the `1e9` they would have recovered without the rescue. -/
theorem draw_restore_windfall_witness :
    rescueAdmitted 500_000_000 500_000_000 800_000_000 1_000_000_000 = .ok () ∧
      rescueShares 500_000_000 1_000_000_000 500_000_000 = some 1_000_000_000 ∧
      1_000_000_000 * 800_000_000 / 1_000_000_000 = 800_000_000 ∧
      1_000_000_000 * (800_000_000 + 800_000_000 + 200_000_000) / (1_000_000_000 + 1_000_000_000) =
        900_000_000 ∧
      800_000_000 < 900_000_000 ∧ 900_000_000 < 800_000_000 + 200_000_000 := by
  refine ⟨?_, by unfold rescueShares; simp, by decide, by decide, by decide, by decide⟩
  rw [admitted_iff]; unfold BPS RESCUE_MIN_ATOMS; omega

-- non-vacuity (Gemini review fixes)
example : insGenesisDue 0 10_000_000 true 0 = true := by decide
example : insResetNeeded 5 0 = true := (reset_needed_iff 5 0).mpr ⟨by decide, rfl⟩
example : insResetNeeded 0 10_000_000 = false :=
  genesis_reset_disjoint 0 10_000_000 0 true (by decide)
example : mintAdmissible 5 5 0 10 = false := live_genesis_waits_refused 10 5 (by decide) (by decide) (by decide)
example : 1_000_000 * 10_000_000 / 10_000_000 = 1_000_000 ∧
    1_000_000 * (10_000_000 + 1_000_000) / (10_000_000 + 1_000_000) ≤ 1_000_000 ∧
    10_000_000 ≤ (10_000_000 + 0) * (10_000_000 + 1_000_000) / ((10_000_000 + 0) + 1_000_000) :=
  genesis_topup_no_capture 10_000_000 0 1_000_000 (by decide)
example : (300 + 31 * 500 / 600) * (500 + 31) / (500 + 31 * 500 / 600) ≤ 300 * 500 / 500 + 31 :=
  topup_no_capture 300 500 500 600 31 _ (by decide) (by decide) (Nat.div_mul_le_self _ _) (by decide)
example : (500_000_000 : Nat) = min ((({ rustSt with nav := rustSt.nav + 310_000_000 } : RS)).readings.1 -
    rustSt.readings.1) 310_000_000 * rustSt.S / rustSt.readings.2 :=
  rescueStep_m_eq _ _ _ _ _ rustSt_step
example : rustSt.readings.2 * chainSt1.c ≤ chainSt1.readings.2 * rustSt.c :=
  (rescue_ratio_fixed_point _ _ _ _ _ chain_step1).1
example : rescueAdmitted 68_200_000_000 chainSt1.readings.2 chainSt1.c chainSt1.S = .ok () :=
  rescue_readmissible _ _ _ _ _ _ chain_step1 (by decide) (by decide) (by decide)
example : chainSt1.c ≤ (RESCUE_MAX_MULT + 1) * rustSt.c := rescue_claim_le_mult _ _ _ _ _ chain_step1
example : chainSt3.c ≤ (RESCUE_MAX_MULT + 1) ^ 3 * rustSt.c :=
  chain_claim_bound [6_200_000_000, 68_200_000_000, 750_200_000_000] _ _ iterated_rescue_witness.1
example : (split3 (620_000_000 + 310_000_000 + 880_000_000) (1_000_000_000 + 500_000_000)
      100_000_000).2.2 = (split3 (620_000_000 + 880_000_000) 1_000_000_000 100_000_000).2.2 -
      (500_000_000 - 310_000_000) :=
  ((junior_bears_extra_par 620_000_000 1_000_000_000 100_000_000 310_000_000 500_000_000
    880_000_000 (by decide) (by decide)).2.2 (by decide)).2.1
example : mintAdmissible 5 0 1 15 = false := topup_below_unit_refused 5 1 15 0 (by decide) (by decide)
  (by decide) (by decide)
example : (30 : Nat) % 15 ≤ 30 / BPS + 1 := w1_dust_admissible_mod 30 15 (by decide) (by decide)
example : 1_000_000_000 * 800_000_000 / 2_000_000_000 + 1_000_000_000 * 200_000_000 / 2_000_000_000 ≤
    1_000_000_000 * (800_000_000 + 200_000_000) / (1_000_000_000 + 1_000_000_000) :=
  draw_restore_windfall _ _ _ _ (by decide)


/-! ===========================================================================
    PART N: the NON-bound tag-112 step (no claim `dC`; `v` = E3 exit NAV; `par` = entry NAV)
    =========================================================================== -/

/-- `handle_rescue_deposit`, NON-bound path (no `bound_tail`). The vault has no vault LP: there is
no senior claim to grow, no equity reading and no backstop. Reuse of `RS`: `nav` = the E3 exit NAV
reading `v = V` (tag 77's reading plus the W-3 cross-pot netting), `c` = the ENTRY (par) NAV `par`
(NOT a claim: the handler never writes it), `e = 0`, `neg = false`, `b = 0`, `S` = shares.
Phases: 1 admission `rescue_admitted(x, v, par, S)`; 3 pot deposit (the exit NAV reading rises by
the observed `dv`; the entry NAV by `x`); 3b `x_eff = min(dv, x)`; 4-5 mint `m = floor(x_eff*S/v)`,
refuse `m = 0`, fail-closed L-RES check. MODELLING ASSUMPTION (header, SPEC DEPARTURE 9): the
post-deposit exit reading is `v + x_eff` (the reading is credited exactly what the pricing used;
`dv ≤ x` for a pot deposit of `x`). Returns `(state', m)`; `none` = refused. -/
def nbStep (st : RS) (x dv : Nat) : Option (RS × Nat) :=
  match rescueAdmitted x st.nav st.c st.S with
  | .error _ => none
  | .ok () =>
    match rescueShares (min dv x) st.S st.nav with
    | none => none
    | some m =>
      if m = 0 then none
      else if ¬ (st.nav * (st.S + m) ≤ (st.nav + min dv x) * st.S) then none
      else some ({ st with nav := st.nav + min dv x, c := st.c + x, S := st.S + m }, m)


/-- Everything a successful non-bound step establishes. -/
theorem nbStep_spec (st : RS) (x dv : Nat) (st' : RS) (m : Nat)
    (h : nbStep st x dv = some (st', m)) :
    rescueAdmitted x st.nav st.c st.S = .ok () ∧ m * st.nav ≤ min dv x * st.S ∧ 0 < m ∧
      st.nav * (st.S + m) ≤ (st.nav + min dv x) * st.S ∧
      st' = { st with nav := st.nav + min dv x, c := st.c + x, S := st.S + m } := by
  unfold nbStep at h
  split at h
  · cases h
  · rename_i hadm
    split at h
    · cases h
    · rename_i m0 hm0
      have ⟨hmv, _⟩ := rescuer_pays_at_least_impaired_price _ _ _ _ hm0
      by_cases hz : m0 = 0
      · simp [hz] at h
      · simp only [hz, ite_false] at h
        split at h
        · cases h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hadm, hmv, Nat.pos_of_ne_zero hz, Decidable.of_not_not hc, rfl⟩

/-- L5-NB: incumbents' floored payout at the exit NAV is not lowered by a non-bound rescue. -/
theorem nb_incumbent_not_lowered (nav S m xe k : Nat) (hS : 0 < S)
    (hl : nav * (S + m) ≤ (nav + xe) * S) :
    k * nav / S ≤ k * (nav + xe) / (S + m) := by
  apply div_le_div_of_cross _ _ _ _ hS
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left k hl

/-- Frame / rise of the non-bound step: the exit NAV reading rises by `min dv x ≤ x`. -/
theorem nb_rise_le (st st' : RS) (x dv m : Nat)
    (h : st' = { st with nav := st.nav + min dv x, c := st.c + x, S := st.S + m }) :
    st'.nav ≤ st.nav + x ∧ st'.b = st.b ∧ st'.e = st.e ∧ st'.neg = st.neg ∧
      st'.c = st.c + x ∧ st'.S = st.S + m ∧ st'.nav = st.nav + min dv x := by
  subst h
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show st.nav + min dv x ≤ st.nav + x
  have := Nat.min_le_right dv x
  omega

theorem nb_shape_preserved (st st' : RS) (x dv m : Nat) (hle : st.nav ≤ st.c)
    (h : st' = { st with nav := st.nav + min dv x, c := st.c + x, S := st.S + m }) :
    st'.nav ≤ st'.c := by
  subst h
  show st.nav + min dv x ≤ st.c + x
  have := Nat.min_le_right dv x
  omega

/-- On a non-bound shape (neutral equity, no backstop, exit NAV ≤ entry NAV) both the rescue
reading and the exit reading at neutral worse-equity are the E3 NAV itself. -/
theorem nb_readings_eq (st : RS) (he : st.e = 0) (hn : st.neg = false) (hb : st.b = 0)
    (hle : st.nav ≤ st.c) :
    st.readings = (st.nav, st.nav) ∧ st.readingsAt 0 false = (st.nav, st.nav) := by
  obtain ⟨c, nav, e, neg, b, S⟩ := st
  simp only at he hn hb hle
  subst he hn hb
  simp [RS.readings, RS.readingsAt, boundReadings, netOfBackstop]
  omega

end Percolator.RescueMath
