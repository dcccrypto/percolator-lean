/-
  Percolator.BondMath
  **M3 — Capacity bonds: the mezzanine tranche of a bound vault (pure `Nat` kernel).**

  Port of Percolator V2.2 `percolator-prog/src/bond_v20.rs` (`tranche_split3`, `bond_impaired`,
  `vault_value_worse`, `junior_withdraw_allowed3`, `resolved_junior_surplus3`,
  `resolved_bond_value`, `bond_shares_for_deposit`, `bond_atoms_for_redemption`,
  `bond_claim_after_redemption`, `bond_impairment`, `bond_coupon_split`, `coupon_pay_from_leg`,
  `bond_withdraw_lock_ok`, `bond_cooldown_elapsed`, the cover split of `draw_step3` and
  `recover3`) and the value logic of its call sites in `v16_program.rs` (tag 97 junior
  withdraw, tag 108 bond deposit, tag 110 bond exit Live/Resolved), proved against the DRAFT
  statements `port-notes/STATEMENTS-M3-bonds.md` (Parts A–F; Part G ties belong to the later
  satellite and wait for the independent statement review).

  Model: `V` vault value, `Cs` senior claim, `K` bond claim (`c_b_atoms`: deposits + settled
  coupons − redeemed slices), `B` bond shares. The split is
  `senior = min V Cs`, `bond = min (V − senior) K`, `junior = V − senior − bond`.

  Builds on M1 (`Percolator.TrancheMath`, two-way split `(min V C, V − min V C)`), which is not
  in this module's base commit: the two-way facts used here are re-derived and the reduction
  to the two-way split is proved (`two_way_reductions`).

  ## SPEC DEPARTURE
  1. **A third (mezzanine) tranche inside one vault (the departure the brief names).** Toly's
     `PercolatorVault` has ONE flat share class, zero strategist. M3 adds capacity bonds between
     the Earn seniors and the creator junior: losses hit junior → bonds → seniors
     (`loss_order`), gains go seniors → bonds (up to `K`) → junior (`layers_monotone`,
     `recover3_order`). Bond exits are also gated by a cooldown and an open-interest lock, so
     bond holders do NOT get a Thm-4a-style can_always_withdraw (Part F: exact refusal set OF
     THE FIVE-GUARD KERNEL `bondExitLive_eq_none_iff`, counter-witness
     `bond_exit_refused_while_solvent(_tied)`, recovery `lock_passes_when_flat`,
     `bond_exit_recovery(_partial)`).
     *Live-exit refusals the kernel omits* (tag 110 Live, review fix 1): `shares == 0`; mode
     neither Live nor Resolved; D-1 price lag; harvest pending; `nav < c_eff`; undrawn deficit;
     the G9 BACKSTOP outstanding (draw-halt input = senior draw + backstop in Live, GH#561);
     token accounts/balance; the post-move A4 check; and the ENGINE FLAT-LP REQUIREMENT
     (`withdraw_not_atomic` refuses any LP portfolio with an active leg: one dust position
     against the vault LP blocks every Live bond exit WITH A POSITIVE PAYOUT, security review
     M-3, accepted; Rust guards it behind `if payout != 0`, so a zero-payout exit skips it and
     burns the shares for nothing) — the main Live liveness departure. Further Live refusals
     (Gemini review): matured permissionless-resolve, the `lev_nav_flow` NAV sample,
     `shares > B` / `B == 0`, `payout > u64::MAX`; the Rust-faithful set is
     `bondExitLiveRust_eq_none_iff` in `Percolator.BondMathGfix` (F1x below is exact for
     payout > 0, `bondExitLiveRust_agrees_full`, and conservative at payout 0). The extended model `bondExitLiveFull`
     (`bondExitLiveFull_eq_none_iff`, `live_exit_refused_backstop`,
     `live_exit_refused_active_leg`, `bondExitLiveFull_reduces`) carries the backstop, lag,
     harvest, nav, deficit and active-leg guards; mode / token / A4 stay out (refusal-only).
     *Resolved escape* (review fix 2): `resolved_escape`, `resolved_escape_admits`,
     `resolved_escape_witness` — in Resolved there is no OI lock, no flat-LP guard and no
     backstop halt; refusals are exactly cooldown, senior draw outstanding, not terminal-flat,
     residual/stray pending, authority, slippage; the payout never exceeds the claim slice.
     With the single `source_domain` pot modelled (F5p `bondExitResolvedPot_eq_none_iff`,
     `Percolator.BondMathGfix`) a non-zero payout is ALSO refused when the chosen pot is short,
     and the senior-draw restore can lock the escape out for good (`resolved_lockout`); both
     are finding F-M3-RES (`resolved_split_pot_deadlock`; world level in
     `Percolator.BondVault.g4c_split_pot_refused`).
     *Why:* V2.2 Phase-4 product (bond capital raises growth capacity; coupon paid from the LP
     fee leg, at most half of a leg).
     *Spec-compliant alternative (documented, not adopted):* separate flat `PercolatorVault`
     instances per risk class, no waterfall inside one vault; bond capital would be an
     ordinary flat LP position, no priority, no OI lock.
  2. **No bond dead shares (V2.2 behaviour kept).** `bond_shares_for_deposit` mints 1:1 at
     `B = 0`, ignoring `K` and the bond value. This is sound only under the reachable-state
     invariant `B = 0 ↔ K = 0` (`genesis_invariant_run`), and a DONATION cannot move the bond
     price `K / B` at all (`donation_cannot_move_bond_price`): the bond layer is capped by its
     claim, so the ERC-4626 donation lever does not exist for bonds. The claim is about
     donations ONLY (review fix 4): rounding at the current price is bounded by one share's
     worth (`deposit_rounding_bound`, C8), and a SOLE holder can ratchet `K / B` ×≈1.5 per
     deposit/exit cycle via the floored slice (`sole_holder_ratchet_witness`, `ratchet_cycle`;
     finding F-M3-R: later depositors then lose < K/B atoms each to rounding; severity RAISED
     after the Gemini review: within the tag-108 cap `K ≤ cap/3 ≤ (Cs+j)/6` the ratchet is a
     ~25% victim skim plus a DoS of every deposit below one share's worth, bootstrapping from a
     deposit of 5 (`Percolator.BondMathGfix` C7c; `seats/m3-gfix/FINDINGS.md` #4; owner
     decision open). Spec-compliant alternative: bond dead shares / a minimum B.
  3. **Rust edge mismatches proved, not hidden.** (a) the unconditional junior-floor form
     `V − a ≥ Cs + K + floor` is FALSE for `junior_withdraw_allowed3` (counter-example in Part
     D) — the true form is `junior_withdraw3_preserves_other_layers` / `..._whole_when_moving`;
     (b) `bond_impaired` is false at `K = 0` even with the senior impaired (`bond_impaired_iff`);
     (c) tag 108 mints at the effective value but checks impairment at the worse value — proved
     equal to `K` (`deposit_prices_at_claim`); (d) tag 110 pays at the worse value but removes
     the slice of `K` — the stayers are still not diluted (`bond_exit_worse_price`).

  Core-invariant ties (conservation `C+I+R+S+F = V ≤ T_actual`, isolation/footprint, insurance
  entitlement, can_always_withdraw Thm 4a/4b) are Part G, proved over an abstract footprint
  model in `Percolator.BondVault` (compiled satellite not done). The kernel facts they rest on are here:
  payouts never exceed the claim slices removed (`exit_payout_le_slice`, trace
  `exit_payouts_le_slices`, `bond_payouts_bounded`; C5 `bond_principal_conservation` is only a
  ledger identity), each M3 op changes exactly one tranche layer (`bond_deposit_layer_exact`,
  `bond_exit_layer_exact`, `junior_withdraw3_preserves_other_layers`) and the senior layer is
  independent of `K` (`two_way_reductions`).

  STRICTLY PURE KERNEL LEAN: no `sorry`, no custom axioms, no `native_decide`/`bv_decide`,
  no heartbeat bumps. Headline theorems print `[propext, Classical.choice, Quot.sound]` at most.
-/
import Percolator.Verify.T6ShareMath

namespace Percolator.BondMath

/-- Basis-point denominator (`BPS` in `vault_lp_v18.rs`). -/
def BPS : Nat := 10_000

/-! ===========================================================================
    SECTION 0: arithmetic helpers (proved)
    =========================================================================== -/

/-- Floors of a sum lose at most one unit. -/
theorem floor_add_bounds (a c B : Nat) (hB : 0 < B) :
    a / B + c / B ≤ (a + c) / B ∧ (a + c) / B ≤ a / B + c / B + 1 := by
  have ha := Nat.div_add_mod a B
  have hc := Nat.div_add_mod c B
  have hal := Nat.mod_lt a hB
  have hcl := Nat.mod_lt c hB
  have hs := Nat.div_add_mod (a + c) B
  have hsl := Nat.mod_lt (a + c) hB
  generalize a / B = qa at *
  generalize c / B = qc at *
  generalize (a + c) / B = qs at *
  generalize a % B = ra at *
  generalize c % B = rc at *
  generalize (a + c) % B = rs at *
  constructor
  · apply Nat.le_of_not_lt; intro hcon
    have : qs + 1 ≤ qa + qc := hcon
    have h1 : B * (qs + 1) ≤ B * (qa + qc) := Nat.mul_le_mul_left B this
    rw [Nat.mul_add, Nat.mul_add] at h1; omega
  · apply Nat.le_of_not_lt; intro hcon
    have : qa + qc + 2 ≤ qs := hcon
    have h1 : B * (qa + qc + 2) ≤ B * qs := Nat.mul_le_mul_left B this
    rw [Nat.mul_add, Nat.mul_add] at h1; omega

/-- A pro-rata slice never exceeds the whole: `sh ≤ B → sh * x / B ≤ x`. -/
theorem slice_le (sh B x : Nat) (h : sh ≤ B) : sh * x / B ≤ x :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm B x, Nat.mul_comm sh x]; exact Nat.mul_le_mul_left x h)

/-- Full slice: `B * x / B = x` for `0 < B`. -/
theorem slice_full (B x : Nat) (hB : 0 < B) : B * x / B = x := by
  rw [Nat.mul_comm]; exact Nat.mul_div_cancel x hB

/-- A strict slice of a positive amount is strictly smaller: `sh < B → 0 < x → sh * x / B < x`. -/
theorem slice_lt (sh B x : Nat) (h : sh < B) (hx : 0 < x) : sh * x / B < x := by
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm x B]
  exact Nat.mul_lt_mul_of_pos_right h hx

/-- **Slice-gap lemma** (used for impaired bond exits): for `b < K`, `sh ≤ B`, `0 < B`, the
    claim slice exceeds the value payout by at most the impairment:
    `sh*K/B − sh*b/B ≤ K − b`. -/
theorem slice_gap (sh B b K : Nat) (hB : 0 < B) (hsh : sh ≤ B) (hbK : b < K) :
    sh * K / B ≤ sh * b / B + (K - b) := by
  by_cases hfull : sh = B
  · subst hfull; rw [slice_full _ _ hB, slice_full _ _ hB]; omega
  · have hlt : sh < B := by omega
    have hsplit : sh * K = sh * b + sh * (K - b) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h1 := (floor_add_bounds (sh * b) (sh * (K - b)) B hB).2
    have h2 := slice_lt sh B (K - b) hlt (by omega)
    rw [hsplit]; omega

/-- Monotonicity of a pro-rata slice in the amount. -/
theorem slice_mono (sh B x y : Nat) (h : x ≤ y) : sh * x / B ≤ sh * y / B :=
  Nat.div_le_div_right (Nat.mul_le_mul_left sh h)

/-! ===========================================================================
    PART A: three-way waterfall
    =========================================================================== -/

/-- Senior layer `min V Cs`. -/
def sen (V Cs : Nat) : Nat := min V Cs
/-- Bond layer `min (V − senior) K`. -/
def bnd (V Cs K : Nat) : Nat := min (V - sen V Cs) K
/-- Junior residual `V − senior − bond`. -/
def jun (V Cs K : Nat) : Nat := V - sen V Cs - bnd V Cs K

/-- `tranche_split3` (Rust): `(senior, bond, junior)`. -/
def split3 (V Cs K : Nat) : Nat × Nat × Nat := (sen V Cs, bnd V Cs K, jun V Cs K)

/-- The M1 two-way split `(min V C, V − min V C)` (Rust `tranche_split`). -/
def split (V C : Nat) : Nat × Nat := (min V C, V - min V C)

/-- **A1 `split3_conservation`**: senior + bond + junior = V exactly. -/
theorem split3_conservation (V Cs K : Nat) : sen V Cs + bnd V Cs K + jun V Cs K = V := by
  simp only [jun, bnd, sen]; omega

/-- **A2 `split3_bounds`**. -/
theorem split3_bounds (V Cs K : Nat) :
    sen V Cs ≤ Cs ∧ bnd V Cs K ≤ K ∧ sen V Cs ≤ V ∧ bnd V Cs K ≤ V - sen V Cs := by
  simp only [bnd, sen]; omega

/-- **A3 `junior_pos_all_whole`**: any junior value means seniors AND bonds are whole. -/
theorem junior_pos_all_whole (V Cs K : Nat) (h : 0 < jun V Cs K) :
    sen V Cs = Cs ∧ bnd V Cs K = K := by
  simp only [jun, bnd, sen] at *; omega

/-- **A4 `bond_short_junior_zero`**. -/
theorem bond_short_junior_zero (V Cs K : Nat) (h : bnd V Cs K < K) : jun V Cs K = 0 := by
  simp only [jun, bnd, sen] at *; omega

/-- **A5 `senior_short_rest_zero`**. -/
theorem senior_short_rest_zero (V Cs K : Nat) (h : sen V Cs < Cs) :
    bnd V Cs K = 0 ∧ jun V Cs K = 0 := by
  simp only [jun, bnd, sen] at *; omega

/-- **A6 `loss_order`** (exact): a loss `L ≤ V` is absorbed junior first, then bonds, then
    seniors. -/
theorem loss_order (V Cs K L : Nat) (hL : L ≤ V) :
    jun (V - L) Cs K = jun V Cs K - L ∧
    bnd (V - L) Cs K = bnd V Cs K - (L - jun V Cs K) ∧
    sen (V - L) Cs = sen V Cs - (L - jun V Cs K - bnd V Cs K) := by
  simp only [jun, bnd, sen]; omega

/-- **A7 `layers_monotone`**: every layer is monotone in the vault value. -/
theorem layers_monotone (V V' Cs K : Nat) (h : V ≤ V') :
    sen V Cs ≤ sen V' Cs ∧ bnd V Cs K ≤ bnd V' Cs K ∧ jun V Cs K ≤ jun V' Cs K := by
  simp only [jun, bnd, sen]; omega

/-- **A8 `two_way_reductions`**: (a) with no bonds the split IS the two-way split (I-T8);
    (b) the senior layer is the two-way senior for EVERY `K` and bonds are carved out of the
    two-way junior; (c) senior + bond is the two-way senior layer of the combined claim. -/
theorem two_way_reductions (V Cs K : Nat) :
    split3 V Cs 0 = ((split V Cs).1, 0, (split V Cs).2) ∧
    sen V Cs = (split V Cs).1 ∧ bnd V Cs K + jun V Cs K = (split V Cs).2 ∧
    sen V Cs + bnd V Cs K = min V (Cs + K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [split3, split, jun, bnd, sen]
  · rfl
  · simp only [split, jun, bnd, sen]; omega
  · simp only [bnd, sen]; omega

/-- **A9 `draw3_cover_order`**: the explicit three-layer cover split of `draw_step3`. -/
def draw3Cover (deficit surplus drawable K : Nat) : Nat × Nat :=
  let sub := min (min deficit surplus) drawable
  let bondIn := min surplus K
  let jc := min sub (surplus - bondIn)
  (jc, sub - jc)

theorem draw3_cover_order (deficit surplus drawable K : Nat) :
    let sub := min (min deficit surplus) drawable
    let r := draw3Cover deficit surplus drawable K
    r.1 + r.2 = sub ∧ r.1 ≤ surplus - min surplus K ∧ r.2 ≤ min surplus K ∧
    (0 < r.2 → r.1 = surplus - min surplus K) := by
  simp only [draw3Cover]; omega

/-- **A10 `recover3_order`**: `recover3` (seniors' booked outstanding restored first). Returns
    `(Cs', out')`; the split is `split3 V Cs' K`. -/
def recover3 (V Cs out : Nat) : Nat × Nat :=
  let toS := min (V - Cs) out
  (Cs + toS, out - toS)

theorem recover3_order (V Cs out K : Nat) :
    let r := recover3 V Cs out
    r.1 + r.2 = Cs + out ∧
    (0 < bnd V r.1 K + jun V r.1 K → r.2 = 0) ∧ (0 < r.2 → sen V r.1 = V) := by
  show _ ∧ _ ∧ _
  simp only [recover3, jun, bnd, sen]
  refine ⟨by omega, fun h => by omega, fun h => by omega⟩

-- Part A non-vacuity / Rust unit tests
example : split3 1_000 800 150 = (800, 150, 50) := by decide
example : split3 880 800 150 = (800, 80, 0) := by decide
example : split3 700 800 150 = (700, 0, 0) := by decide
example : 0 < jun 1_000 800 150 ∧ bnd 880 800 150 < 150 ∧ sen 700 800 < 800 := by decide
example : draw3Cover 120 200 1_000 150 = (50, 70) := by decide
example : draw3Cover 150 100 1_000 200 = (0, 100) := by decide
example : recover3 1_150 850 50 = (900, 0) ∧ split3 1_150 900 200 = (900, 200, 50) := by decide
example : recover3 1_000 850 50 = (900, 0) ∧ split3 1_000 900 200 = (900, 100, 0) := by decide
example : recover3 860 850 50 = (860, 40) := by decide

/-! ===========================================================================
    PART B: impaired / worse-price / resolved value
    =========================================================================== -/

/-- `bond_impaired`: the bond layer is below its claim. -/
def bondImpaired (V Cs K : Nat) : Bool := decide (bnd V Cs K < K)

/-- **B1 `bond_impaired_iff`**. (MISMATCH M-7: false at `K = 0` even if seniors are impaired.) -/
theorem bond_impaired_iff (V Cs K : Nat) :
    bondImpaired V Cs K = true ↔ (V < Cs + K ∧ 0 < K) := by
  unfold bondImpaired; rw [decide_eq_true_iff]; simp only [bnd, sen]; omega

example : bondImpaired 5 10 0 = false ∧ 5 < 10 := by decide  -- M-7 witness

/-- **B2 `impaired_antitone`**. -/
theorem impaired_antitone (V V' Cs K : Nat) (h : V ≤ V') (hi : bondImpaired V' Cs K = true) :
    bondImpaired V Cs K = true := by
  rw [bond_impaired_iff] at *; omega

/-- `vault_value_worse` (E-1): positive worse equity counts at most the LP value at the effective
    price; a negative one is a (saturating) deficit out of the pots. -/
def vaultValueWorse (navH lpEff : Nat) (w : Int) : Nat :=
  if 0 ≤ w then navH + min lpEff w.toNat else navH - w.natAbs

/-- `vault_value_net_of_backstop` (saturating). -/
def netOfBackstop (x bs : Nat) : Nat := x - bs

/-- **B3 `vault_value_worse_le`**: the worse value never exceeds the effective value
    `nav + lp`, equals it when the worse equity covers the LP value, and backstop netting is
    monotone — so `v_worse_net ≤ v_net` at every call site. -/
theorem vault_value_worse_le (navH lpEff : Nat) (w : Int) (bs : Nat) :
    vaultValueWorse navH lpEff w ≤ navH + lpEff ∧
    ((0 ≤ w ∧ (lpEff : Int) ≤ w) → vaultValueWorse navH lpEff w = navH + lpEff) ∧
    netOfBackstop (vaultValueWorse navH lpEff w) bs ≤ netOfBackstop (navH + lpEff) bs := by
  unfold vaultValueWorse netOfBackstop
  by_cases hw : 0 ≤ w
  · simp only [hw, ↓reduceIte, true_and]
    refine ⟨by omega, fun h => ?_, by omega⟩
    have : lpEff ≤ w.toNat := by omega
    omega
  · simp only [hw, ↓reduceIte, false_and, false_implies, true_and]
    omega

example : vaultValueWorse 1_000 300 200 = 1_200 ∧ vaultValueWorse 1_000 300 400 = 1_300 ∧
    vaultValueWorse 1_000 0 (-400) = 600 ∧ vaultValueWorse 100 0 (-400) = 0 := by decide

/-- **B4 `deposit_prices_at_claim`** (tag 108, MISMATCH M-3): the mint reads the bond layer at
    the effective value `V` while impairment is checked at the worse value `Vw ≤ V`; whenever the
    deposit is admitted the layer it prices at is exactly `K`. -/
theorem deposit_prices_at_claim (Vw V Cs K : Nat) (hle : Vw ≤ V)
    (hni : bondImpaired Vw Cs K = false) : bnd V Cs K = K := by
  have : ¬ (Vw < Cs + K ∧ 0 < K) := by
    rw [← bond_impaired_iff]; simp [hni]
  simp only [bnd, sen]; omega

/-- `resolved_bond_value` / `resolved_junior_surplus3` (terminal, physical backing `P`). -/
def resolvedBondValue (P Cs K : Nat) : Nat := bnd P Cs K
def resolvedJuniorSurplus3 (P Cs K : Nat) : Nat := jun P Cs K

/-- **B5 `resolved_value`**: the bond is paid only after the seniors and ahead of the junior;
    the junior receives anything only when every bond is whole. -/
theorem resolved_value (P Cs K : Nat) :
    resolvedBondValue P Cs K + resolvedJuniorSurplus3 P Cs K + min P Cs = P ∧
    resolvedBondValue P Cs K ≤ K ∧
    (0 < resolvedJuniorSurplus3 P Cs K → resolvedBondValue P Cs K = K) ∧
    resolvedBondValue P Cs K = min (P - min P Cs) K := by
  refine ⟨?_, ?_, fun h => ?_, rfl⟩ <;>
    simp only [resolvedBondValue, resolvedJuniorSurplus3, jun, bnd, sen] at * <;> omega

example : resolvedJuniorSurplus3 1_000 600 300 = 100 ∧ resolvedBondValue 800 600 300 = 200 := by
  decide

/-- `bond_impairment` (the informational mirror). -/
def bondImpairment (V Cs K : Nat) : Nat := K - bnd V Cs K

/-- **B6 `impairment_mirror`**. -/
theorem impairment_mirror (V Cs K : Nat) :
    bondImpairment V Cs K + bnd V Cs K = K ∧
    (bondImpairment V Cs K = 0 ↔ bondImpaired V Cs K = false) := by
  unfold bondImpaired; rw [decide_eq_false_iff_not]
  simp only [bondImpairment, bnd, sen]; omega

example : bondImpairment 1_000 900 200 = 100 := by decide

/-! ===========================================================================
    PART C: bond share math, principal conservation, donation-proof price
    =========================================================================== -/

/-- `bond_shares_for_deposit`: genesis (`B = 0`) mints 1:1 (no dead shares, SPEC DEPARTURE 2);
    a zero bond value with shares outstanding fails closed; else `floor(a * B / bv)`. -/
def bondMint (a B bv : Nat) : Option Nat :=
  if B = 0 then some a else if bv = 0 then none else some (a * B / bv)

/-- `bond_atoms_for_redemption`: `floor(sh * bv / B)`; `B = 0` or `sh > B` fail closed. -/
def bondRedeem (sh B bv : Nat) : Option Nat :=
  if B = 0 ∨ B < sh then none else some (sh * bv / B)

/-- `bond_claim_after_redemption`: `K − floor(sh * K / B)`. -/
def claimAfter (K sh B : Nat) : Option Nat :=
  if B = 0 ∨ B < sh then none else some (K - sh * K / B)

theorem bondRedeem_ok (sh B bv : Nat) (hB : 0 < B) (h : sh ≤ B) :
    bondRedeem sh B bv = some (sh * bv / B) := by
  unfold bondRedeem; simp only [show ¬(B = 0 ∨ B < sh) by omega, ↓reduceIte]

theorem bondMint_ok (a B bv : Nat) (hB : 0 < B) (hbv : 0 < bv) :
    bondMint a B bv = some (a * B / bv) := by
  unfold bondMint; simp only [show B ≠ 0 by omega, show bv ≠ 0 by omega, ↓reduceIte]

/-- **C1 `bond_mint_no_dilution`** (`kani_g7_bond_deposit_no_dilution`). -/
theorem bond_mint_no_dilution (a B bv : Nat) (_hB : 0 < B) (hbv : 0 < bv) :
    a * B / bv * bv ≤ a * B ∧ bv * (B + a * B / bv) ≤ (bv + a) * B :=
  Percolator.Verify.T6.lp_mint_le_prorata a B bv hbv

/-- **C1s `bond_deposit_layer_exact`** (strengthened, state level): into a whole tranche a
    deposit of `a` raises ONLY the bond layer, by exactly `a`; seniors and junior keep their
    value, and the incumbents' value per share never drops. -/
theorem bond_deposit_layer_exact (V Cs K B a m : Nat) (hwhole : Cs + K ≤ V) (hB : 0 < B)
    (hK : 0 < K) (hm : bondMint a B K = some m) :
    sen (V + a) Cs = sen V Cs ∧ bnd (V + a) Cs (K + a) = K + a ∧
    jun (V + a) Cs (K + a) = jun V Cs K ∧ bnd V Cs K = K ∧ K * (B + m) ≤ (K + a) * B := by
  rw [bondMint_ok a B K hB hK] at hm
  cases hm
  refine ⟨?_, ?_, ?_, ?_, (bond_mint_no_dilution a B K hB hK).2⟩ <;>
    simp only [jun, bnd, sen] <;> omega

/-- **C2 `bond_redeem_le_prorata`**. -/
theorem bond_redeem_le_prorata (sh B bv p : Nat) (h : bondRedeem sh B bv = some p) :
    p * B ≤ sh * bv ∧ p ≤ bv ∧ bv * (B - sh) ≤ (bv - p) * B := by
  unfold bondRedeem at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h; subst h
    exact Percolator.Verify.T6.lp_redeem_le_prorata sh B bv (by omega) (by omega)

/-- **C2s `bond_exit_layer_exact`**: a bond exit priced at the current bond layer `b` pays
    `p = floor(sh*b/B)`, removes `floor(sh*K/B)` from the claim, and changes ONLY the bond layer,
    by exactly `p` — whole or impaired. Seniors and junior keep their value. -/
theorem bond_exit_layer_exact (V Cs K B sh : Nat) (hB : 0 < B) (hsh : sh ≤ B) :
    sen (V - sh * bnd V Cs K / B) Cs = sen V Cs ∧
    bnd (V - sh * bnd V Cs K / B) Cs (K - sh * K / B) = bnd V Cs K - sh * bnd V Cs K / B ∧
    jun (V - sh * bnd V Cs K / B) Cs (K - sh * K / B) = jun V Cs K := by
  have h1 := slice_le sh B (bnd V Cs K) hsh
  have h2 := slice_le sh B K hsh
  have h3 : bnd V Cs K = K → sh * bnd V Cs K / B = sh * K / B := fun h => by rw [h]
  have h4 : bnd V Cs K < K → sh * K / B ≤ sh * bnd V Cs K / B + (K - bnd V Cs K) :=
    slice_gap sh B _ K hB hsh
  have h5 : bnd V Cs K = 0 → sh * bnd V Cs K / B = 0 := fun h => by rw [h]; simp
  generalize sh * bnd V Cs K / B = p at *
  generalize sh * K / B = sl at *
  simp only [jun, bnd, sen] at *
  omega

/-- **C2w `bond_exit_worse_price`** (tag 110 Live, MISMATCH M-4): the exit is priced at the worse
    value `Vw ≤ V` while the claim slice is the full `floor(sh*K/B)`. The payout is no larger than
    at `V`, the stayers' bond value per share never drops, and seniors/junior are not hurt. -/
theorem bond_exit_worse_price (Vw V Cs K B sh : Nat) (hB : 0 < B) (hsh : sh ≤ B) (hle : Vw ≤ V) :
    sh * bnd Vw Cs K / B ≤ sh * bnd V Cs K / B ∧
    bnd V Cs K * (B - sh) ≤ bnd (V - sh * bnd Vw Cs K / B) Cs (K - sh * K / B) * B ∧
    sen (V - sh * bnd Vw Cs K / B) Cs = sen V Cs ∧
    jun V Cs K ≤ jun (V - sh * bnd Vw Cs K / B) Cs (K - sh * K / B) := by
  have hpw : sh * bnd Vw Cs K / B ≤ sh * bnd V Cs K / B :=
    slice_mono sh B _ _ (layers_monotone Vw V Cs K hle).2.1
  have hex := bond_exit_layer_exact V Cs K B sh hB hsh
  have hsub : V - sh * bnd V Cs K / B ≤ V - sh * bnd Vw Cs K / B := Nat.sub_le_sub_left hpw V
  have hmono := layers_monotone _ _ Cs (K - sh * K / B) hsub
  have hmono2 := (layers_monotone (V - sh * bnd Vw Cs K / B) V Cs K (Nat.sub_le _ _)).1
  have hT6 := (Percolator.Verify.T6.lp_redeem_le_prorata sh B (bnd V Cs K) hB hsh).2.2
  refine ⟨hpw, ?_, ?_, ?_⟩
  · refine Nat.le_trans hT6 (Nat.mul_le_mul_right B ?_)
    rw [← hex.2.1]; exact hmono.2.1
  · exact Nat.le_antisymm hmono2 (by rw [← hex.1]; exact hmono.1)
  · rw [← hex.2.2]; exact hmono.2.2

/-- **C3a `bond_roundtrip_no_profit` (incumbent)**: into a whole, non-empty tranche, deposit `a`
    and immediately redeem every minted share at the post-deposit bond layer: payout ≤ `a`. -/
theorem bond_roundtrip_no_profit (V Cs K B a m : Nat) (hB : 0 < B) (hK : 0 < K)
    (hwhole : Cs + K ≤ V) (hm : bondMint a B K = some m) :
    ∃ p, bondRedeem m (B + m) (bnd (V + a) Cs (K + a)) = some p ∧ p ≤ a := by
  have hl := bond_deposit_layer_exact V Cs K B a m hwhole hB hK hm
  rw [bondMint_ok a B K hB hK] at hm
  cases hm
  rw [hl.2.1, bondRedeem_ok _ _ _ (Nat.lt_of_lt_of_le hB (Nat.le_add_right _ _))
    (Nat.le_add_left _ _)]
  exact ⟨_, rfl, Percolator.Verify.T6.lp_roundtrip_no_profit a B K hB hK⟩

/-- **C3b `bond_roundtrip_no_profit` (genesis)**: `B = 0`, `K = 0`, `a > 0` (zero mint refused):
    mint `a` shares 1:1, redeem them all at the post-deposit layer: payout ≤ `a`. -/
theorem bond_roundtrip_genesis (V Cs a : Nat) (ha : 0 < a) :
    bondMint a 0 0 = some a ∧
    ∃ p, bondRedeem a a (bnd (V + a) Cs a) = some p ∧ p ≤ a := by
  refine ⟨rfl, _, bondRedeem_ok _ _ _ ha (Nat.le_refl a), ?_⟩
  rw [Nat.mul_div_cancel_left _ ha]
  exact (split3_bounds (V + a) Cs a).2.1

/-- **C4 `claim_after_redemption`**: per-share claim of the stayers never drops; a full exit
    empties the claim; a partial exit of a positive claim leaves it positive. -/
theorem claim_after_redemption (K sh B K' : Nat) (h : claimAfter K sh B = some K') :
    K * (B - sh) ≤ K' * B ∧ (sh = B → K' = 0) ∧ (sh < B → 0 < K → 0 < K') := by
  unfold claimAfter at h
  split at h
  · exact absurd h (by simp)
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    refine ⟨(Percolator.Verify.T6.lp_redeem_le_prorata sh B K (by omega) (by omega)).2.2,
      fun he => ?_, fun hlt hK => ?_⟩
    · subst he; rw [slice_full _ _ (by omega)]; omega
    · have := slice_lt sh B K hlt hK; omega

/-! ### C5 — bond principal conservation and the genesis invariant over op traces -/

/-- Bond tranche ledger with flow accumulators (deposits, slices, coupons, minted, burned). -/
structure BT where
  K : Nat
  B : Nat
  dep : Nat
  sl : Nat
  cp : Nat
  mnt : Nat
  brn : Nat
  deriving DecidableEq, Repr

/-- The claim-moving operations: tag 108 deposit, tag 110 exit, coupon settlement. -/
inductive BondOp
  | deposit (a : Nat)
  | exit (sh : Nat)
  | coupon (x : Nat)
  deriving DecidableEq, Repr

/-- One admitted step (Rust guards: zero mint refused; exit needs `0 < B`, `sh ≤ B`; a coupon
    settles only on a non-empty claim, `t.c_b_atoms > 0`). -/
def BondOp.step : BondOp → BT → Option BT
  | .deposit a, t =>
      match bondMint a t.B t.K with
      | none => none
      | some m => if m = 0 then none else
          some { t with K := t.K + a, B := t.B + m, dep := t.dep + a, mnt := t.mnt + m }
  | .exit sh, t =>
      if t.B = 0 ∨ t.B < sh then none else
        some { t with K := t.K - sh * t.K / t.B, B := t.B - sh,
                      sl := t.sl + sh * t.K / t.B, brn := t.brn + sh }
  | .coupon x, t =>
      if t.K = 0 ∧ 0 < x then none else some { t with K := t.K + x, cp := t.cp + x }

def runB : List BondOp → BT → Option BT
  | [], t => some t
  | o :: os, t => match o.step t with
    | none => none
    | some t' => runB os t'

theorem step_conserves (o : BondOp) (t t' : BT) (h : o.step t = some t') :
    t'.K + t'.sl + t.dep + t.cp = t.K + t.sl + t'.dep + t'.cp ∧
    t'.B + t'.brn + t.mnt = t.B + t.brn + t'.mnt := by
  cases o with
  | deposit a =>
    simp only [BondOp.step] at h
    split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · simp only [Option.some.injEq] at h; subst h; simp only; omega
  | exit sh =>
    simp only [BondOp.step] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h; simp only
      have := slice_le sh t.B t.K (by omega)
      omega
  | coupon x =>
    simp only [BondOp.step] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h; subst h; constructor <;> simp only <;> omega

/-- **C5 `bond_principal_conservation`** (LEDGER IDENTITY of the `K`/`B` accumulators, not a
    value bound; payouts are bounded by C5p / C5t `exit_payouts_le_slices`): over any admitted
    trace,
    `K_final + Σ slices = K_0 + Σ deposits + Σ coupons` and
    `B_final + Σ burned = B_0 + Σ minted` (accumulators start anywhere; from zero they are the
    exact sums). -/
theorem bond_principal_conservation (os : List BondOp) :
    ∀ t t', runB os t = some t' →
      t'.K + t'.sl + t.dep + t.cp = t.K + t.sl + t'.dep + t'.cp ∧
      t'.B + t'.brn + t.mnt = t.B + t.brn + t'.mnt := by
  induction os with
  | nil => intro t t' h; simp only [runB, Option.some.injEq] at h; subst h; omega
  | cons o os ih =>
    intro t t' h
    simp only [runB] at h
    split at h
    · exact absurd h (by simp)
    · rename_i t1 h1
      have a := step_conserves o t t1 h1
      have b := ih t1 t' h
      omega

/-- Reachable-state invariant (MISMATCH M-1): no shares iff no claim. -/
def GenInv (t : BT) : Prop := t.B = 0 ↔ t.K = 0

theorem step_genInv (o : BondOp) (t t' : BT) (hi : GenInv t) (h : o.step t = some t') :
    GenInv t' := by
  unfold GenInv at *
  cases o with
  | deposit a =>
    simp only [BondOp.step] at h
    split at h
    · exact absurd h (by simp)
    · rename_i m hm
      split at h
      · exact absurd h (by simp)
      · rename_i hm0
        simp only [Option.some.injEq] at h; subst h; simp only
        unfold bondMint at hm
        by_cases hB : t.B = 0
        · simp only [hB, ↓reduceIte, Option.some.injEq] at hm; omega
        · omega
  | exit sh =>
    simp only [BondOp.step] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h; simp only
      by_cases he : sh = t.B
      · subst he; rw [slice_full _ _ (by omega)]; omega
      · have := slice_lt sh t.B t.K (by omega) (by omega)
        omega
  | coupon x =>
    simp only [BondOp.step] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h; subst h; simp only
      obtain ⟨hi1, hi2⟩ := hi
      constructor <;> intro h' <;> omega

/-- **C5b `genesis_invariant_run`**: every admitted trace from an empty tranche keeps
    `B = 0 ↔ K = 0`, so the 1:1 genesis mint (which ignores `K`) never prices against a stale
    claim. -/
theorem genesis_invariant_run (os : List BondOp) :
    ∀ t t', GenInv t → runB os t = some t' → GenInv t' := by
  induction os with
  | nil => intro t t' hi h; simp only [runB, Option.some.injEq] at h; subst h; exact hi
  | cons o os ih =>
    intro t t' hi h
    simp only [runB] at h
    split at h
    · exact absurd h (by simp)
    · rename_i t1 h1
      exact ih t1 t' (step_genInv o t t1 hi h1) h

-- C5 non-vacuity: a genesis deposit, coupon, partial exit, full exit.
example : runB [.deposit 1_000, .coupon 10, .exit 400, .exit 600] ⟨0, 0, 0, 0, 0, 0, 0⟩ =
    some ⟨0, 0, 1_000, 1_010, 10, 1_000, 1_000⟩ := by decide
example : GenInv ⟨0, 0, 0, 0, 0, 0, 0⟩ := by unfold GenInv; decide

/-! ### C6 — sequential exits -/

/-- Run bond exits sequentially at a fixed senior claim; each pays its pro-rata share of the
    CURRENT bond layer. Returns `(paid, V', K', B')`. -/
def exitsRun (Cs : Nat) : List Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | [], V, K, B => some (0, V, K, B)
  | sh :: rest, V, K, B =>
      if B = 0 ∨ B < sh then none else
        match exitsRun Cs rest (V - sh * bnd V Cs K / B) (K - sh * K / B) (B - sh) with
        | none => none
        | some (P, V', K', B') => some (sh * bnd V Cs K / B + P, V', K', B')

/-- **C6 `sequential_exits_solvent`**: total paid + final bond layer = initial bond layer
    exactly; senior and junior values are untouched at the end. -/
theorem sequential_exits_solvent (Cs : Nat) (shs : List Nat) :
    ∀ V K B P V' K' B', exitsRun Cs shs V K B = some (P, V', K', B') →
      P + bnd V' Cs K' = bnd V Cs K ∧ sen V' Cs = sen V Cs ∧ jun V' Cs K' = jun V Cs K := by
  induction shs with
  | nil =>
    intro V K B P V' K' B' h
    simp only [exitsRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; omega
  | cons sh rest ih =>
    intro V K B P V' K' B' h
    simp only [exitsRun] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hc
      split at h
      · exact absurd h (by simp)
      · rename_i P1 V1 K1 B1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have hx := bond_exit_layer_exact V Cs K B sh (by omega) (by omega)
        have hr := ih _ _ _ _ _ _ _ h1
        have hp := slice_le sh B (bnd V Cs K) (by omega)
        omega

example : exitsRun 800 [50, 50] 880 150 100 = some (80, 800, 0, 0) := by decide

/-! ### C7 — donations cannot move the bond price -/

/-- **C7 `donation_cannot_move_bond_price`**: the bond layer never exceeds its claim whatever is
    donated; into a whole tranche a donation goes ENTIRELY to the junior, so the bond share price
    `K / B` (and every mint against it) is unchanged. -/
theorem donation_cannot_move_bond_price (V Cs K B a d : Nat) :
    bnd (V + d) Cs K ≤ K ∧
    (Cs + K ≤ V →
      sen (V + d) Cs = sen V Cs ∧ bnd (V + d) Cs K = bnd V Cs K ∧
      jun (V + d) Cs K = jun V Cs K + d ∧
      bondMint a B (bnd (V + d) Cs K) = bondMint a B (bnd V Cs K)) := by
  refine ⟨(split3_bounds (V + d) Cs K).2.1, fun hw => ?_⟩
  have hb : bnd (V + d) Cs K = bnd V Cs K := by simp only [bnd, sen]; omega
  refine ⟨by simp only [sen]; omega, hb, by simp only [jun, bnd, sen]; omega, by rw [hb]⟩

/-! ### C5p / C5t — payout ≤ slice (the substantive conservation fact; C5 is a ledger identity) -/

/-- **C5p `exit_payout_le_slice`** (review fix 3): a bond exit priced at ANY reading `V` (the
    effective value, the Live worse value `Vw`, or the Resolved physical backing) pays at most the
    slice `floor(sh*K/B)` of the claim it removes. No hypothesis is needed (stronger than the
    review's `sh ≤ B → 0 < B → …`): the bond layer never exceeds `K`. -/
theorem exit_payout_le_slice (V Cs K B sh : Nat) : sh * bnd V Cs K / B ≤ sh * K / B :=
  slice_mono sh B _ _ (split3_bounds V Cs K).2.1

/-- C5p at the admitted-redemption level (`bond_atoms_for_redemption`), Live worse price and
    Resolved physical reading. -/
theorem exit_payout_le_slice_redeem (V Cs K B sh p : Nat)
    (h : bondRedeem sh B (bnd V Cs K) = some p) :
    p ≤ sh * K / B ∧ p ≤ bnd V Cs K := by
  unfold bondRedeem at h
  split at h
  · exact absurd h (by simp)
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    exact ⟨exit_payout_le_slice V Cs K B sh, slice_le sh B _ (by omega)⟩

theorem exit_payout_le_slice_resolved (P Cs K B sh : Nat) :
    sh * resolvedBondValue P Cs K / B ≤ sh * K / B := exit_payout_le_slice P Cs K B sh

/-- Bond tranche with vault value, payout and slice accumulators (trace model for C5t). -/
structure BX where
  V : Nat
  K : Nat
  B : Nat
  paid : Nat
  sl : Nat
  dep : Nat
  cp : Nat
  deriving DecidableEq, Repr

/-- Ops for C5t: deposit (priced at `K`, B4), coupon settlement (only on `K > 0`), and an exit of
    `sh` shares priced at the reading `V − w` (any discount `w`: the worse price, a lagged mark,
    anything ≤ the current value). -/
inductive BondOpX
  | deposit (a : Nat)
  | coupon (x : Nat)
  | exit (sh w : Nat)
  deriving DecidableEq, Repr

def BondOpX.step (Cs : Nat) : BondOpX → BX → Option BX
  | .deposit a, t =>
      match bondMint a t.B t.K with
      | none => none
      | some m => if m = 0 then none else
          some { t with V := t.V + a, K := t.K + a, B := t.B + m, dep := t.dep + a }
  | .coupon x, t =>
      if t.K = 0 ∧ 0 < x then none else some { t with K := t.K + x, cp := t.cp + x }
  | .exit sh w, t =>
      if t.B = 0 ∨ t.B < sh then none else
        some { t with V := t.V - sh * bnd (t.V - w) Cs t.K / t.B, K := t.K - sh * t.K / t.B,
                      B := t.B - sh, paid := t.paid + sh * bnd (t.V - w) Cs t.K / t.B,
                      sl := t.sl + sh * t.K / t.B }

def runX (Cs : Nat) : List BondOpX → BX → Option BX
  | [], t => some t
  | o :: os, t => match o.step Cs t with
    | none => none
    | some t' => runX Cs os t'

theorem stepX_spec (Cs : Nat) (o : BondOpX) (t t' : BX) (h : o.step Cs t = some t') :
    t'.paid + t.sl ≤ t.paid + t'.sl ∧
    t'.K + t'.sl + t.dep + t.cp = t.K + t.sl + t'.dep + t'.cp := by
  cases o with
  | deposit a =>
    simp only [BondOpX.step] at h
    split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · simp only [Option.some.injEq] at h; subst h; simp only; omega
  | coupon x =>
    simp only [BondOpX.step] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq] at h; subst h; simp only; omega
  | exit sh w =>
    simp only [BondOpX.step] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h; simp only
      have h1 := exit_payout_le_slice (t.V - w) Cs t.K t.B sh
      have h2 := slice_le sh t.B t.K (by omega)
      omega

/-- **C5t `exit_payouts_le_slices`** (review fix 3, trace form): over any admitted trace of
    deposits, coupon settlements and exits priced at arbitrary readings ≤ the current value,
    `Σ payouts ≤ Σ slices`, and the claim ledger identity holds alongside. -/
theorem exit_payouts_le_slices (Cs : Nat) (os : List BondOpX) :
    ∀ t t', runX Cs os t = some t' →
      t'.paid + t.sl ≤ t.paid + t'.sl ∧
      t'.K + t'.sl + t.dep + t.cp = t.K + t.sl + t'.dep + t'.cp := by
  induction os with
  | nil => intro t t' h; simp only [runX, Option.some.injEq] at h; subst h; omega
  | cons o os ih =>
    intro t t' h
    simp only [runX] at h
    split at h
    · exact absurd h (by simp)
    · rename_i t1 h1
      have a := stepX_spec Cs o t t1 h1
      have b := ih t1 t' h
      omega

/-- C5t corollary from zero accumulators: bond holders as a class never take out more than
    `K_0 + Σ deposits + Σ coupons − K_final`. -/
theorem bond_payouts_bounded (Cs : Nat) (os : List BondOpX) (V K B : Nat) (t' : BX)
    (h : runX Cs os ⟨V, K, B, 0, 0, 0, 0⟩ = some t') :
    t'.paid + t'.K ≤ K + t'.dep + t'.cp := by
  have := exit_payouts_le_slices Cs os _ t' h
  simp only at this; omega

/-! ### C8 — deposit rounding bound and the sole-holder K/B ratchet (finding F-M3-R) -/

/-- **C8 `deposit_rounding_bound`** (review fix 4): an incumbent-tranche deposit mints
    `m = floor(a*B/K)` shares, so the depositor's rounding shortfall is strictly less than one
    share's worth: `m*K ≤ a*B < (m+1)*K`. -/
theorem deposit_rounding_bound (a B K m : Nat) (hB : 0 < B) (hK : 0 < K)
    (hm : bondMint a B K = some m) : m * K ≤ a * B ∧ a * B < (m + 1) * K := by
  rw [bondMint_ok a B K hB hK] at hm
  cases hm
  have h := Nat.div_add_mod (a * B) K
  have hl := Nat.mod_lt (a * B) hK
  generalize a * B = N at *
  generalize N / K = q at *
  generalize N % K = r at *
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q K]
  generalize K * q = kq at *
  omega

/-- C8 is tight in the sense of the finding: one ratchet cycle from `B = 1, K = 2` (deposit
    `2K−1 = 3` mints one share; exit one share removes the floored slice 2) leaves `B = 1, K = 3`
    (K/B × 1.5); the stayer keeps the ceiling. -/
theorem sole_holder_ratchet_witness :
    runB [.deposit 3, .exit 1] ⟨2, 1, 0, 0, 0, 0, 0⟩ = some ⟨3, 1, 3, 2, 0, 1, 1⟩ := by decide

/-- Iterated: four cycles take `K/B` from 2 to 9 (2 → 3 → 4 → 6 → 9) with one share outstanding throughout. -/
theorem sole_holder_ratchet_four :
    (runB [.deposit 3, .exit 1, .deposit 5, .exit 1, .deposit 7, .exit 1, .deposit 11, .exit 1]
      ⟨2, 1, 0, 0, 0, 0, 0⟩).map (fun t => (t.K, t.B)) = some (9, 1) := by decide

/-- General ratchet cycle (sole holder, `B = 1`, `K ≥ 1`): depositing `2K − 1` mints exactly one
    share, and exiting it leaves `B = 1` with claim `K' = (3K−1) − floor((3K−1)/2)`, so
    `2K' ≥ 3K − 1` (K/B grows ×≈1.5 per cycle). -/
theorem ratchet_cycle (K d s c mn br : Nat) (hK : 0 < K) :
    ∃ t', runB [.deposit (2 * K - 1), .exit 1] ⟨K, 1, d, s, c, mn, br⟩ = some t' ∧
      t'.B = 1 ∧ 3 * K - 1 ≤ 2 * t'.K := by
  have hdiv : (2 * K - 1) * 1 / K = 1 := by
    rw [Nat.mul_one]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hm : bondMint (2 * K - 1) 1 K = some 1 := by
    rw [bondMint_ok _ _ _ (by decide) hK, hdiv]
  refine ⟨⟨K + (2 * K - 1) - 1 * (K + (2 * K - 1)) / (1 + 1), 1 + 1 - 1, d + (2 * K - 1),
    s + 1 * (K + (2 * K - 1)) / (1 + 1), c, mn + 1, br + 1⟩, ?_, rfl, ?_⟩
  · simp only [runB, BondOp.step, hm, Nat.one_ne_zero, ↓reduceIte]
    simp only [show ¬ (1 + 1 = 0 ∨ 1 + 1 < 1) by omega, ↓reduceIte]
  · simp only [Nat.one_mul]; omega

/-- A later depositor into the ratcheted tranche (`K = 3, B = 1`) pays 5, gets 1 share, now
    worth `floor(8/2) = 4`: a rounding loss of 1 atom < K/B = 3 (C8 bound). -/
example : bondMint 5 1 3 = some 1 ∧ 1 * (3 + 5) / (1 + 1) = 4 := by decide

-- Part C non-vacuity / Rust unit tests
example : bondMint 100 0 0 = some 100 ∧ bondMint 100 1_000 1_100 = some 90 ∧
    bondMint 100 1_000 0 = none := by decide
example : bondRedeem 500 1_000 1_100 = some 550 ∧ bondRedeem 1_001 1_000 1_100 = none := by decide
example : claimAfter 1_100 1_000 1_000 = some 0 ∧ claimAfter 1_100 333 1_000 = some (1_100 - 366) :=
  by decide
example : bondMint 100 1_000 1_000 = some 100 ∧ bondRedeem 100 1_100 1_100 = some 100 := by decide

/-! ===========================================================================
    PART D: junior withdrawal gate with bonds (tag 97)
    =========================================================================== -/

/-- Non-deprecated `if`-elimination helper (proved, not assumed). -/
theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- `bps_floor`: `(x / B) * b + ((x % B) * b) / B`, fail-closed when `b > B`. -/
def bpsFloor (x b : Nat) : Option Nat :=
  if b > BPS then none else some ((x / BPS) * b + ((x % BPS) * b) / BPS)

/-- `bps_ceil`: the same decomposition plus one when the remainder product is not a multiple. -/
def bpsCeil (x b : Nat) : Option Nat :=
  if b > BPS then none else
    some ((x / BPS) * b + ((x % BPS) * b) / BPS + (if ((x % BPS) * b) % BPS = 0 then 0 else 1))

/-- The Rust decomposition IS the exact floor `x * b / B`. -/
theorem bpsDecomp_floor (x b : Nat) :
    (x / BPS) * b + ((x % BPS) * b) / BPS = x * b / BPS := by
  have hB : 0 < BPS := by decide
  have hx : x * b = BPS * ((x / BPS) * b) + (x % BPS) * b := by
    conv => lhs; rw [← Nat.div_add_mod x BPS]
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [hx, Nat.mul_add_div hB]

theorem bpsFloor_eq (x b : Nat) (hb : b ≤ BPS) : bpsFloor x b = some (x * b / BPS) := by
  unfold bpsFloor
  rw [ite_neg' (by omega), bpsDecomp_floor]

/-- `bps_ceil` is a true ceiling: `x*b ≤ ceil*B < x*b + B`. -/
theorem bpsCeil_spec (x b : Nat) (hb : b ≤ BPS) :
    ∃ c, bpsCeil x b = some c ∧ x * b ≤ c * BPS ∧ c * BPS < x * b + BPS := by
  have hB : 0 < BPS := by decide
  refine ⟨_, by unfold bpsCeil; rw [ite_neg' (by omega)], ?_⟩
  have hx : x * b = BPS * ((x / BPS) * b) + (x % BPS) * b := by
    conv => lhs; rw [← Nat.div_add_mod x BPS]
    rw [Nat.add_mul, Nat.mul_assoc]
  have hr := Nat.div_add_mod ((x % BPS) * b) BPS
  have hrlt := Nat.mod_lt ((x % BPS) * b) hB
  generalize (x / BPS) * b = q at hx ⊢
  generalize (x % BPS) * b = r at hx hr hrlt ⊢
  generalize x * b = xb at hx ⊢
  generalize r / BPS = rq at hr ⊢
  generalize r % BPS = rm at hr hrlt ⊢
  subst hx
  generalize BPS = B at *
  generalize hQ : B * q = Bq at *
  generalize hR : B * rq = Brq at *
  by_cases h0 : rm = 0
  · simp only [h0, ite_true, Nat.add_zero] at hr ⊢
    simp only [Nat.add_mul, Nat.mul_comm q B, Nat.mul_comm rq B, hQ, hR]
    omega
  · simp only [h0, ite_false]
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_comm q B, Nat.mul_comm rq B, hQ, hR]
    omega

theorem bpsCeil_some_le (x b c : Nat) (h : bpsCeil x b = some c) : b ≤ BPS := by
  unfold bpsCeil at h; split at h
  · exact absurd h (by simp)
  · omega

/-- `junior_withdraw_allowed3` (exact V2.2 port): seniors covered by the pots alone, then
    `amount + ceil-floor ≤` the THREE-way junior residual. -/
def juniorWithdrawAllowed3 (V Cs K cover a fbps : Nat) : Bool :=
  if cover < Cs then false else
    match bpsCeil Cs fbps with
    | none => false
    | some fl => decide (a + fl ≤ jun V Cs K)

/-- M1's exact V2.2 two-way gate `junior_withdraw_allowed`. -/
def juniorWithdrawAllowedV22 (V C backing a fbps : Nat) : Bool :=
  if backing < C then false else
    match bpsCeil C fbps with
    | none => false
    | some fl => decide (a + fl ≤ (split V C).2)

theorem allowed3_unfold (V Cs K cover a fbps : Nat)
    (h : juniorWithdrawAllowed3 V Cs K cover a fbps = true) :
    Cs ≤ cover ∧ ∃ fl, bpsCeil Cs fbps = some fl ∧ a + fl ≤ jun V Cs K := by
  unfold juniorWithdrawAllowed3 at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · rename_i fl hfl
      exact ⟨by omega, fl, hfl, of_decide_eq_true h⟩

/-- **D1 `junior_withdraw3_preserves_other_layers`**: an admitted junior withdrawal of `a`
    takes value ONLY from the junior layer (senior and bond layers are unchanged), leaves at
    least the ceil-floor in the junior, and the seniors are covered by the pots. -/
theorem junior_withdraw3_preserves_other_layers (V Cs K cover a fbps : Nat)
    (h : juniorWithdrawAllowed3 V Cs K cover a fbps = true) :
    a ≤ jun V Cs K ∧ sen (V - a) Cs = sen V Cs ∧ bnd (V - a) Cs K = bnd V Cs K ∧
    jun (V - a) Cs K = jun V Cs K - a ∧ Cs ≤ cover ∧
    ∃ fl, bpsCeil Cs fbps = some fl ∧ Cs * fbps ≤ fl * BPS ∧ fl ≤ jun (V - a) Cs K := by
  obtain ⟨hc, fl, hfl, hle⟩ := allowed3_unfold V Cs K cover a fbps h
  obtain ⟨c, hc', hlo, _⟩ := bpsCeil_spec Cs fbps (bpsCeil_some_le _ _ _ hfl)
  rw [hc'] at hfl; simp only [Option.some.injEq] at hfl; subst hfl
  have hcons := split3_conservation V Cs K
  have hb := split3_bounds V Cs K
  have hs : sen (V - a) Cs = sen V Cs := by simp only [jun, bnd, sen] at *; omega
  have hbd : bnd (V - a) Cs K = bnd V Cs K := by simp only [jun, bnd, sen] at *; omega
  have hj : jun (V - a) Cs K = jun V Cs K - a := by simp only [jun, bnd, sen] at *; omega
  exact ⟨by omega, hs, hbd, hj, hc, c, hc', hlo, by omega⟩

/-- **D1b `junior_withdraw3_whole_when_moving`**: whenever the gate admits a withdrawal that
    moves money or carries a positive floor, seniors AND bonds are whole and
    `V − a ≥ Cs + K + floor`. -/
theorem junior_withdraw3_whole_when_moving (V Cs K cover a fbps fl : Nat)
    (h : juniorWithdrawAllowed3 V Cs K cover a fbps = true) (hfl : bpsCeil Cs fbps = some fl)
    (hpos : 0 < a + fl) :
    sen V Cs = Cs ∧ bnd V Cs K = K ∧ Cs + K + fl ≤ V - a := by
  obtain ⟨_, fl', hfl', hle⟩ := allowed3_unfold V Cs K cover a fbps h
  rw [hfl] at hfl'; cases hfl'
  have hw := junior_pos_all_whole V Cs K (by omega)
  have hcons := split3_conservation V Cs K
  omega

/-- MISMATCH M-6: the unconditional floor form is FALSE for the V2.2 gate — a zero-amount,
    zero-floor withdrawal is admitted while the bonds are impaired. -/
example : juniorWithdrawAllowed3 5 5 10 5 0 0 = true ∧ ¬ (5 + 10 + 0 ≤ 5 - 0) := by decide

/-- **D2 `two_way_reduction`**: with no bond claim the gate IS M1's V2.2 gate. -/
theorem junior_gate_two_way_reduction (V Cs cover a fbps : Nat) :
    juniorWithdrawAllowed3 V Cs 0 cover a fbps = juniorWithdrawAllowedV22 V Cs cover a fbps := by
  have : jun V Cs 0 = (split V Cs).2 := by simp only [split, jun, bnd, sen]; omega
  simp only [juniorWithdrawAllowed3, juniorWithdrawAllowedV22, this]

/-- **D3 `gate_antitone_in_bond_claim`**: a larger bond claim (Rust passes the upper bound
    `claim_upper_bound_at(now) ≥ K`) or a larger gated amount (`amount + cushion_locked`) only
    tightens the gate. -/
theorem gate_antitone (V Cs K K' cover a a' fbps : Nat) (hK : K ≤ K') (ha : a ≤ a')
    (h : juniorWithdrawAllowed3 V Cs K' cover a' fbps = true) :
    juniorWithdrawAllowed3 V Cs K cover a fbps = true := by
  obtain ⟨hc, fl, hfl, hle⟩ := allowed3_unfold V Cs K' cover a' fbps h
  have hj : jun V Cs K' ≤ jun V Cs K := by simp only [jun, bnd, sen]; omega
  unfold juniorWithdrawAllowed3
  rw [ite_neg' (by omega), hfl]
  exact decide_eq_true (by omega)

-- Part D non-vacuity / Rust unit tests
example : juniorWithdrawAllowed3 2_000 1_000 0 1_000 900 1_000 = true := by decide
example : juniorWithdrawAllowed3 2_000 1_000 500 1_000 401 1_000 = false := by decide
example : juniorWithdrawAllowed3 2_000 1_000 500 1_000 400 1_000 = true := by decide
example : juniorWithdrawAllowed3 2_000 1_000 0 1_000 800 1_000 =
    juniorWithdrawAllowedV22 2_000 1_000 1_000 800 1_000 := by decide
example : bpsCeil 1_000 1_000 = some 100 := by decide

/-! ===========================================================================
    PART E: coupon leg arithmetic (tag 78)
    =========================================================================== -/

/-- `BOND_COUPON_MAX_LEG_BPS`. -/
def COUPON_MAX_LEG_BPS : Nat := 5_000

/-- `bond_coupon_split`: `coupon = min(due, floor(avail * 5000 / 1e4))`, `rest = avail − coupon`.
    (`bps_floor(_, 5000)` never fails, so Rust's `unwrap_or(0)` is dead code.) -/
def bondCouponSplit (avail due : Nat) : Nat × Nat :=
  let cap := (bpsFloor avail COUPON_MAX_LEG_BPS).getD 0
  (min due cap, avail - min due cap)

/-- **E1 `coupon_split`**: the coupon is paid only from the fee leg, never more than half of it,
    never more than what is due, and coupon + rest = leg exactly. -/
theorem coupon_split (avail due : Nat) :
    (bondCouponSplit avail due).1 + (bondCouponSplit avail due).2 = avail ∧
    (bondCouponSplit avail due).1 ≤ due ∧
    (bondCouponSplit avail due).1 = min due (avail * COUPON_MAX_LEG_BPS / BPS) ∧
    2 * (bondCouponSplit avail due).1 ≤ avail := by
  have hcap : bpsFloor avail COUPON_MAX_LEG_BPS = some (avail * COUPON_MAX_LEG_BPS / BPS) :=
    bpsFloor_eq _ _ (by decide)
  have hhalf : 2 * (avail * COUPON_MAX_LEG_BPS / BPS) ≤ avail := by
    unfold COUPON_MAX_LEG_BPS BPS; omega
  simp only [bondCouponSplit, hcap, Option.getD_some]
  generalize avail * COUPON_MAX_LEG_BPS / BPS = c at *
  exact ⟨by omega, by omega, trivial, by omega⟩

/-- `coupon_pay_from_leg`: `(coupon, rest, R − coupon)`; the claim `K` is not an input. -/
def couponPayFromLeg (avail R : Nat) : Nat × Nat × Nat :=
  ((bondCouponSplit avail R).1, (bondCouponSplit avail R).2, R - (bondCouponSplit avail R).1)

/-- **E2 `coupon_pay_from_leg`**: the receivable falls by exactly the coupon paid. -/
theorem coupon_pay_from_leg (avail R : Nat) :
    (couponPayFromLeg avail R).2.2 + (couponPayFromLeg avail R).1 = R ∧
    (couponPayFromLeg avail R).1 + (couponPayFromLeg avail R).2.1 = avail := by
  have := coupon_split avail R
  simp only [couponPayFromLeg]; omega

/-- `coupon_settle_in` (GH#571), Nat model. Returns `(x, rem')`. (MISMATCH: Rust's
    `u64::try_from(num % denom)` can fail only for `denom > 2^64`; production
    `denom = 1e4 * 78.84e6 < 2^40`.) -/
def couponSettle (K U rem rate dslots : Nat) (isOpen : Bool) (bv year denom : Nat) :
    Option (Nat × Nat) :=
  if !isOpen then some (0, rem) else if denom = 0 then none else
    let num := min K bv * rate * min dslots year + rem
    let cap := (K - U) * rate * year / denom
    if num / denom > cap - U then some (cap - U, 0) else some (num / denom, num % denom)

/-- **E3 `coupon_settle_cap`**: a settlement never pushes the meter `U` above its cap (if it was
    within it), never accrues more than the floored interval coupon, and nothing accrues with the
    gate closed. -/
theorem coupon_settle_cap (K U rem rate dslots : Nat) (isOpen : Bool) (bv year denom x rem' : Nat)
    (h : couponSettle K U rem rate dslots isOpen bv year denom = some (x, rem')) :
    (isOpen = false → x = 0 ∧ rem' = rem) ∧
    (isOpen = true →
      U + x ≤ max ((K - U) * rate * year / denom) U ∧
      x ≤ (min K bv * rate * min dslots year + rem) / denom ∧ rem' < denom) := by
  unfold couponSettle at h
  cases isOpen with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨fun _ => ⟨h.1.symm, h.2.symm⟩, fun h' => absurd h' (by simp)⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨fun h' => absurd h' (by simp), fun _ => ?_⟩
    split at h
    · exact absurd h (by simp)
    · rename_i hd
      split at h
      · rename_i hgt
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by omega, by omega, by omega⟩
      · rename_i hgt
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by omega, Nat.le_refl _, Nat.mod_lt _ (by omega)⟩

-- Part E non-vacuity / Rust unit tests
example : bondCouponSplit 100 30 = (30, 70) ∧ bondCouponSplit 100 300 = (50, 50) ∧
    bondCouponSplit 101 300 = (50, 51) := by decide
example : couponPayFromLeg 100 300 = (50, 50, 250) := by decide
example : couponSettle 1_000 0 0 800 10 true 1_000 100 1_000_000 = some (8, 0) := by decide
example : couponSettle 1_000 0 7 800 10 false 1_000 100 1_000_000 = some (0, 7) := by decide

/-! ===========================================================================
    PART F: bond exit liveness (tag 110) — DEPARTURE from Thm 4a/4b
    =========================================================================== -/

/-- `bond_withdraw_lock_ok`: capacity after the exit must cover max-side OI and the LP's own
    effective inventory; growth off (`none`) passes only with nothing open. -/
def lockOk (nAfter : Option Nat) (oiL oiS lpEff : Nat) : Bool :=
  match nAfter with
  | some n => decide (max (max oiL oiS) lpEff ≤ n)
  | none => decide (max (max oiL oiS) lpEff = 0)

/-- u64 ceiling for the saturating cooldown add. -/
def U64MAX : Nat := 2 ^ 64 - 1

/-- `bond_cooldown_elapsed`: `now ≥ request.saturating_add(cooldown)`. -/
def cooldownElapsed (now req cd : Nat) : Bool := decide (min (req + cd) U64MAX ≤ now)

/-- The tag-110 Live admission of one exit with payout `p` (draw halt, cooldown, slippage,
    OI lock, engine liquidity `free`). -/
def bondExitLive (now req cd draw p minOut free : Nat) (nAfter : Option Nat)
    (oiL oiS lpEff : Nat) : Option Nat :=
  if cooldownElapsed now req cd = false then none
  else if draw ≠ 0 then none
  else if p < minOut then none
  else if lockOk nAfter oiL oiS lpEff = false then none
  else if free < p then none
  else some p

/-- **F1 `bondExitLive_eq_none_iff`**: the five-guard KERNEL exit is refused EXACTLY for one of
    its five reasons (nothing else refuses IN THIS KERNEL), and otherwise pays `p`. The real
    tag-110 Live handler refuses on more: extended model F1x `bondExitLiveFull_eq_none_iff`
    below, Rust-faithful F1r `bondExitLiveRust_eq_none_iff` in `Percolator.BondMathGfix`. -/
theorem bondExitLive_eq_none_iff (now req cd draw p minOut free : Nat) (nAfter : Option Nat)
    (oiL oiS lpEff : Nat) :
    (bondExitLive now req cd draw p minOut free nAfter oiL oiS lpEff = none ↔
      (cooldownElapsed now req cd = false ∨ draw ≠ 0 ∨ p < minOut ∨
        lockOk nAfter oiL oiS lpEff = false ∨ free < p)) ∧
    (bondExitLive now req cd draw p minOut free nAfter oiL oiS lpEff = none ∨
      bondExitLive now req cd draw p minOut free nAfter oiL oiS lpEff = some p) := by
  unfold bondExitLive
  cases hc : cooldownElapsed now req cd <;> cases hl : lockOk nAfter oiL oiS lpEff <;>
    by_cases h2 : draw = 0 <;> by_cases h3 : p < minOut <;> by_cases h5 : free < p <;>
    simp [h2, h3, h5]

/-- **F2 `lock_passes_when_flat`**: with no open interest and a flat LP the lock passes for every
    capacity reading (growth on or off); with a capacity number it is exactly `need ≤ n`. -/
theorem lock_passes_when_flat (nAfter : Option Nat) (oiL oiS lpEff n : Nat) :
    (max (max oiL oiS) lpEff = 0 → lockOk nAfter oiL oiS lpEff = true) ∧
    (lockOk (some n) oiL oiS lpEff = true ↔ max (max oiL oiS) lpEff ≤ n) := by
  refine ⟨fun h => ?_, by simp [lockOk]⟩
  cases nAfter <;> simp [lockOk, h]

/-- **F3 `bond_exit_refused_while_solvent`** (the DEPARTURE counter-witness): a whole tranche, an
    elapsed cooldown, no senior draw, a payout within the slippage bound and within engine
    liquidity — and the exit is still refused (the OI lock binds). So Thm 4a's
    can_always_withdraw does NOT hold for bond holders. -/
theorem bond_exit_refused_while_solvent :
    ∃ (V Cs K now req cd p minOut free n oiL : Nat),
      bondImpaired V Cs K = false ∧ cooldownElapsed now req cd = true ∧ minOut ≤ p ∧
      p ≤ free ∧ bondExitLive now req cd 0 p minOut free (some n) oiL 0 0 = none :=
  ⟨1_200, 1_000, 200, 9_000, 0, 9_000, 100, 0, 1_000, 50, 100, by decide, by decide,
    by decide, by decide, by decide⟩

/-- **F4 `bond_exit_recovery`**: the cooldown, once elapsed, stays elapsed; and an exit refused
    only by the lock is admitted (paying the same `p`) once OI and LP inventory are flat. -/
theorem bond_exit_recovery (now now' req cd draw p minOut free : Nat) (nAfter' : Option Nat)
    (hle : now ≤ now')
    (hc : cooldownElapsed now req cd = true) (hd : draw = 0) (hp : minOut ≤ p) (hf : p ≤ free) :
    cooldownElapsed now' req cd = true ∧
    bondExitLive now' req cd draw p minOut free nAfter' 0 0 0 = some p := by
  have hc' : cooldownElapsed now' req cd = true := by
    simp only [cooldownElapsed, decide_eq_true_eq] at *; omega
  refine ⟨hc', ?_⟩
  have hl : lockOk nAfter' 0 0 0 = true := (lock_passes_when_flat nAfter' 0 0 0 0).1 (by simp)
  unfold bondExitLive
  rw [hc', hl]
  simp only [Bool.true_eq_false, ↓reduceIte, hd, ne_eq, not_true_eq_false,
    show ¬ p < minOut by omega, show ¬ free < p by omega]

/-- **F3t** (review optional, strengthening of F3): the counter-witness with the payout TIED to
    the tranche, `p = floor(sh * bnd V Cs K / B)` (a real exit, not a free number). -/
theorem bond_exit_refused_while_solvent_tied :
    ∃ (V Cs K B sh now req cd minOut free n oiL : Nat),
      sh ≤ B ∧ bondImpaired V Cs K = false ∧ cooldownElapsed now req cd = true ∧
      minOut ≤ sh * bnd V Cs K / B ∧ sh * bnd V Cs K / B ≤ free ∧
      bondExitLive now req cd 0 (sh * bnd V Cs K / B) minOut free (some n) oiL 0 0 = none :=
  ⟨1_200, 1_000, 200, 200, 100, 9_000, 0, 9_000, 0, 1_000, 50, 100, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- **F4p** (review optional, generalisation of F4): recovery does not need a fully flat market;
    once max-side OI and LP inventory fit the post-exit capacity (`need ≤ n`) the exit passes. -/
theorem bond_exit_recovery_partial (now req cd draw p minOut free n oiL oiS lpEff : Nat)
    (hc : cooldownElapsed now req cd = true) (hd : draw = 0) (hp : minOut ≤ p) (hf : p ≤ free)
    (hn : max (max oiL oiS) lpEff ≤ n) :
    bondExitLive now req cd draw p minOut free (some n) oiL oiS lpEff = some p := by
  have hl : lockOk (some n) oiL oiS lpEff = true := (lock_passes_when_flat (some n) oiL oiS lpEff n).2.mpr hn
  unfold bondExitLive
  rw [hc, hl]
  simp only [Bool.true_eq_false, ↓reduceIte, hd, ne_eq, not_true_eq_false,
    show ¬ p < minOut by omega, show ¬ free < p by omega]

/-! ### F1x — the extended Live model (review fix 1): the guards the five-guard kernel omits -/

/-- Draw-halt input of tag 110: senior draw outstanding plus, in Live ONLY, the G9 backstop
    (`backstop_halt = if live { backstop } else { 0 }`, GH#561). -/
def drawHaltInput (live : Bool) (sd bs : Nat) : Nat := sd + (if live then bs else 0)

/-- Extra tag-110 Live guards outside the kernel: D-1 price lag, harvest pending,
    `nav < c_eff`, undrawn deficit, and the number of active legs on the vault LP portfolio
    (`withdraw_not_atomic` is flat-only, security review M-3). -/
structure LiveGuards where
  lagged : Bool
  harvestPending : Bool
  navLtCeff : Bool
  undrawnDeficit : Bool
  activeLegs : Nat
  deriving DecidableEq, Repr

def LiveGuards.clear (g : LiveGuards) : Bool :=
  !g.lagged && !g.harvestPending && !g.navLtCeff && !g.undrawnDeficit && g.activeLegs == 0

/-- Extended tag-110 Live admission: extra guards, then the kernel with `draw := sd + bs`.
    Out of model (refusal-only): mode, token accounts/balance, the post-move A4 check. -/
def bondExitLiveFull (g : LiveGuards) (now req cd sd bs p minOut free : Nat) (nAfter : Option Nat)
    (oiL oiS lpEff : Nat) : Option Nat :=
  if g.clear = false then none
  else bondExitLive now req cd (drawHaltInput true sd bs) p minOut free nAfter oiL oiS lpEff

/-- **F1x `bondExitLiveFull_eq_none_iff`**: the extended Live exit is refused exactly when a
    modelled guard fails: price lag, harvest pending, `nav < c_eff`, undrawn deficit, an active
    LP leg, cooldown, senior draw OR backstop outstanding, slippage, OI lock, liquidity. -/
theorem bondExitLiveFull_eq_none_iff (g : LiveGuards) (now req cd sd bs p minOut free : Nat)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) :
    (bondExitLiveFull g now req cd sd bs p minOut free nAfter oiL oiS lpEff = none ↔
      (g.lagged = true ∨ g.harvestPending = true ∨ g.navLtCeff = true ∨
        g.undrawnDeficit = true ∨ 0 < g.activeLegs ∨
        cooldownElapsed now req cd = false ∨ sd ≠ 0 ∨ bs ≠ 0 ∨ p < minOut ∨
        lockOk nAfter oiL oiS lpEff = false ∨ free < p)) ∧
    (bondExitLiveFull g now req cd sd bs p minOut free nAfter oiL oiS lpEff = none ∨
      bondExitLiveFull g now req cd sd bs p minOut free nAfter oiL oiS lpEff = some p) := by
  have hk := bondExitLive_eq_none_iff now req cd (drawHaltInput true sd bs) p minOut free nAfter
    oiL oiS lpEff
  have hd : drawHaltInput true sd bs ≠ 0 ↔ (sd ≠ 0 ∨ bs ≠ 0) := by
    simp only [drawHaltInput, ↓reduceIte]; omega
  have hclr : g.clear = false ↔ (g.lagged = true ∨ g.harvestPending = true ∨
      g.navLtCeff = true ∨ g.undrawnDeficit = true ∨ 0 < g.activeLegs) := by
    obtain ⟨l, h, n, u, a⟩ := g
    cases l <;> cases h <;> cases n <;> cases u <;> by_cases ha : a = 0 <;>
      simp [LiveGuards.clear, ha] <;> omega
  unfold bondExitLiveFull
  by_cases hg : g.clear = false
  · simp only [hg, ↓reduceIte]
    exact ⟨iff_of_true trivial (by
      rcases hclr.1 hg with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), Or.inl trivial⟩
  · have hg' : g.clear = true := by simpa using hg
    simp only [hg', Bool.true_eq_false, ↓reduceIte]
    refine ⟨?_, hk.2⟩
    rw [hk.1, hd]
    have hn := mt hclr.2 hg
    simp only [not_or, Bool.not_eq_true, Nat.not_lt] at hn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn
    rw [h1, h2, h3, h4, @or_assoc (sd ≠ 0)]
    simp only [Bool.false_eq_true, false_or, show ¬ 0 < g.activeLegs by omega]

/-- **G3 backstop halt (F1x)**: a Live bond exit is REFUSED while a G9 backstop is outstanding,
    whatever the other readings: bonds can never be paid insurance lent to the LP. -/
theorem live_exit_refused_backstop (g : LiveGuards) (now req cd sd bs p minOut free : Nat)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hbs : 0 < bs) :
    bondExitLiveFull g now req cd sd bs p minOut free nAfter oiL oiS lpEff = none :=
  (bondExitLiveFull_eq_none_iff g now req cd sd bs p minOut free nAfter oiL oiS lpEff).1.mpr
    (by omega)

/-- **Flat-LP requirement (F1x, security review M-3)**: in the F1x model ONE active leg on the
    vault LP, even dust, refuses every Live bond exit. Rust guards `withdraw_not_atomic` behind
    `if payout != 0`, so this is exact only for POSITIVE payouts (F1r
    `live_exit_refused_active_leg_pos`); a zero-payout exit is admitted and burns the shares
    (`live_zero_payout_skips_flat_lp`). -/
theorem live_exit_refused_active_leg (g : LiveGuards) (now req cd sd bs p minOut free : Nat)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hleg : 0 < g.activeLegs) :
    bondExitLiveFull g now req cd sd bs p minOut free nAfter oiL oiS lpEff = none :=
  (bondExitLiveFull_eq_none_iff g now req cd sd bs p minOut free nAfter oiL oiS lpEff).1.mpr
    (by omega)

/-- F1x reduction: with every extra guard clear and no backstop the extended model IS the
    kernel (so F1-F4 are statements about the full model on that domain). -/
theorem bondExitLiveFull_reduces (g : LiveGuards) (now req cd sd p minOut free : Nat)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hg : g.clear = true) :
    bondExitLiveFull g now req cd sd 0 p minOut free nAfter oiL oiS lpEff =
      bondExitLive now req cd sd p minOut free nAfter oiL oiS lpEff := by
  simp only [bondExitLiveFull, hg, Bool.true_eq_false, ↓reduceIte, drawHaltInput, Nat.add_zero]

/-! ### F5 — the Resolved escape (review fix 2) -/

/-- Tag 110 Resolved admission (`bond_withdraw_resolved_core` + the shared prefix): cooldown, the
    draw halt on `drawHaltInput false sd bs` (= `sd`: the backstop is NOT counted in Resolved),
    terminal-flat, residual/stray pending (F-14), backing authority, slippage. NO OI lock, NO
    LP-inventory input, NO active-leg guard. Out of model (refusal-only): source-domain pair,
    token accounts/balance, `vault_pot_principal_withdraw` gates. -/
def bondExitResolved (now req cd sd bs : Nat) (flat residPending authOk : Bool)
    (p minOut : Nat) : Option Nat :=
  if cooldownElapsed now req cd = false then none
  else if drawHaltInput false sd bs ≠ 0 then none
  else if flat = false then none
  else if residPending = true then none
  else if authOk = false then none
  else if p < minOut then none
  else some p

/-- **F5 `resolved_escape`**: (a) the Resolved exit is refused EXACTLY on cooldown, senior draw
    outstanding, not terminal-flat, residual/stray pending, authority mismatch or slippage —
    never on the backstop (the result is independent of `bs`); (b) when admitted it pays `p`;
    (c) priced at the Resolved bond value, `p = floor(sh*resolvedBondValue P Cs K/B)` never
    exceeds the claim slice it removes. -/
theorem resolved_escape (now req cd sd bs bs' : Nat) (flat residPending authOk : Bool)
    (p minOut P Cs K B sh : Nat) :
    (bondExitResolved now req cd sd bs flat residPending authOk p minOut = none ↔
      (cooldownElapsed now req cd = false ∨ sd ≠ 0 ∨ flat = false ∨ residPending = true ∨
        authOk = false ∨ p < minOut)) ∧
    bondExitResolved now req cd sd bs flat residPending authOk p minOut =
      bondExitResolved now req cd sd bs' flat residPending authOk p minOut ∧
    (bondExitResolved now req cd sd bs flat residPending authOk p minOut = none ∨
      bondExitResolved now req cd sd bs flat residPending authOk p minOut = some p) ∧
    sh * resolvedBondValue P Cs K / B ≤ sh * K / B := by
  refine ⟨?_, ?_, ?_, exit_payout_le_slice_resolved P Cs K B sh⟩ <;>
    unfold bondExitResolved <;>
    simp only [drawHaltInput, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
    cases cooldownElapsed now req cd <;> cases flat <;> cases residPending <;> cases authOk <;>
      by_cases h2 : sd = 0 <;> by_cases h3 : p < minOut <;> simp_all

/-- **F5 escape vs Live**: for EVERY Live state (any guards, any backstop, any OI / capacity /
    inventory), once the market is Resolved, terminal-flat, residual-free, authority ok, cooldown
    elapsed, no senior draw and `minOut ≤ p`, the Resolved exit is admitted and pays `p` — none of
    the Live departure guards (OI lock, flat-LP, backstop halt, price lag) can refuse it. -/
theorem resolved_escape_admits (now req cd sd bs p minOut : Nat)
    (hc : cooldownElapsed now req cd = true) (hsd : sd = 0) (hp : minOut ≤ p) :
    bondExitResolved now req cd sd bs true false true p minOut = some p := by
  unfold bondExitResolved
  simp only [hc, hsd, drawHaltInput, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    Nat.add_zero, ne_eq, not_true_eq_false, show ¬ p < minOut by omega]

/-- F5 witness: a state where the Live exit is refused by the backstop, an active LP leg AND the
    OI lock at once, while the Resolved exit with the same cooldown and payout is admitted. -/
theorem resolved_escape_witness :
    ∃ (g : LiveGuards) (now req cd bs p n oiL : Nat),
      0 < bs ∧ 0 < g.activeLegs ∧ lockOk (some n) oiL 0 0 = false ∧
      bondExitLiveFull g now req cd 0 bs p 0 p (some n) oiL 0 0 = none ∧
      bondExitResolved now req cd 0 bs true false true p 0 = some p :=
  ⟨⟨false, false, false, false, 1⟩, 9_000, 0, 9_000, 7, 100, 50, 100,
    by decide, by decide, by decide, by decide, by decide⟩

-- Part F non-vacuity / Rust unit tests
example : lockOk (some 100) 100 40 0 = true ∧ lockOk (some 99) 100 40 0 = false ∧
    lockOk (some 99) 0 0 100 = false ∧ lockOk none 0 0 0 = true ∧ lockOk none 1 0 0 = false := by
  decide
example : cooldownElapsed 9_000 0 9_000 = true ∧ cooldownElapsed 8_999 0 9_000 = false := by decide
example : bondExitLive 9_000 0 9_000 0 100 100 100 (some 0) 0 0 0 = some 100 := by decide

/-! ===========================================================================
    NON-VACUITY: every theorem with hypotheses, instantiated at concrete satisfying values
    =========================================================================== -/

example := slice_gap 400 1_000 80 150 (by decide) (by decide) (by decide)
example := impaired_antitone 870 880 800 150 (by decide) (by decide)
example := deposit_prices_at_claim 1_000 1_100 800 150 (by decide) (by decide)
example := bond_deposit_layer_exact 1_000 800 150 100 30 20 (by decide) (by decide) (by decide)
  (by decide)
example := bond_exit_layer_exact 880 800 150 100 40 (by decide) (by decide)
example := bond_exit_worse_price 860 880 800 150 100 40 (by decide) (by decide) (by decide)
example := bond_roundtrip_no_profit 1_000 800 150 100 30 20 (by decide) (by decide) (by decide)
  (by decide)
example := bond_roundtrip_genesis 1_000 800 50 (by decide)
example := claim_after_redemption 1_100 333 1_000 734 (by decide)
example := bond_principal_conservation [.deposit 1_000, .coupon 10, .exit 400]
  ⟨0, 0, 0, 0, 0, 0, 0⟩ ⟨606, 600, 1_000, 404, 10, 1_000, 400⟩ (by decide)
example := genesis_invariant_run [.deposit 1_000, .exit 1_000] ⟨0, 0, 0, 0, 0, 0, 0⟩
  ⟨0, 0, 1_000, 1_000, 0, 1_000, 1_000⟩ (by unfold GenInv; decide) (by decide)
example := sequential_exits_solvent 800 [50, 50] 880 150 100 80 800 0 0 (by decide)
example := junior_withdraw3_preserves_other_layers 2_000 1_000 500 1_000 400 1_000 (by decide)
example := junior_withdraw3_whole_when_moving 2_000 1_000 500 1_000 400 1_000 100 (by decide)
  (by decide) (by decide)
example := gate_antitone 2_000 1_000 400 500 1_000 300 400 1_000 (by decide) (by decide) (by decide)
example := coupon_settle_cap 1_000 0 0 800 10 true 1_000 100 1_000_000 8 0 (by decide)
example := bond_exit_recovery 9_000 9_500 0 9_000 0 100 100 100 none (by decide) (by decide)
  (by decide) (by decide) (by decide)

example := exit_payout_le_slice_redeem 880 800 150 100 40 32 (by decide)
example := bond_payouts_bounded 800 [.deposit 100, .exit 40 20] 880 150 100
  ⟨942, 190, 126, 38, 60, 100, 0⟩ (by decide)
example := exit_payouts_le_slices 800 [.coupon 0, .exit 40 20] ⟨880, 150, 100, 0, 0, 0, 0⟩
  ⟨856, 90, 60, 24, 60, 0, 0⟩ (by decide)
example := stepX_spec 800 (.exit 40 20) ⟨880, 150, 100, 0, 0, 0, 0⟩ ⟨856, 90, 60, 24, 60, 0, 0⟩
  (by decide)
example := deposit_rounding_bound 5 1 3 1 (by decide) (by decide) (by decide)
example := ratchet_cycle 2 0 0 0 0 0 (by decide)
example := bond_exit_recovery_partial 9_000 0 9_000 0 100 100 100 150 100 40 0 (by decide)
  (by decide) (by decide) (by decide) (by decide)
example := live_exit_refused_backstop ⟨false, false, false, false, 0⟩ 9_000 0 9_000 0 1 100 100 100
  (some 0) 0 0 0 (by decide)
example := live_exit_refused_active_leg ⟨false, false, false, false, 1⟩ 9_000 0 9_000 0 0 100 100
  100 (some 0) 0 0 0 (by decide)
example := bondExitLiveFull_reduces ⟨false, false, false, false, 0⟩ 9_000 0 9_000 0 100 100 100
  (some 0) 0 0 0 (by decide)
example := resolved_escape_admits 9_000 0 9_000 0 5 100 100 (by decide) rfl (by decide)
example : bondExitLiveFull ⟨false, false, false, false, 0⟩ 9_000 0 9_000 0 0 100 100 100 (some 0)
    0 0 0 = some 100 := by decide

end Percolator.BondMath
