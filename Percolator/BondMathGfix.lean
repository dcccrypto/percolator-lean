import Percolator.BondMath

/-!
  Percolator.BondMathGfix
  **M3 — Gemini review fixes (4 Dec 2026, `port-notes/REVIEW-M3-gemini.md`): pure `Nat` kernel.**

  Continues `Percolator.BondMath` (same namespace) with the items the first fix pass
  (commits 83b78e3 / be54a00) did not cover:

  * **F1r** (P0-1 extras): the Rust-faithful tag-110 Live refusal set
    `bondExitLiveRust_eq_none_iff`. Adds `reject_permissionless_resolve_matured_live_view`, the
    `lev_nav_flow_begin` / `lev_nav_flow_end` NAV-flow sample, `shares > b_shares_total` /
    `b_shares_total == 0` (`bond_atoms_for_redemption` → `None`), `payout > u64::MAX`
    (`amount_to_u64`), and the FLAT-LP SUBTLETY: Rust guards `withdraw_not_atomic` (flat-LP and
    engine liquidity) and the A4 check behind `if payout != 0`, so a ZERO-payout exit with active
    legs is admitted and burns the shares for nothing (`live_zero_payout_skips_flat_lp`). F1x
    (`bondExitLiveFull`) is exact on the payout > 0 domain (`bondExitLiveRust_agrees_full`) and
    conservative at payout = 0 (divergence stated, F1x not weakened).
  * **C7c** (P1-2 extras): the sole-holder ratchet is bounded by the tag-108 concentration cap
    (`ratchet_cap_bound`: `3K ≤ cap + 1`, `cap ≤ (Cs + j)/2`), cannot start from `B = 1, K = 1`
    (`coupon_unit_claim_accrues_nothing`), bootstraps from a deposit of 5 (`ratchet_bootstrap`),
    and within the cap is a ~25% victim skim (`ratchet_skim_within_cap`) plus a DoS of every
    deposit below one share's worth (`small_deposit_refused`).
  * **E4 / F-M3-U** (P1-3): the `(K, R, U)` coupon-meter state machine. `U − R` never decreases
    under settle / deposit / pay (`meter_gap_monotone`, `meter_run_gap_monotone`), so once the
    receivable is repaid the phantom `U` stays (`meter_phantom_stuck`) and keeps eating accrual
    headroom (`meter_settle_le_room`, witness `phantom_U_witness`). The E4 ratio lemmas are proved
    (`meter_deposit_ratio`, `meter_exit_ratio`, `meter_full_exit`). Suggested fix modelled
    (`meterPayFixed_clears`).
  * **F5p / F-M3-RES** (P1-4): the Resolved restore of `senior_draw_outstanding` subtracts the
    backstop and is a fixed point after one step (`restore_fixpoint`, `restore_iter_stuck`), so a
    Resolved bond exit can be locked out for good while the bond layer is positive
    (`resolved_lockout`, `resolved_lockout_witness`); the single-pot withdrawal is modelled
    (`bondExitResolvedPot_eq_none_iff`) with the split-pot deadlock
    (`resolved_split_pot_deadlock`).
  * **G3b** (P1-5): tag 78 `bond_coupon_take` reads `draw = senior_draw_outstanding` only, so it
    can pay the coupon receivable while a G9 backstop is outstanding (`tag78_ignores_backstop`,
    `tag78_pays_while_backstop`; the fixed variant refuses, `tag78Fixed_halts`).
  * **C6w** (P2-1): worse-price sequential exits (`sequential_exits_worse_price`):
    `P + b_final + (j_final − j_0) = b_0`, seniors unchanged, junior not decreased.

  ## SPEC DEPARTURE
  Same departure as `Percolator.BondMath` (a mezzanine bond tranche inside one bound vault, loss
  order junior → bonds → seniors, bond exits gated by cooldown / OI lock / flat-LP, so no
  Thm-4a can_always_withdraw for bond holders). This module adds no new departure; it makes the
  existing one exact against the Rust handler and records three V2.2 behaviours as FINDINGS
  (F-M3-U, F-M3-RES, tag-78 backstop) rather than hiding them. The extra Live refusals here are
  further liveness departures from Thm 4a (each refuses a bond exit the spec's flat vault would
  admit). Spec-compliant alternative (documented, not adopted): separate flat `PercolatorVault`
  instances per risk class; for the findings, the Rust fixes listed in
  `seats/m3-gfix/FINDINGS.md`.
  Core-invariant ties stay in `Percolator.BondVault` (G1-G5: conservation `C+I+R+S+F = V`,
  `V ≤ T_actual`, footprint/isolation, insurance untouched, can_always_withdraw departure); the
  facts here are pure kernel facts on the bond tranche's own accumulators (K, B, R, U, sd) and
  move no core bucket.

  STRICTLY PURE KERNEL LEAN: no `sorry`, no custom axioms, no `native_decide`/`bv_decide`, no
  heartbeat bumps. One non-vacuity witness per hypothesised theorem (bottom of file).
-/

namespace Percolator.BondMath

/-! ===========================================================================
    F1r — tag-110 Live, Rust-faithful refusal set (Gemini P0-1 extras)
    =========================================================================== -/

/-- Live guards F1x did not carry: `reject_permissionless_resolve_matured_live_view` and a
    refusal from `lev_nav_flow_begin` / `lev_nav_flow_end` (the #636b NAV-flow sample). -/
structure LiveGuardsR where
  base : LiveGuards
  maturedResolve : Bool
  levNavFail : Bool
  deriving DecidableEq, Repr

/-- Tag 110 Live (`handle_bond_execute_withdraw` + `bond_withdraw_live_core`), payout computed
    in-model as `bond_atoms_for_redemption sh B bv` (`bv` = bond layer at the worse, net-of-backstop
    reading). The flat-LP / engine-liquidity refusal (`withdraw_not_atomic`) applies ONLY when
    `payout ≠ 0` (Rust `if payout != 0`, v16_program.rs ~:43993); `payout > u64::MAX` refuses at
    `amount_to_u64`. Out of model (refusal-only): token accounts / balance, the post-move A4
    check, the mode byte. -/
def bondExitLiveRust (g : LiveGuardsR) (now req cd sd bs sh B bv minOut free : Nat)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) : Option Nat :=
  if sh = 0 then none
  else if cooldownElapsed now req cd = false then none
  else if g.base.lagged = true ∨ g.levNavFail = true then none
  else if drawHaltInput true sd bs ≠ 0 then none
  else if g.maturedResolve = true ∨ g.base.harvestPending = true ∨ g.base.navLtCeff = true ∨
      g.base.undrawnDeficit = true then none
  else match bondRedeem sh B bv with
    | none => none
    | some p =>
      if p < minOut then none
      else if lockOk nAfter oiL oiS lpEff = false then none
      else if p ≠ 0 ∧ (0 < g.base.activeLegs ∨ free < p) then none
      else if U64MAX < p then none
      else some p

/-- **F1r `bondExitLiveRust_eq_none_iff`**: the Rust tag-110 Live exit (modelled guards) is refused
    EXACTLY when: no pending shares, cooldown, price lag, NAV-flow sample, senior draw or backstop
    outstanding, matured-resolve, harvest pending, `nav < c_eff`, undrawn deficit, `B = 0`,
    `B < sh`, slippage, OI lock, (payout ≠ 0 and (an active LP leg or engine liquidity short)), or
    payout above `u64::MAX`; otherwise it pays `floor(sh * bv / B)`. -/
theorem bondExitLiveRust_eq_none_iff (g : LiveGuardsR) (now req cd sd bs sh B bv minOut free : Nat)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) :
    (bondExitLiveRust g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff = none ↔
      (sh = 0 ∨ cooldownElapsed now req cd = false ∨ g.base.lagged = true ∨
        g.levNavFail = true ∨ sd ≠ 0 ∨ bs ≠ 0 ∨ g.maturedResolve = true ∨
        g.base.harvestPending = true ∨ g.base.navLtCeff = true ∨ g.base.undrawnDeficit = true ∨
        B = 0 ∨ B < sh ∨ sh * bv / B < minOut ∨ lockOk nAfter oiL oiS lpEff = false ∨
        (sh * bv / B ≠ 0 ∧ (0 < g.base.activeLegs ∨ free < sh * bv / B)) ∨
        U64MAX < sh * bv / B)) ∧
    (bondExitLiveRust g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff = none ∨
      bondExitLiveRust g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff =
        some (sh * bv / B)) := by
  unfold bondExitLiveRust bondRedeem
  simp only [drawHaltInput, ↓reduceIte]
  generalize sh * bv / B = p
  by_cases h1 : sh = 0
  · simp [h1]
  by_cases h2 : cooldownElapsed now req cd = false
  · simp [h1, h2]
  by_cases h3 : g.base.lagged = true ∨ g.levNavFail = true
  · rcases h3 with h3 | h3 <;> simp [h1, h2, h3]
  simp only [not_or] at h3
  by_cases h4 : sd + bs ≠ 0
  · have : sd ≠ 0 ∨ bs ≠ 0 := by omega
    rcases this with h | h <;> simp [h1, h2, h3, h]
  have hsd : sd = 0 := by omega
  have hbs : bs = 0 := by omega
  by_cases h5 : g.maturedResolve = true ∨ g.base.harvestPending = true ∨
      g.base.navLtCeff = true ∨ g.base.undrawnDeficit = true
  · rcases h5 with h | h | h | h <;> simp [h1, h2, h3, hsd, hbs, h]
  simp only [not_or] at h5
  by_cases h6 : B = 0 ∨ B < sh
  · rcases h6 with h | h <;> simp [h1, h2, h3, hsd, hbs, h5, h]
  simp only [not_or] at h6
  by_cases h7 : p < minOut
  · simp [h1, h2, h3, hsd, hbs, h5, h6, h7]
  by_cases h8 : lockOk nAfter oiL oiS lpEff = false
  · simp [h1, h2, h3, hsd, hbs, h5, h6, h7, h8]
  by_cases h9 : p ≠ 0 ∧ (0 < g.base.activeLegs ∨ free < p)
  · simp [h1, h2, h3, hsd, hbs, h5, h6, h7, h8, h9]
  by_cases h10 : U64MAX < p
  · simp [h1, h2, h3, hsd, hbs, h5, h6, h7, h8, h9, h10]
  simp only [Bool.not_eq_false] at h8
  simp [h1, h2, h3, hsd, hbs, h5, h6, h7, h8, h9, h10]

/-- **F1r flat-LP subtlety (Gemini P0-1, divergence from F1x stated)**: a ZERO-payout Live exit
    skips `withdraw_not_atomic`, so it is admitted with ANY number of active LP legs and any
    engine liquidity: the holder's pending shares are burned for 0 tokens (only the lock, cooldown
    and the other guards apply). F1x (`live_exit_refused_active_leg`) is therefore conservative at
    payout 0; it is exact for payout > 0 (`bondExitLiveRust_agrees_full`). -/
theorem live_zero_payout_skips_flat_lp (g : LiveGuardsR) (now req cd sh B bv free : Nat)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat)
    (hsh : sh ≠ 0) (hc : cooldownElapsed now req cd = true) (hlag : g.base.lagged = false)
    (hnav : g.levNavFail = false) (hm : g.maturedResolve = false)
    (hh : g.base.harvestPending = false) (hn : g.base.navLtCeff = false)
    (hu : g.base.undrawnDeficit = false) (hB : 0 < B) (hle : sh ≤ B) (hp0 : sh * bv / B = 0)
    (hl : lockOk nAfter oiL oiS lpEff = true) :
    bondExitLiveRust g now req cd 0 0 sh B bv 0 free nAfter oiL oiS lpEff = some 0 := by
  rcases (bondExitLiveRust_eq_none_iff g now req cd 0 0 sh B bv 0 free nAfter oiL oiS lpEff).2
    with h | h
  · have := (bondExitLiveRust_eq_none_iff g now req cd 0 0 sh B bv 0 free nAfter oiL oiS lpEff).1.mp h
    simp [hc, hlag, hnav, hm, hh, hn, hu, hl, hp0, hsh, show B ≠ 0 by omega,
      show ¬ B < sh by omega] at this
  · rw [h, hp0]

/-- **F1r faithful flat-LP form**: one active LP leg refuses every Live exit with a POSITIVE payout. -/
theorem live_exit_refused_active_leg_pos (g : LiveGuardsR) (now req cd sd bs sh B bv minOut free : Nat)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hleg : 0 < g.base.activeLegs)
    (hp : 0 < sh * bv / B) :
    bondExitLiveRust g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff = none :=
  (bondExitLiveRust_eq_none_iff g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff).1.mpr
    (by omega)

/-- **F1r ⇒ F1x on payout > 0**: with pending shares, no matured-resolve / NAV-flow refusal, a
    valid share count and a positive payout that fits in u64, the Rust-faithful model IS the F1x
    extended model at `p = floor(sh * bv / B)`. -/
theorem bondExitLiveRust_agrees_full (g : LiveGuardsR) (now req cd sd bs sh B bv minOut free : Nat)
    (nAfter : Option Nat) (oiL oiS lpEff : Nat) (hsh : sh ≠ 0) (hm : g.maturedResolve = false)
    (hnav : g.levNavFail = false) (hB : 0 < B) (hle : sh ≤ B) (hp : 0 < sh * bv / B)
    (hu : sh * bv / B ≤ U64MAX) :
    bondExitLiveRust g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff =
      bondExitLiveFull g.base now req cd sd bs (sh * bv / B) minOut free nAfter oiL oiS lpEff := by
  have hr := bondExitLiveRust_eq_none_iff g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff
  have hf := bondExitLiveFull_eq_none_iff g.base now req cd sd bs (sh * bv / B) minOut free nAfter
    oiL oiS lpEff
  have hiff : bondExitLiveRust g now req cd sd bs sh B bv minOut free nAfter oiL oiS lpEff = none ↔
      bondExitLiveFull g.base now req cd sd bs (sh * bv / B) minOut free nAfter oiL oiS lpEff =
        none := by
    rw [hr.1, hf.1, hm, hnav]
    constructor
    · intro h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        first | (exfalso; simp at h; omega) | omega | simp_all
    · intro h
      rcases h with h | h | h | h | h | h | h | h | h | h | h <;> first | omega | simp_all
  rcases hr.2 with e | e <;> rcases hf.2 with f | f
  · rw [e, f]
  · exact absurd (hiff.1 e) (by rw [f]; simp)
  · exact absurd (hiff.2 f) (by rw [e]; simp)
  · rw [e, f]

/-! ===========================================================================
    C7c — the sole-holder ratchet against the tag-108 cap (Gemini P1-2 extras)
    =========================================================================== -/

/-- `BOND_CAP_MAX_BPS` (`bond_config_ok`: `cap_bps ∈ 1..=5000`). -/
def BOND_CAP_MAX_BPS : Nat := 5_000

/-- `bond_cap_ok`: `K_after ≤ bps_floor(Cs + junior, cap_bps)` (fail-closed when `cap_bps > BPS`).
    Tag 108 calls it at the worse reading (`bond_deposit_cap_ok_at_worse`, `junior` =
    `tranche_split3(v_worse, Cs, K_before).junior`). -/
def bondCapOk (Kafter Cs j capBps : Nat) : Bool :=
  match bpsFloor (Cs + j) capBps with
  | some cap => decide (Kafter ≤ cap)
  | none => false

/-- **C7c `ratchet_cap_bound`**: one ratchet cycle deposits `2K − 1` (to mint one share at
    `B = 1`), so the cap must admit `K_after = 3K − 1`: hence `3K ≤ cap + 1`, with
    `cap = floor((Cs + j) * capBps / BPS) ≤ (Cs + j) / 2`. The ratchet stops at `K ≈ cap / 3`. -/
theorem ratchet_cap_bound (K Cs j capBps : Nat) (hK : 0 < K) (hcap : capBps ≤ BOND_CAP_MAX_BPS)
    (h : bondCapOk (K + (2 * K - 1)) Cs j capBps = true) :
    3 * K ≤ (Cs + j) * capBps / BPS + 1 ∧ (Cs + j) * capBps / BPS ≤ (Cs + j) / 2 := by
  have hb : capBps ≤ BPS := by unfold BOND_CAP_MAX_BPS at hcap; unfold BPS; omega
  unfold bondCapOk at h
  rw [bpsFloor_eq _ _ hb] at h
  simp only [decide_eq_true_eq] at h
  refine ⟨by omega, ?_⟩
  have h1 : (Cs + j) * capBps / BPS ≤ (Cs + j) * 5_000 / BPS :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (by unfold BOND_CAP_MAX_BPS at hcap; omega))
  have h2 : (Cs + j) * 5_000 / BPS = (Cs + j) / 2 := by
    unfold BPS
    rw [show (10_000 : Nat) = 5_000 * 2 by rfl, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by decide : 0 < 5_000)]
  omega

/-- **C7c bootstrap** (Gemini): a unit claim accrues nothing — `cap = floor(1 * rate * year /
    (BPS * year)) = 0` for any rate below 100%/yr — so the ratchet cannot start from
    `B = 1, K = 1` by a coupon. -/
theorem coupon_unit_claim_accrues_nothing (rem rate dslots bv year x r : Nat) (hy : 0 < year)
    (hr : rate < BPS)
    (h : couponSettle 1 0 rem rate dslots true bv year (BPS * year) = some (x, r)) : x = 0 := by
  have hc := ((coupon_settle_cap 1 0 rem rate dslots true bv year (BPS * year) x r h).2 rfl).1
  have hcap : (1 - 0) * rate * year / (BPS * year) = 0 := by
    rw [Nat.sub_zero, Nat.one_mul, Nat.mul_comm BPS year, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ hy]
    exact Nat.div_eq_of_lt hr
  rw [hcap] at hc
  simp at hc
  exact hc

/-- **C7c bootstrap witness** (Gemini `m3_ratchet_bootstrap_from_5`): a genesis deposit of 5,
    one settled coupon atom (admissible at 20%/yr: `couponSettle 5 0 0 2000 … = some (1, 0)`) and
    an exit of 4 shares leave a sole holder at `B = 1, K = 2`, the start of the ratchet. -/
theorem ratchet_bootstrap :
    couponSettle 5 0 0 2_000 100 true 5 100 (BPS * 100) = some (1, 0) ∧
    (runB [.deposit 5, .coupon 1, .exit 4] ⟨0, 0, 0, 0, 0, 0, 0⟩).map (fun t => (t.K, t.B)) =
      some (2, 1) := by decide

/-- **C7c DoS** (Gemini): a deposit worth less than one share (`a * B < K`) mints 0 and is
    REFUSED (tag 108 refuses `minted = 0`, `BondSlippage`). After a ratchet to `K/B` large, every
    smaller deposit is locked out; `min_shares` does not help. -/
theorem small_deposit_refused (a K B d s c mn br : Nat) (hB : 0 < B) (hK : 0 < K) (h : a * B < K) :
    bondMint a B K = some 0 ∧ BondOp.step (.deposit a) ⟨K, B, d, s, c, mn, br⟩ = none := by
  have hm : bondMint a B K = some 0 := by
    rw [bondMint_ok a B K hB hK, Nat.div_eq_of_lt h]
  refine ⟨hm, ?_⟩
  simp only [BondOp.step, hm, ↓reduceIte]

/-- **C7c skim within the cap** (Gemini `m3_ratchet_skim_and_dos_within_cap`, $6,000 vault,
    `capBps = 5000`, cap 3000): the ratcheted state `K = 1000, B = 1` is reachable under the cap
    (the last cycle needs `3K − 1 = 2999 ≤ 3000`); a victim depositing 1999 gets 1 share worth 1499
    (loses 500 ≈ 25%), the attacker's share is worth 1500, and the victim's deposit itself passes the
    cap; any deposit below 1000 is refused. -/
theorem ratchet_skim_within_cap :
    bondCapOk 2_999 6_000 0 5_000 = true ∧ 3 * 1_000 ≤ 6_000 * 5_000 / BPS + 1 ∧
    bondMint 1_999 1 1_000 = some 1 ∧
    bondRedeem 1 2 2_999 = some 1_499 ∧ 2_999 - 1_499 = 1_500 ∧ 1_999 - 1_499 = 500 ∧
    bondMint 999 1 1_000 = some 0 := by decide

/-! ===========================================================================
    E4 / F-M3-U — the (K, R, U) coupon meter state machine (Gemini P1-3)
    =========================================================================== -/

/-- Coupon meter state of a bond tranche: claim `K` (`c_b_atoms`), receivable `R`
    (`coupon_arrears_atoms`), meter `U` (`coupon_unfunded_atoms`), shares `B`. -/
structure Meter where
  K : Nat
  R : Nat
  U : Nat
  B : Nat
  deriving DecidableEq, Repr

/-- `div_ceil`. -/
def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

/-- `coupon_meter_after_deposit`: `U + ceil(a * U / K)`, `U` at `K = 0`. -/
def meterAfterDeposit (U K a : Nat) : Nat := if K = 0 then U else U + ceilDiv (a * U) K

/-- `coupon_meter_after_redemption`: `U − floor(sh * U / B)`, `None` on `B = 0 ∨ sh > B`. -/
def meterAfterRedemption (U sh B : Nat) : Option Nat :=
  if B = 0 ∨ B < sh then none else some (U - sh * U / B)

/-- Meter-relevant operations: `settle x` (tags 78/108/110 `bond_settle_coupon_to` /
    `coupon_settle`: K, R, U all += x), `deposit a m` (tag 108: meter scaled, K += a, B += m),
    `pay avail` (tag 78: `coupon_pay_from_leg`, R −= c, U := U.saturating_sub(c)), `exit sh`
    (tag 110: K −= slice, U scaled down, B −= sh, R untouched). -/
inductive MeterOp
  | settle (x : Nat)
  | deposit (a m : Nat)
  | pay (avail : Nat)
  | exit (sh : Nat)
  deriving DecidableEq, Repr

def MeterOp.step : MeterOp → Meter → Option Meter
  | .settle x, s => some ⟨s.K + x, s.R + x, s.U + x, s.B⟩
  | .deposit a m, s => some ⟨s.K + a, s.R, meterAfterDeposit s.U s.K a, s.B + m⟩
  | .pay avail, s =>
      let c := (couponPayFromLeg avail s.R).1
      some ⟨s.K, s.R - c, s.U - c, s.B⟩
  | .exit sh, s =>
      match meterAfterRedemption s.U sh s.B with
      | none => none
      | some u => some ⟨s.K - sh * s.K / s.B, s.R, u, s.B - sh⟩

def runM : List MeterOp → Meter → Option Meter
  | [], s => some s
  | o :: os, s => match o.step s with
    | none => none
    | some s1 => runM os s1

/-- An op that is not an exit. -/
def MeterOp.noExit : MeterOp → Bool
  | .exit _ => false
  | _ => true

/-- The amount a tag-78 payment takes never exceeds the receivable. -/
theorem pay_le_receivable (avail R : Nat) : (couponPayFromLeg avail R).1 ≤ R :=
  (coupon_split avail R).2.1

/-- **E4 / F-M3-U `meter_gap_monotone`**: settle, deposit and pay never DECREASE the phantom
    excess `U − R` (truncated): settle adds equally to both, a deposit scales `U` up and leaves
    `R`, and a payment of `c ≤ R` removes `c` from both. Only an exit (or `B → 0`) shrinks it. -/
theorem meter_gap_monotone (o : MeterOp) (s s' : Meter) (ho : o.noExit = true)
    (h : o.step s = some s') : s.U - s.R ≤ s'.U - s'.R := by
  cases o with
  | settle x =>
    simp only [MeterOp.step, Option.some.injEq] at h; subst h; simp only; omega
  | deposit a m =>
    simp only [MeterOp.step, Option.some.injEq] at h; subst h
    simp only [meterAfterDeposit]
    split <;> omega
  | pay avail =>
    simp only [MeterOp.step, Option.some.injEq] at h; subst h
    have := pay_le_receivable avail s.R
    simp only; omega
  | exit sh => simp [MeterOp.noExit] at ho

/-- **F-M3-U `meter_run_gap_monotone`** (trace): over any admitted run with no bond exit, the
    final phantom excess is at least the initial one. -/
theorem meter_run_gap_monotone (os : List MeterOp) :
    ∀ s s', os.all MeterOp.noExit = true → runM os s = some s' → s.U - s.R ≤ s'.U - s'.R := by
  induction os with
  | nil => intro s s' _ h; simp only [runM, Option.some.injEq] at h; subst h; omega
  | cons o os ih =>
    intro s s' ha h
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [runM] at h
    split at h
    · exact absurd h (by simp)
    · rename_i s1 h1
      have := meter_gap_monotone o s s1 ha.1 h1
      have := ih s1 s' ha.2 h
      omega

/-- **F-M3-U `meter_phantom_stuck`**: once the receivable is fully repaid (`R = 0`) with a
    positive meter, no sequence of coupon settlements, deposits and fee-leg payments can bring the
    meter below its current value: `U_final ≥ U + R_final ≥ U`. The phantom `U` is cleared only by
    bond exits (proportionally) or the last share leaving. -/
theorem meter_phantom_stuck (os : List MeterOp) (s s' : Meter) (hR : s.R = 0)
    (ha : os.all MeterOp.noExit = true) (h : runM os s = some s') :
    s.U ≤ s'.U - s'.R ∧ s.U ≤ s'.U ∧ (0 < s.U → s.U + s'.R ≤ s'.U) := by
  have := meter_run_gap_monotone os s s' ha h
  refine ⟨by omega, by omega, fun _ => by omega⟩

/-- Accrual headroom at production constants (`denom = BPS * year`):
    `room = floor((K − U) * rate / BPS) − U` (`coupon_arrears_cap(K − U) − U`). -/
def capRoom (K U rate : Nat) : Nat := (K - U) * rate / BPS - U

/-- **F-M3-U `meter_settle_le_room`**: at production constants any single settlement accrues at
    most `capRoom K U rate`, so a phantom `U` directly reduces what the bonds can ever accrue. -/
theorem meter_settle_le_room (K U rem rate dslots bv year x r : Nat) (hy : 0 < year)
    (h : couponSettle K U rem rate dslots true bv year (BPS * year) = some (x, r)) :
    x ≤ capRoom K U rate := by
  have hc := ((coupon_settle_cap K U rem rate dslots true bv year (BPS * year) x r h).2 rfl).1
  have hcap : (K - U) * rate * year / (BPS * year) = (K - U) * rate / BPS :=
    Nat.mul_div_mul_right _ _ hy
  rw [hcap] at hc
  unfold capRoom
  have := Nat.le_max_left ((K - U) * rate / BPS) U
  have := Nat.le_max_right ((K - U) * rate / BPS) U
  by_cases hle : U ≤ (K - U) * rate / BPS
  · rw [Nat.max_eq_left hle] at hc; omega
  · rw [Nat.max_eq_right (by omega)] at hc; omega

/-- **F-M3-U witness** (Gemini `m3_phantom_U_gt_R_starvation`, 20%/yr): from `K = B = 1000`,
    `R = U = 0`, one year of accrual (`settle 200`), a 9× deposit (`10800`, 9000 shares), and a
    fee leg that repays the WHOLE receivable (`pay 400`: coupon 200, `R = 0`) leave `U = 1800`:
    headroom 240 instead of 2400 (90% gone). The depositor then exits its 9000 shares: the
    incumbents keep `R = 0, U = 180`, headroom 24 instead of 240 — at zero net cost. -/
theorem phantom_U_witness :
    runM [.settle 200, .deposit 10_800 9_000, .pay 400] ⟨1_000, 0, 0, 1_000⟩ =
      some ⟨12_000, 0, 1_800, 10_000⟩ ∧
    capRoom 12_000 1_800 2_000 = 240 ∧ capRoom 12_000 0 2_000 = 2_400 ∧
    runM [.settle 200, .deposit 10_800 9_000, .pay 400, .exit 9_000] ⟨1_000, 0, 0, 1_000⟩ =
      some ⟨1_200, 0, 180, 1_000⟩ ∧
    capRoom 1_200 180 2_000 = 24 ∧ capRoom 1_200 0 2_000 = 240 ∧
    bondMint 10_800 1_000 1_200 = some 9_000 ∧ bondCapOk 12_000 24_000 0 5_000 = true := by
  decide

/-- ceil-div is an upper rounding: `n ≤ ceilDiv n d * d` for `0 < d`. -/
theorem ceilDiv_mul_ge (n d : Nat) (hd : 0 < d) : n ≤ ceilDiv n d * d := by
  unfold ceilDiv
  have h := Nat.div_add_mod (n + d - 1) d
  have hl := Nat.mod_lt (n + d - 1) hd
  generalize (n + d - 1) / d = q at *
  generalize (n + d - 1) % d = r at *
  rw [Nat.mul_comm q d]
  generalize d * q = dq at *
  omega

/-- **E4 `meter_deposit_ratio`** (was deferred): a deposit labels the new claim with at least the
    pool's meter ratio (rounded against the depositor): `U * (K + a) ≤ U' * K`. -/
theorem meter_deposit_ratio (U K a : Nat) (hK : 0 < K) :
    U * (K + a) ≤ meterAfterDeposit U K a * K := by
  unfold meterAfterDeposit
  simp only [show ¬ K = 0 by omega, ↓reduceIte]
  rw [Nat.add_mul, Nat.mul_add]
  have := ceilDiv_mul_ge (a * U) K hK
  rw [Nat.mul_comm U a]
  omega

/-- **E4 `meter_exit_ratio`** (was deferred): after an exit of `sh ≤ B` shares the stayers keep at
    least their pro-rata meter (`U * (B − sh) ≤ U' * B`, rounding toward the junior), and a full
    exit clears the meter. -/
theorem meter_exit_ratio (U sh B u : Nat) (h : meterAfterRedemption U sh B = some u) :
    U * (B - sh) ≤ u * B ∧ u ≤ U ∧ (sh = B → u = 0) := by
  unfold meterAfterRedemption at h
  split at h
  · exact absurd h (by simp)
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    have hB : 0 < B := by omega
    have hT6 := (Percolator.Verify.T6.lp_redeem_le_prorata sh B U hB (by omega)).2.2
    refine ⟨hT6, Nat.sub_le _ _, fun he => ?_⟩
    subst he; rw [slice_full _ _ hB]; omega

/-- E4 corollary: the last share out clears the meter (the only general way the phantom goes). -/
theorem meter_full_exit (s : Meter) (hB : 0 < s.B) :
    ∃ s', (MeterOp.exit s.B).step s = some s' ∧ s'.U = 0 ∧ s'.B = 0 := by
  have hs : meterAfterRedemption s.U s.B s.B = some 0 := by
    simp only [meterAfterRedemption, show ¬ (s.B = 0 ∨ s.B < s.B) by omega, ↓reduceIte,
      slice_full _ _ hB, Nat.sub_self]
  exact ⟨⟨s.K - s.B * s.K / s.B, s.R, 0, s.B - s.B⟩, by simp only [MeterOp.step, hs], rfl,
    Nat.sub_self _⟩

/-- Suggested Rust fix (F-M3-U, NOT V2.2 behaviour): on payment scale the meter with the
    receivable, `U' = floor(U * R' / R)` (`0` once `R' = 0`). -/
def meterPayFixed (avail : Nat) (s : Meter) : Meter :=
  let c := (couponPayFromLeg avail s.R).1
  let r' := s.R - c
  ⟨s.K, r', if r' = 0 then 0 else s.U * r' / s.R, s.B⟩

/-- Under the suggested fix a full repayment clears the meter and a payment never raises it. -/
theorem meterPayFixed_clears (avail : Nat) (s : Meter) :
    ((meterPayFixed avail s).R = 0 → (meterPayFixed avail s).U = 0) ∧
    (meterPayFixed avail s).U ≤ s.U := by
  unfold meterPayFixed
  simp only
  refine ⟨fun h => by simp [h], ?_⟩
  split
  · exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm s.R]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))

example : meterPayFixed 400 ⟨12_000, 200, 2_000, 10_000⟩ = ⟨12_000, 0, 0, 10_000⟩ := by decide

/-! ===========================================================================
    F5p / F-M3-RES — Resolved senior-draw lockout and single-pot liquidity (Gemini P1-4)
    =========================================================================== -/

/-- `vault_lp_restore_seniors_first` (+ `vault_lp_recover` / `vault_lp_recovery_split`) on the
    Resolved reading: value above the claim NET OF THE BACKSTOP restores the outstanding senior
    draw first. `v` = the ledger reading (`nav + harvestable + lp_value`; harvestable = 0 and
    `c_eff = C` in Resolved terminal-flat). Returns `(C', sd')`. The backstop is subtracted in
    BOTH modes (v16_program.rs ~:36518). -/
def restoreSd (v C bs sd : Nat) : Nat × Nat :=
  let t := min (v - C - bs) sd
  (C + t, sd - t)

/-- **F-M3-RES `restore_fixpoint`**: one restore reaches a fixed point; a second restore with the
    same reading and backstop moves nothing. -/
theorem restore_fixpoint (v C bs sd : Nat) :
    restoreSd v (restoreSd v C bs sd).1 bs (restoreSd v C bs sd).2 = restoreSd v C bs sd := by
  simp only [restoreSd, Prod.mk.injEq]
  constructor <;> omega

/-- Iterated restores (one per tag-110/102 call that runs `vault_lp_draw_then_book`). -/
def restoreIter : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, C, _, sd => (C, sd)
  | n + 1, v, C, bs, sd =>
      let r := restoreSd v C bs sd
      restoreIter n v r.1 bs r.2

/-- **F-M3-RES `restore_iter_stuck`**: however many times the restore runs on an unchanged reading
    and backstop, the result is that of ONE restore. -/
theorem restore_iter_stuck (n v C bs sd : Nat) (hn : 0 < n) :
    restoreIter n v C bs sd = restoreSd v C bs sd := by
  induction n generalizing C sd with
  | zero => omega
  | succ k ih =>
    simp only [restoreIter]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [restoreIter]
    · rw [ih _ _ hk, restore_fixpoint]

/-- **F-M3-RES `resolved_lockout`**: when the value above the claim, net of the (never-repaid)
    backstop, is short of the outstanding senior draw, the draw stays outstanding after every
    restore, and EVERY Resolved bond exit is refused (the halt input is `sd`), whatever the cooldown,
    flatness, authority, payout and slippage — although the Resolved bond layer can be positive. -/
theorem resolved_lockout (n v C bs sd now req cd bs' p minOut : Nat) (flat resid auth : Bool)
    (hn : 0 < n) (hshort : v - C - bs < sd) :
    (restoreIter n v C bs sd).2 ≠ 0 ∧
    bondExitResolved now req cd (restoreIter n v C bs sd).2 bs' flat resid auth p minOut = none := by
  rw [restore_iter_stuck n v C bs sd hn]
  have hsd : (restoreSd v C bs sd).2 ≠ 0 := by simp only [restoreSd]; omega
  refine ⟨hsd, ?_⟩
  exact (resolved_escape now req cd _ bs' bs' flat resid auth p minOut 0 0 0 0 0).1.mpr
    (Or.inr (Or.inl hsd))

/-- **F-M3-RES witness** (Gemini `m3_resolved_draw_lockout_unpaid_backstop`): `C = 800`,
    `sd = 100`, unpaid backstop `bs = 100`, reading 950, `K = 200`. The restore moves only 50
    (`C' = 850, sd' = 50`) and then never again; the Resolved bond layer is 100 > 0, yet every
    Resolved exit is refused. With the backstop treated as "blocking nothing" (`bs = 0`, the
    intent of the tag-101 comment) the same restore clears the draw and the exit is admitted. -/
theorem resolved_lockout_witness :
    restoreSd 950 800 100 100 = (850, 50) ∧ restoreIter 5 950 800 100 100 = (850, 50) ∧
    resolvedBondValue 950 850 200 = 100 ∧
    bondExitResolved 9_000 0 9_000 50 0 true false true 50 0 = none ∧
    restoreSd 950 800 0 100 = (900, 0) ∧
    bondExitResolved 9_000 0 9_000 0 0 true false true 50 0 = some 50 := by decide

/-- Tag 110 Resolved with the single-pot withdrawal: the payout is priced on the COMBINED
    physical backing of both pots of the asset pair (`vault_physical_idle_backing_atoms` sums
    `domain` and its sibling) but `vault_pot_principal_withdraw` debits ONE `source_domain` pot and
    refuses when `fresh_unliened_backing < payout` (only when `payout ≠ 0`).
    Out of model here (Gemini post-fix P2-3, refusal-only): `shares == 0`, `B == 0`, `B < shares`
    (`bond_atoms_for_redemption` → `None`) and `payout > u64::MAX`; the payout `p` is an input.
    `Percolator.BondVault.exitRes` carries `0 < pending ≤ B` and prices `p` itself. -/
def bondExitResolvedPot (now req cd sd bs : Nat) (flat resid auth : Bool) (p minOut pot : Nat) :
    Option Nat :=
  match bondExitResolved now req cd sd bs flat resid auth p minOut with
  | none => none
  | some q => if q ≠ 0 ∧ pot < q then none else some q

/-- **F5p `bondExitResolvedPot_eq_none_iff`**: the Resolved exit with the source pot modelled is
    refused exactly on the F5 refusals or (payout ≠ 0 and the chosen pot short of the payout). -/
theorem bondExitResolvedPot_eq_none_iff (now req cd sd bs : Nat) (flat resid auth : Bool)
    (p minOut pot : Nat) :
    (bondExitResolvedPot now req cd sd bs flat resid auth p minOut pot = none ↔
      (cooldownElapsed now req cd = false ∨ sd ≠ 0 ∨ flat = false ∨ resid = true ∨
        auth = false ∨ p < minOut ∨ (p ≠ 0 ∧ pot < p))) ∧
    (bondExitResolvedPot now req cd sd bs flat resid auth p minOut pot = none ∨
      bondExitResolvedPot now req cd sd bs flat resid auth p minOut pot = some p) := by
  unfold bondExitResolvedPot bondExitResolved
  simp only [drawHaltInput, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  cases cooldownElapsed now req cd <;> cases flat <;> cases resid <;> cases auth <;>
    by_cases h2 : sd = 0 <;> by_cases h3 : p < minOut <;> by_cases h4 : p = 0 <;>
    by_cases h5 : pot < p <;> (try simp only [h2, h3, h4, h5, ↓reduceIte]) <;> simp_all

/-- **F-M3-RES `resolved_split_pot_deadlock`**: if the payout (priced on both pots together)
    exceeds EACH pot, the exit is refused for either `source_domain` choice; the holder must cancel,
    re-request and wait another cooldown (and can never take this payout in one exit). -/
theorem resolved_split_pot_deadlock (now req cd sd bs : Nat) (flat resid auth : Bool)
    (p minOut pot0 pot1 : Nat) (h : max pot0 pot1 < p) :
    bondExitResolvedPot now req cd sd bs flat resid auth p minOut pot0 = none ∧
    bondExitResolvedPot now req cd sd bs flat resid auth p minOut pot1 = none := by
  have := Nat.le_max_left pot0 pot1
  have := Nat.le_max_right pot0 pot1
  exact ⟨(bondExitResolvedPot_eq_none_iff now req cd sd bs flat resid auth p minOut pot0).1.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))),
    (bondExitResolvedPot_eq_none_iff now req cd sd bs flat resid auth p minOut pot1).1.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))⟩

/-- F-M3-RES split-pot witness (Gemini `m3_resolved_single_pot_deadlock`): pots 60 + 60,
    `Cs = 0`, `K = 100`, all 100 shares: payout 100 ≤ 120 combined, refused from either pot. -/
theorem resolved_split_pot_witness :
    resolvedBondValue (60 + 60) 0 100 = 100 ∧ 100 * resolvedBondValue 120 0 100 / 100 = 100 ∧
    bondExitResolvedPot 9_000 0 9_000 0 0 true false true 100 0 60 = none ∧
    bondExitResolved 9_000 0 9_000 0 0 true false true 100 0 = some 100 := by decide

/-! ===========================================================================
    G3b — tag 78 `bond_coupon_take` ignores the G9 backstop (Gemini P1-5)
    =========================================================================== -/

/-- `coupon_gate_open`: `live ∧ K > 0 ∧ draw = 0 ∧ bond_value ≥ K`. -/
def couponGateOpen (live : Bool) (K draw bv : Nat) : Bool :=
  live && decide (0 < K) && decide (draw = 0) && decide (K ≤ bv)

/-- `coupon_pay_open`: gate open now, or Live with an EMPTY tranche and no draw. -/
def couponPayOpen (openNow live : Bool) (K draw : Nat) : Bool :=
  openNow || (live && decide (K = 0) && decide (draw = 0))

/-- Tag 78 payment decision with an explicit draw input. Returns `(coupon, R')`. -/
def tag78PayWith (draw : Nat) (live : Bool) (K bv avail R : Nat) : Nat × Nat :=
  if couponPayOpen (couponGateOpen live K draw bv) live K draw then
    ((couponPayFromLeg avail R).1, (couponPayFromLeg avail R).2.2)
  else (0, R)

/-- V2.2 tag 78: `draw = st.senior_draw_outstanding_atoms` ONLY (v16_program.rs ~:35353). -/
def tag78Pay (live : Bool) (K sd bs bv avail R : Nat) : Nat × Nat :=
  let _ := bs
  tag78PayWith sd live K bv avail R

/-- Suggested Rust fix: `draw = senior_draw_outstanding + backstop_outstanding` (as tags 97, 98,
    108, 110 Live). -/
def tag78Fixed (live : Bool) (K sd bs bv avail R : Nat) : Nat × Nat :=
  tag78PayWith (sd + bs) live K bv avail R

/-- **G3b `tag78_ignores_backstop`**: the V2.2 tag-78 coupon payment does not depend on the G9
    backstop at all. -/
theorem tag78_ignores_backstop (live : Bool) (K sd bs bv avail R : Nat) :
    tag78Pay live K sd bs bv avail R = tag78Pay live K sd 0 bv avail R := rfl

/-- **G3b witness** (Gemini `m3_tag78_pays_receivable_while_backstop_outstanding`): Live, empty
    tranche (`K = 0`), no senior draw, receivable 50, backstop 100 outstanding: tag 78 pays a
    coupon of 50 out of a 100 fee leg to the junior's receivable; with the backstop in the draw
    input it would pay 0. Also with `K > 0` whole: coupon paid while the backstop is out. -/
theorem tag78_pays_while_backstop :
    tag78Pay true 0 0 100 0 100 50 = (50, 0) ∧ tag78Fixed true 0 0 100 0 100 50 = (0, 50) ∧
    tag78Pay true 200 0 100 300 100 30 = (30, 0) := by decide

/-- **G3b witness at a REACHABLE bond value** (Gemini post-fix P2-3): `tranche_split3` gives
    `bv ≤ K`, so the realistic whole-tranche reading is `bv = K = 200` (the witness above used
    `bv = 300`); the payment while the backstop is outstanding is the same `(30, 0)`, and the
    fixed variant pays nothing. -/
theorem tag78_pays_while_backstop_realistic :
    tag78Pay true 200 0 100 200 100 30 = (30, 0) ∧ tag78Fixed true 200 0 100 200 100 30 = (0, 30) ∧
    (split3 1_200 1_000 200).2.1 = 200 := by decide

/-- **G3b fixed variant halts**: with the backstop in the draw input, nothing is paid while a
    backstop is outstanding. -/
theorem tag78Fixed_halts (live : Bool) (K sd bs bv avail R : Nat) (hbs : 0 < bs) :
    tag78Fixed live K sd bs bv avail R = (0, R) := by
  unfold tag78Fixed tag78PayWith couponPayOpen couponGateOpen
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ite_eq_right_iff]
  intro h; exfalso
  have hz : sd + bs = 0 := by
    rcases h with h | h
    · exact h.1.2
    · exact h.2
  omega

/-! ===========================================================================
    C6w — sequential exits at the worse price (Gemini P2-1)
    =========================================================================== -/

/-- Sequential Live exits, each priced at a worse reading `V − δ` (`δ` = the lag/backstop gap
    of that exit) while the full slice `floor(sh*K/B)` of the claim is removed. -/
def exitsRunW (Cs : Nat) : List (Nat × Nat) → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | [], V, K, B => some (0, V, K, B)
  | (sh, δ) :: rest, V, K, B =>
      if B = 0 ∨ B < sh then none else
        match exitsRunW Cs rest (V - sh * bnd (V - δ) Cs K / B) (K - sh * K / B) (B - sh) with
        | none => none
        | some (P, V', K', B') => some (sh * bnd (V - δ) Cs K / B + P, V', K', B')

/-- **C6w `sequential_exits_worse_price`**: paying at worse readings, total paid + final bond
    layer + the junior's gain is EXACTLY the initial bond layer; seniors are unchanged; the junior
    never loses. Hence `P + b_final ≤ b_0` (the gap goes to the junior). -/
theorem sequential_exits_worse_price (Cs : Nat) (xs : List (Nat × Nat)) :
    ∀ V K B P V' K' B', exitsRunW Cs xs V K B = some (P, V', K', B') →
      P + bnd V' Cs K' + (jun V' Cs K' - jun V Cs K) = bnd V Cs K ∧
      sen V' Cs = sen V Cs ∧ jun V Cs K ≤ jun V' Cs K' ∧ P + bnd V' Cs K' ≤ bnd V Cs K := by
  induction xs with
  | nil =>
    intro V K B P V' K' B' h
    simp only [exitsRunW, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; omega
  | cons x rest ih =>
    obtain ⟨sh, δ⟩ := x
    intro V K B P V' K' B' h
    simp only [exitsRunW] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hc
      split at h
      · exact absurd h (by simp)
      · rename_i P1 V1 K1 B1 h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have hw := bond_exit_worse_price (V - δ) V Cs K B sh (by omega) (by omega) (Nat.sub_le _ _)
        have hr := ih _ _ _ _ _ _ _ h1
        have hp := slice_le sh B (bnd (V - δ) Cs K) (by omega)
        have hb := (split3_bounds (V - δ) Cs K).2.2.2
        have c0 := split3_conservation V Cs K
        have c1 := split3_conservation (V - sh * bnd (V - δ) Cs K / B) Cs (K - sh * K / B)
        omega

/-- C6w witness (Gemini `m3_c6_worse_price_gap_to_junior` shape): whole tranche `V = 1200,
    Cs = 1000, K = 200, B = 200`, two exits of 100 shares priced 100 below: paid 100 in total,
    bond layer 200 → 0, junior 0 → 100. -/
theorem worse_price_gap_witness :
    exitsRunW 1_000 [(100, 100), (100, 100)] 1_200 200 200 = some (100, 1_100, 0, 0) ∧
    jun 1_200 1_000 200 = 0 ∧ jun 1_100 1_000 0 = 100 := by decide

/-! ===========================================================================
    NON-VACUITY: every hypothesised theorem instantiated at concrete satisfying values
    =========================================================================== -/

-- F1r: an admitted Live exit, each new refusal fires, payout-0 admission with active legs
example : bondExitLiveRust ⟨⟨false, false, false, false, 0⟩, false, false⟩ 9_000 0 9_000 0 0
    40 100 150 0 100 (some 0) 0 0 0 = some 60 := by decide
example : bondExitLiveRust ⟨⟨false, false, false, false, 0⟩, true, false⟩ 9_000 0 9_000 0 0
    40 100 150 0 100 (some 0) 0 0 0 = none := by decide
example : bondExitLiveRust ⟨⟨false, false, false, false, 0⟩, false, true⟩ 9_000 0 9_000 0 0
    40 100 150 0 100 (some 0) 0 0 0 = none := by decide
example : bondExitLiveRust ⟨⟨false, false, false, false, 0⟩, false, false⟩ 9_000 0 9_000 0 0
    101 100 150 0 100 (some 0) 0 0 0 = none := by decide
example : bondExitLiveRust ⟨⟨false, false, false, false, 0⟩, false, false⟩ 9_000 0 9_000 0 0
    1 1 (2 ^ 64) 0 (2 ^ 64) (some 0) 0 0 0 = none := by decide
example := live_zero_payout_skips_flat_lp ⟨⟨false, false, false, false, 3⟩, false, false⟩ 9_000 0
  9_000 1 100 50 0 (some 0) 0 0 0 (by decide) (by decide) rfl rfl rfl rfl rfl rfl (by decide)
  (by decide) (by decide) (by decide)
example := live_exit_refused_active_leg_pos ⟨⟨false, false, false, false, 1⟩, false, false⟩ 9_000 0
  9_000 0 0 40 100 150 0 100 (some 0) 0 0 0 (by decide) (by decide)
example := bondExitLiveRust_agrees_full ⟨⟨false, false, false, false, 0⟩, false, false⟩ 9_000 0
  9_000 0 0 40 100 150 0 100 (some 0) 0 0 0 (by decide) rfl rfl (by decide) (by decide) (by decide)
  (by decide)
-- C7c
example := ratchet_cap_bound 1_000 6_000 0 5_000 (by decide) (by decide) (by decide)
example := coupon_unit_claim_accrues_nothing 0 2_000 100 1 100 0 200_000 (by decide) (by decide)
  (by decide)
example := small_deposit_refused 999 1_000 1 0 0 0 0 0 (by decide) (by decide) (by decide)
-- F-M3-U
example := meter_gap_monotone (.deposit 10_800 9_000) ⟨1_200, 200, 200, 1_000⟩
  ⟨12_000, 200, 2_000, 10_000⟩ rfl (by decide)
example := meter_run_gap_monotone [.settle 200, .deposit 10_800 9_000, .pay 400]
  ⟨1_000, 0, 0, 1_000⟩ ⟨12_000, 0, 1_800, 10_000⟩ rfl (by decide)
example := meter_phantom_stuck [.settle 10, .pay 20] ⟨12_000, 0, 1_800, 10_000⟩
  ⟨12_010, 0, 1_800, 10_000⟩ rfl rfl (by decide)
example := meter_settle_le_room 1_000 0 0 2_000 100 1_000 100 200 0 (by decide) (by decide)
example := meter_deposit_ratio 200 1_200 10_800 (by decide)
example := meter_exit_ratio 1_800 9_000 10_000 180 (by decide)
example := meter_full_exit ⟨1_200, 0, 180, 1_000⟩ (by decide)
-- F-M3-RES
example := resolved_lockout 3 950 800 100 100 9_000 0 9_000 0 50 0 true false true (by decide)
  (by decide)
example := resolved_split_pot_deadlock 9_000 0 9_000 0 0 true false true 100 0 60 60 (by decide)
example := restore_iter_stuck 2 950 800 100 100 (by decide)
-- G3b
example := tag78Fixed_halts true 0 0 100 0 100 50 (by decide)
-- Gemini post-fix P2-3: explicit instantiations of C6w and the ceil-div helper
example := sequential_exits_worse_price 1_000 [(100, 100), (100, 100)] 1_200 200 200 100 1_100 0 0
  worse_price_gap_witness.1
example := ceilDiv_mul_ge 7 3 (by decide)
example : ceilDiv 7 3 * 3 = 9 := by decide

end Percolator.BondMath
