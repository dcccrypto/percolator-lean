/-
  Percolator.TrancheMath
  **M1 — Senior/junior tranche waterfall + senior share math (pure `Nat` kernel).**

  Port of Percolator V2.2 `percolator-prog/src/vault_lp_v18.rs` (`tranche_split`, `bps_floor`,
  `bps_ceil`, `split_fee`, `effective_senior_claim`, `senior_impaired`, `senior_shares_for_deposit`,
  `senior_atoms_for_redemption`, `senior_claim_after_redemption`, `junior_floor_atoms`,
  `junior_withdraw_allowed`) onto `percolator-lean`, proved against the FROZEN statements in
  `port-notes/STATEMENTS-M1-tranche.md` (Parts A, B, C). Style follows `Percolator.PercolatorVault`
  (`pvMintSharesNat`) and `Percolator.Verify.T6ShareMath` (whose lemmas are reused directly).

  Model: `V` = vault value (backing NAV + harvestable fee leg + LP value), `C` = senior claim
  (`C_eff` = `C` + senior share of the not-yet-cranked fee leg), `S` = senior shares outstanding.
  The senior tranche is `min V C_eff`; the junior (creator-owned) tranche is the residual.

  ## SPEC DEPARTURE
  1. **Two share classes in one vault (the departure the brief names).** Toly's
     `PercolatorVault` has ONE flat share class, zero strategist, and no creator-owned capital
     with a different loss priority. M1 adds a senior (Earn shares) / junior (creator) waterfall:
     the junior absorbs every loss first (`junior_absorbs_first`, `senior_short_junior_zero`) and
     is gated by a floor (`junior_withdraw_keeps_floor`).
     *Why:* V2.2 product: a creator first-loss cushion under Earn depositors.
     *Spec-compliant alternative (documented, not adopted):* separate flat `PercolatorVault`
     instances (one per risk class), no waterfall inside one vault; the creator's cushion would
     then be an ordinary LP position with no priority.
  2. **Genesis dead shares added to the senior mint (departure from V2.2 Rust, TOWARD Toly's
     spec).** V2.2 `senior_shares_for_deposit` mints 1:1 at `S = 0` with no dead shares. This
     port uses `PercolatorVault`'s Issue-#13 rule (`DEAD_PV_SHARES`, `S' = senior + amount`), so
     `seniorMint` agrees with `pvMintSharesNat` on every admitted deposit
     (`seniorMint_agrees_pvMint`). Alternative: V2.2 1:1 genesis (rejected: first-depositor
     inflation surface).
  3. **Junior floor rounding.** The frozen C1 statement says `floor(C*floorBps/10000)`; V2.2
     uses `ceil` (`bps_ceil`). The port keeps V2.2's `ceil` (larger floor => stricter gate) and
     proves the frozen `floor` form as a corollary — a strengthening, not a weakening.
  4. **Crank dust (A5 note).** `split` is a function of `(V, C_eff)` only (A5), but `C_eff` is
     not perfectly crank-invariant: each fee crank floors the senior part separately, so one
     crank can move AT MOST ONE ATOM from the senior to the junior and never the other way
     (`crank_ceff_bounds`). V2.2 documents this as "rounding dust goes to the junior".
  5. **Junior gate hardened with `C_eff ≤ V`.** The bare V2.2 `junior_withdraw_allowed` admits a
     zero-amount, zero-floor withdrawal while the senior is impaired if `backing > V` (a
     counterexample `example` is in Part C), so frozen C1 is false for it in isolation. The port
     gate adds a fail-closed `V < C_eff ⇒ refuse` and is PROVED equal to the V2.2 gate whenever
     `backing ≤ V` (`juniorWithdrawAllowed_eq_v22`) — which every V2.2 call site satisfies
     (`cover = nav + harvestable ≤ nav + harvestable + lp_value = V`). Alternative: keep the
     bare gate and carry `backing ≤ V` as a hypothesis (`junior_withdraw_keeps_floor_v22`).

  Core-invariant ties (conservation `C+I+R+S+F = V ≤ T_actual`, isolation/footprint, insurance
  entitlement, can_always_withdraw Thm 4a/4b) are Part D, in the satellite
  `Percolator.TrancheVault`; this module is the pure arithmetic kernel they are stated over.

  STRICTLY PURE KERNEL LEAN: no `sorry`, no custom axioms, no `native_decide`/`bv_decide`,
  no heartbeat bumps. Headline theorems print `[propext, Classical.choice, Quot.sound]` at most.
-/
import Percolator.PercolatorVault
import Percolator.Verify.T6ShareMath

namespace Percolator.TrancheMath

open Percolator.PercolatorVault

/-- Basis-point denominator (`BPS` in `vault_lp_v18.rs`). -/
def BPS : Nat := 10_000

/-- Dead shares locked at senior genesis (reused from `PercolatorVault`, Issue #13). -/
def DEAD : Nat := DEAD_PV_SHARES.toNat

theorem DEAD_eq : DEAD = 1_000 := by decide

/-- Non-deprecated `if`-elimination helper (proved, not assumed). -/
theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-! ===========================================================================
    SECTION 0: bps primitives (exact port of the Rust decompositions)
    =========================================================================== -/

/-- `bps_floor`: `(x / B) * b + ((x % B) * b) / B`, fail-closed when `b > B`. -/
def bpsFloor (x b : Nat) : Option Nat :=
  if b > BPS then none else some ((x / BPS) * b + ((x % BPS) * b) / BPS)

/-- `bps_ceil`: same decomposition plus one when the remainder product is not a multiple of `B`. -/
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

/-- `bps_ceil` is a true ceiling: `x*b ≤ ceil*B < x*b + B`, and it dominates the floor by ≤ 1. -/
theorem bpsCeil_spec (x b : Nat) (hb : b ≤ BPS) :
    ∃ c, bpsCeil x b = some c ∧ x * b ≤ c * BPS ∧ c * BPS < x * b + BPS ∧
      x * b / BPS ≤ c ∧ c ≤ x * b / BPS + 1 := by
  have hB : 0 < BPS := by decide
  refine ⟨_, by unfold bpsCeil; rw [ite_neg' (by omega)], ?_⟩
  -- name the atoms
  have hx : x * b = BPS * ((x / BPS) * b) + (x % BPS) * b := by
    conv => lhs; rw [← Nat.div_add_mod x BPS]
    rw [Nat.add_mul, Nat.mul_assoc]
  have hr := Nat.div_add_mod ((x % BPS) * b) BPS
  have hrlt := Nat.mod_lt ((x % BPS) * b) hB
  have hfl : x * b / BPS = (x / BPS) * b + ((x % BPS) * b) / BPS := (bpsDecomp_floor x b).symm
  generalize (x / BPS) * b = q at hx hfl ⊢
  generalize (x % BPS) * b = r at hx hr hrlt hfl ⊢
  generalize x * b = xb at hx hfl ⊢
  generalize r / BPS = rq at hr hfl ⊢
  generalize r % BPS = rm at hr hrlt ⊢
  subst hx
  rw [hfl]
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

/-! ===========================================================================
    PART A: pure waterfall
    =========================================================================== -/

/-- `tranche_split`: `(senior, junior) = (min V C, V - min V C)`. -/
def split (V C : Nat) : Nat × Nat := (min V C, V - min V C)

/-- **A1 `tranche_conservation`**: senior + junior = V exactly. -/
theorem tranche_conservation (V C : Nat) : (split V C).1 + (split V C).2 = V := by
  simp only [split]; omega

/-- **A2 `senior_le_claim`**. (Strengthened: also `senior ≤ V`.) -/
theorem senior_le_claim (V C : Nat) : (split V C).1 ≤ C ∧ (split V C).1 ≤ V := by
  simp only [split]; omega

/-- **A3 `junior_absorbs_first`**: any junior value means the senior is whole. -/
theorem junior_absorbs_first (V C : Nat) (h : 0 < (split V C).2) : (split V C).1 = C := by
  simp only [split] at *; omega

/-- **A4 `senior_short_junior_zero`**: a senior shortfall means the junior is wiped out. -/
theorem senior_short_junior_zero (V C : Nat) (h : (split V C).1 < C) : (split V C).2 = 0 := by
  simp only [split] at *; omega

/-- Strengthening of A3/A4 — loss ordering: a loss `L` hits the junior first, the senior only
    for the part exceeding the junior (`senior' = senior - (L - junior)`). -/
theorem loss_junior_first (V C L : Nat) (hL : L ≤ V) :
    (split (V - L) C).2 = (split V C).2 - L ∧
    (split (V - L) C).1 = (split V C).1 - (L - (split V C).2) := by
  simp only [split]; omega

example : 0 < (split 150 100).2 ∧ (split 90 100).1 < 100 := by decide  -- A3/A4 non-vacuity

/-! ### A5 — path independence over a fee-accrual / fee-crank book model -/

/-- Bound-vault books: backing NAV, harvestable (not-yet-cranked) fee leg, LP value, senior claim
    `C`, and the senior fee share in bps. -/
structure Books where
  backing     : Nat
  harvestable : Nat
  lp          : Nat
  claim       : Nat
  sbps        : Nat
  deriving DecidableEq, Repr

/-- `vault_value = backing + harvestable + lp`. -/
def Books.V (b : Books) : Nat := b.backing + b.harvestable + b.lp

/-- `effective_senior_claim = C + floor(harvestable * sbps / B)`. -/
def Books.cEff (b : Books) : Nat := b.claim + b.harvestable * b.sbps / BPS

/-- Fee crank / harvest / LP P&L operations. -/
inductive BookOp
  | accrue (f : Nat)   -- LP fees accrue into the harvestable leg
  | crank (f : Nat)    -- crank `min f harvestable` of the leg into backing; senior part to `C`
  | lpGain (f : Nat)
  | lpLoss (f : Nat)
  deriving DecidableEq, Repr

def BookOp.step : BookOp → Books → Books
  | .accrue f, b => { b with harvestable := b.harvestable + f }
  | .crank f, b =>
      let g := min f b.harvestable
      { b with backing := b.backing + g, harvestable := b.harvestable - g,
               claim := b.claim + g * b.sbps / BPS }
  | .lpGain f, b => { b with lp := b.lp + f }
  | .lpLoss f, b => { b with lp := b.lp - f }

def runOps (b : Books) : List BookOp → Books
  | [] => b
  | o :: os => runOps (o.step b) os

/-- The tranche split of a book state. -/
def Books.split (b : Books) : Nat × Nat := TrancheMath.split b.V b.cEff

/-- **A5 `path_independence`** (frozen form): for ANY two orderings/sequences of fee accruals,
    cranks and LP P&L from the same start, if they reach the same `(V, C_eff)`, the tranche split
    is the same. -/
theorem path_independence (b : Books) (ops₁ ops₂ : List BookOp)
    (hV : (runOps b ops₁).V = (runOps b ops₂).V)
    (hC : (runOps b ops₁).cEff = (runOps b ops₂).cEff) :
    (runOps b ops₁).split = (runOps b ops₂).split := by
  simp only [Books.split, hV, hC]

/-- Rounding lemma: floors of a split sum lose at most one unit. -/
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
  · -- B*(qa+qc) ≤ a + c < B*(qs+1)
    apply Nat.le_of_not_lt; intro hcon
    have : qs + 1 ≤ qa + qc := hcon
    have h1 : B * (qs + 1) ≤ B * (qa + qc) := Nat.mul_le_mul_left B this
    rw [Nat.mul_add, Nat.mul_add] at h1; omega
  · apply Nat.le_of_not_lt; intro hcon
    have : qa + qc + 2 ≤ qs := hcon
    have h1 : B * (qa + qc + 2) ≤ B * qs := Nat.mul_le_mul_left B this
    rw [Nat.mul_add, Nat.mul_add] at h1; omega

/-- **A5 strengthening — crank preserves V exactly.** -/
theorem crank_preserves_V (b : Books) (f : Nat) : ((BookOp.crank f).step b).V = b.V := by
  simp only [BookOp.step, Books.V]; omega

/-- **A5 strengthening — crank dust bound.** One crank never raises `C_eff` and lowers it by
    at most one atom (the dust goes to the junior; senior + junior = V is untouched). -/
theorem crank_ceff_bounds (b : Books) (f : Nat) :
    ((BookOp.crank f).step b).cEff ≤ b.cEff ∧ b.cEff ≤ ((BookOp.crank f).step b).cEff + 1 := by
  simp only [BookOp.step, Books.cEff]
  have hB : 0 < BPS := by decide
  have hg : min f b.harvestable + (b.harvestable - min f b.harvestable) = b.harvestable := by omega
  have key := floor_add_bounds (min f b.harvestable * b.sbps)
    ((b.harvestable - min f b.harvestable) * b.sbps) BPS hB
  rw [← Nat.add_mul, hg] at key
  omega

/-- **A5 strengthening — crank moves value only senior → junior, by ≤ 1 atom.** -/
theorem crank_split_bounds (b : Books) (f : Nat) :
    let b' := (BookOp.crank f).step b
    b'.split.1 ≤ b.split.1 ∧ b.split.1 ≤ b'.split.1 + 1 ∧
    b.split.2 ≤ b'.split.2 ∧ b'.split.1 + b'.split.2 = b.split.1 + b.split.2 := by
  have hV := crank_preserves_V b f
  have hC := crank_ceff_bounds b f
  simp only [Books.split, split] at *
  omega

/-! ### A6 — fee split -/

/-- `split_fee`: `(floor(fee*bps/B), fee - that)`, fail-closed on `bps > B`. -/
def splitFee (fee bps : Nat) : Option (Nat × Nat) :=
  (bpsFloor fee bps).map fun s => (s, fee - s)

/-- **A6 `split_fee`**: for `bps ≤ 10000` the crank split exists, sums to `fee` EXACTLY, and the
    senior part is `floor(fee*bps/10000)`. (Strengthened: `bps > 10000` fails closed.) -/
theorem split_fee_exact (fee bps : Nat) (hb : bps ≤ BPS) :
    ∃ s j, splitFee fee bps = some (s, j) ∧ s + j = fee ∧ s = fee * bps / BPS := by
  have hle : fee * bps / BPS ≤ fee :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm BPS fee]; exact Nat.mul_le_mul_left fee hb)
  refine ⟨fee * bps / BPS, fee - fee * bps / BPS, ?_, by omega, rfl⟩
  simp [splitFee, bpsFloor_eq fee bps hb]

theorem split_fee_fail_closed (fee bps : Nat) (hb : BPS < bps) : splitFee fee bps = none := by
  simp [splitFee, bpsFloor, hb]

example : splitFee 101 8_000 = some (80, 21) := by decide  -- Rust unit test, A6 non-vacuity

/-! ===========================================================================
    PART B: senior share math
    =========================================================================== -/

/-- Senior (Earn) deposit mint: `(minted, newTotalShares)`.
    * Genesis (`S = 0`): Issue-#13 dead shares (`amount > DEAD`, minted `amount - DEAD`,
      `S' = senior + amount`) — SPEC DEPARTURE 2 (toward Toly's rule).
    * `senior = 0` with shares outstanding fails closed (V2.2).
    * Otherwise `floor(amount * S / senior)`; a zero mint is refused (V2.2 handler, "Note 1"). -/
def seniorMint (amount S senior : Nat) : Option (Nat × Nat) :=
  if S = 0 then
    if DEAD < amount then some (amount - DEAD, senior + amount) else none
  else if senior = 0 then none
  else
    let m := amount * S / senior
    if m = 0 then none else some (m, S + m)

/-- Senior redemption payout: `floor(shares * senior / S)`; `S = 0` or `shares > S` fail closed. -/
def seniorRedeem (shares S senior : Nat) : Option Nat :=
  if S = 0 ∨ S < shares then none else some (shares * senior / S)

/-- Senior claim after redemption: `C - floor(shares * C / S)`. -/
def claimAfterRedeem (C shares S : Nat) : Option Nat :=
  if S = 0 ∨ S < shares then none else some (C - shares * C / S)

/-- Admitted redemption (helper, proved). -/
theorem seniorRedeem_ok (shares S senior : Nat) (hS : 0 < S) (h : shares ≤ S) :
    seniorRedeem shares S senior = some (shares * senior / S) := by
  unfold seniorRedeem
  simp only [show ¬(S = 0 ∨ S < shares) by omega, ↓reduceIte]

/-- Tie to `PercolatorVault`: every admitted senior mint equals `pvMintSharesNat` with the
    senior tranche value as `navDep`. -/
theorem seniorMint_agrees_pvMint (amount S senior m S' : Nat)
    (h : seniorMint amount S senior = some (m, S')) :
    pvMintSharesNat amount S senior = (m, S') := by
  unfold seniorMint at h
  unfold pvMintSharesNat
  by_cases hS : S = 0
  · simp only [hS, ite_true] at h ⊢
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · exact absurd h (by simp)
  · simp only [hS, ite_false] at h ⊢
    by_cases hz : senior = 0
    · simp [hz] at h
    · simp only [hz, ite_false] at h ⊢
      split at h
      · exact absurd h (by simp)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl

/-- **B1 `senior_mint_no_dilution`**: with `S > 0`, `senior > 0`, `minted = floor(amount*S/senior)`:
    `(senior + amount) * S ≥ senior * (S + minted)` (incumbent per-share value never drops).
    (Strengthened: also `minted * senior ≤ amount * S`, and it holds for the `seniorMint` output.) -/
theorem senior_mint_no_dilution (amount S senior : Nat) (_hS : 0 < S) (hs : 0 < senior) :
    let minted := amount * S / senior
    minted * senior ≤ amount * S ∧ senior * (S + minted) ≤ (senior + amount) * S :=
  Percolator.Verify.T6.lp_mint_le_prorata amount S senior hs

theorem seniorMint_no_dilution (amount S senior m S' : Nat) (hS : 0 < S)
    (h : seniorMint amount S senior = some (m, S')) :
    S' = S + m ∧ senior * S' ≤ (senior + amount) * S := by
  unfold seniorMint at h
  have hS0 : S ≠ 0 := by omega
  by_cases hz : senior = 0
  · simp [hS0, hz] at h
  · simp only [hS0, hz, ite_false] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, (senior_mint_no_dilution amount S senior hS (by omega)).2⟩

/-- **B2 `senior_redeem_le_prorata`**: `payout * S ≤ shares * senior` (strengthened: `payout ≤
    senior`, and the remaining holders' per-share value never drops). -/
theorem senior_redeem_le_prorata (shares S senior payout : Nat)
    (h : seniorRedeem shares S senior = some payout) :
    payout * S ≤ shares * senior ∧ payout ≤ senior ∧
    senior * (S - shares) ≤ (senior - payout) * S := by
  unfold seniorRedeem at h
  split at h
  · exact absurd h (by simp)
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    exact Percolator.Verify.T6.lp_redeem_le_prorata shares S senior (by omega) (by omega)

/-- **B3 `senior_roundtrip_no_profit`**: deposit `amount`, then redeem all minted shares against
    the post-deposit senior value `senior + amount` and supply `S'`: payout ≤ amount.
    Covers BOTH genesis (dead shares) and the incumbent case. -/
theorem senior_roundtrip_no_profit (amount S senior m S' : Nat)
    (h : seniorMint amount S senior = some (m, S')) :
    ∃ payout, seniorRedeem m S' (senior + amount) = some payout ∧ payout ≤ amount := by
  unfold seniorMint at h
  by_cases hS : S = 0
  · simp only [hS, ite_true] at h
    split at h
    · rename_i hA
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hpos : 0 < senior + amount := by omega
      refine ⟨_, seniorRedeem_ok _ _ _ hpos (by omega), ?_⟩
      rw [Nat.mul_div_cancel _ hpos]; omega
    · exact absurd h (by simp)
  · simp only [hS, ite_false] at h
    by_cases hz : senior = 0
    · simp [hz] at h
    · simp only [hz, ite_false] at h
      split at h
      · exact absurd h (by simp)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hSpos : 0 < S := Nat.pos_of_ne_zero hS
        refine ⟨_, seniorRedeem_ok _ _ _ (Nat.lt_of_lt_of_le hSpos (Nat.le_add_right _ _))
          (Nat.le_add_left _ _),
          Percolator.Verify.T6.lp_roundtrip_no_profit amount S senior hSpos
            (Nat.pos_of_ne_zero hz)⟩

/-- **B4 `senior_claim_after_redemption_no_dilution`**: with `C' = C - floor(shares*C/S)` and
    `S' = S - shares`, the remaining per-share claim never drops: `C' * S ≥ C * S'`. -/
theorem senior_claim_after_redemption_no_dilution (C shares S C' : Nat)
    (h : claimAfterRedeem C shares S = some C') :
    C * (S - shares) ≤ C' * S := by
  unfold claimAfterRedeem at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h; subst h
    exact (Percolator.Verify.T6.lp_redeem_le_prorata shares S C (by omega) (by omega)).2.2

/-! ### B5 — sequential redemptions are solvent -/

/-- Run a list of senior share burns sequentially. State `(senior, S)`; each burn pays
    `floor(b * senior / S)` and debits both. Returns total paid, or `none` if any burn is refused. -/
def redeemAll : Nat → Nat → List Nat → Option (Nat × Nat × Nat)   -- (paid, senior', S')
  | senior, S, [] => some (0, senior, S)
  | senior, S, b :: bs =>
      match seniorRedeem b S senior with
      | none => none
      | some p =>
          match redeemAll (senior - p) (S - b) bs with
          | none => none
          | some (paid, sen', S') => some (p + paid, sen', S')

/-- Exact conservation of a sequential redemption run: paid + remaining senior = initial senior. -/
theorem redeemAll_conserves (bs : List Nat) :
    ∀ senior S paid sen' S', redeemAll senior S bs = some (paid, sen', S') →
      paid + sen' = senior ∧ S' + bs.sum = S := by
  induction bs with
  | nil => intro senior S paid sen' S' h; simp [redeemAll] at h; simp; omega
  | cons b bs ih =>
    intro senior S paid sen' S' h
    simp only [redeemAll] at h
    cases hr : seniorRedeem b S senior with
    | none => simp [hr] at h
    | some p =>
      simp only [hr] at h
      have hp := (senior_redeem_le_prorata b S senior p hr).2.1
      have hbS : b ≤ S := by unfold seniorRedeem at hr; split at hr <;> simp_all <;> omega
      cases hrest : redeemAll (senior - p) (S - b) bs with
      | none => simp [hrest] at h
      | some t =>
        obtain ⟨paid', sen'', S''⟩ := t
        simp only [hrest] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have := ih _ _ _ _ _ hrest
        simp only [List.sum_cons]; omega

/-- Any list of burns whose sum is ≤ `S` is admitted (with `S > 0`, never refused part-way),
    provided each burn is positive or `S` stays positive — we state it for the always-admitted
    case: every prefix leaves `S > 0` or the list is exhausted. -/
theorem redeemAll_admitted (bs : List Nat) :
    ∀ senior S, bs.sum ≤ S → (bs = [] ∨ 0 < S) → (∀ b ∈ bs, 0 < b) →
      (∃ r, redeemAll senior S bs = some r) := by
  induction bs with
  | nil => intro senior S _ _ _; exact ⟨_, rfl⟩
  | cons b bs ih =>
    intro senior S hsum hS hpos
    simp only [List.sum_cons] at hsum
    have hS' : 0 < S := by
      rcases hS with h | h
      · exact absurd h (by simp)
      · exact h
    have hb : 0 < b := hpos b (by simp)
    have hr : seniorRedeem b S senior = some (b * senior / S) :=
      seniorRedeem_ok b S senior hS' (by omega)
    obtain ⟨r, hrest⟩ := ih (senior - b * senior / S) (S - b) (by omega)
      (by
        cases bs with
        | nil => exact Or.inl rfl
        | cons b2 bs2 =>
          have : 0 < b2 := hpos b2 (by simp)
          simp only [List.sum_cons] at hsum
          exact Or.inr (by omega))
      (fun x hx => hpos x (by simp [hx]))
    obtain ⟨paid, sen', S'⟩ := r
    exact ⟨(b * senior / S + paid, sen', S'), by simp only [redeemAll, hr, hrest]⟩

/-- **B5 `sum_redemptions_solvent`**: for ANY list of share burns run sequentially (each priced
    pro-rata on the then-current senior value and supply), the total paid out never exceeds the
    initial senior tranche value; and the burns summing to ≤ `S` are all admitted.
    (Strengthened: exact conservation `paid + remaining = senior`.) -/
theorem sum_redemptions_solvent (bs : List Nat) (senior S : Nat)
    (hsum : bs.sum ≤ S) (hS : 0 < S) (hpos : ∀ b ∈ bs, 0 < b) :
    ∃ paid sen' S', redeemAll senior S bs = some (paid, sen', S') ∧
      paid ≤ senior ∧ paid + sen' = senior := by
  obtain ⟨⟨paid, sen', S'⟩, h⟩ := redeemAll_admitted bs senior S hsum (Or.inr hS) hpos
  have := redeemAll_conserves bs senior S paid sen' S' h
  exact ⟨paid, sen', S', h, by omega, this.1⟩

/-- Snapshot variant: pricing every burn against the SAME `(senior, S)` also pays ≤ senior. -/
theorem sum_redemptions_snapshot_solvent (bs : List Nat) (senior S : Nat)
    (hsum : bs.sum ≤ S) (hS : 0 < S) :
    (bs.map fun b => b * senior / S).sum ≤ senior := by
  have hstep : ∀ bs : List Nat, (bs.map fun b => b * senior / S).sum ≤ bs.sum * senior / S := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.le_trans (Nat.add_le_add_left ih _) (floor_add_bounds _ _ S hS).1
  refine Nat.le_trans (hstep bs) (Nat.div_le_of_le_mul ?_)
  exact Nat.mul_le_mul_right senior hsum

/-! ### B6 — genesis dead shares -/

/-- **B6 `genesis_dead_shares`** (`first_deposit_locks_donation` analogue): at senior genesis with
    any pre-existing senior value `don` (donated / backlog), an admitted deposit
      1. locks `don + DEAD` unowned shares (`minted + DEAD + don = S'`, `DEAD = 1000`),
      2. immediate full redemption returns `amount - DEAD < amount` (donation NOT captured),
      3. agrees exactly with `PercolatorVault.pvMintSharesNat`. -/
theorem genesis_dead_shares (don amount m S' : Nat)
    (h : seniorMint amount 0 don = some (m, S')) :
    DEAD < amount ∧ m = amount - DEAD ∧ m + DEAD + don = S' ∧
    seniorRedeem m S' (don + amount) = some (amount - DEAD) ∧ amount - DEAD < amount ∧
    pvMintSharesNat amount 0 don = (m, S') := by
  have hpv := seniorMint_agrees_pvMint amount 0 don m S' h
  unfold seniorMint at h
  simp only [ite_true] at h
  split at h
  · rename_i hA
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hD : DEAD < amount := hA
    have hD1 := DEAD_eq
    refine ⟨hD, rfl, ?_, ?_, ?_, hpv⟩
    · omega
    · rw [seniorRedeem_ok _ _ _ (by omega) (by omega), Nat.mul_div_cancel _ (by omega)]
    · omega
  · exact absurd h (by simp)

-- Part B non-vacuity witnesses
example : seniorMint 1_000_000 0 0 = some (999_000, 1_000_000) := by decide
example : seniorMint 500 1_000 2_000 = some (250, 1_250) := by decide
example : seniorRedeem 100 1_000 2_000 = some 200 := by decide
example : claimAfterRedeem 2_000 100 1_000 = some 1_800 := by decide
example : redeemAll 2_000 1_000 [100, 300] = some (800, 1_200, 600) := by decide

/-! ===========================================================================
    PART C: junior floor / withdraw gate, senior-deposit impairment gate
    =========================================================================== -/

/-- `junior_floor_atoms = ceil(C * floorBps / B)` (V2.2 rounding; SPEC DEPARTURE 3). -/
def juniorFloor (C floorBps : Nat) : Option Nat := bpsCeil C floorBps

/-- `junior_withdraw_allowed` — EXACT V2.2 port (kept for the refinement lemma below). -/
def juniorWithdrawAllowedV22 (V Ceff backing amount floorBps : Nat) : Bool :=
  if backing < Ceff then false else
    match juniorFloor Ceff floorBps with
    | none => false
    | some fl => decide (amount + fl ≤ (split V Ceff).2)

/-- The frozen C1 statement is FALSE for the bare V2.2 function if `backing > V` is allowed:
    a zero-amount withdrawal with a zero floor is admitted while the senior is impaired.
    (Unreachable on-chain: the handler computes `cover = nav + harvestable ≤ V`.) -/
example : juniorWithdrawAllowedV22 0 1 1 0 0 = true ∧ ¬ (1 + 0 ≤ 0 - 0) := by decide

/-- Port gate: the V2.2 gate plus an explicit non-impairment check `C_eff ≤ V` (fail-closed,
    SPEC DEPARTURE 5). Equal to the V2.2 gate whenever `backing ≤ V`
    (`juniorWithdrawAllowed_eq_v22`), which every V2.2 call site satisfies. -/
def juniorWithdrawAllowed (V Ceff backing amount floorBps : Nat) : Bool :=
  if V < Ceff then false else juniorWithdrawAllowedV22 V Ceff backing amount floorBps

/-- Refinement: under the call-site relation `backing ≤ V` the port gate IS the V2.2 gate. -/
theorem juniorWithdrawAllowed_eq_v22 (V Ceff backing amount floorBps : Nat) (hbV : backing ≤ V) :
    juniorWithdrawAllowed V Ceff backing amount floorBps =
      juniorWithdrawAllowedV22 V Ceff backing amount floorBps := by
  unfold juniorWithdrawAllowed
  by_cases h : V < Ceff
  · simp only [h, ↓reduceIte]
    unfold juniorWithdrawAllowedV22
    simp only [show backing < Ceff by omega, ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-- **C1 `junior_withdraw_keeps_floor`**: an allowed junior withdrawal of `amount` leaves
    `V' = V - amount ≥ C_eff + ceil(C_eff*floorBps/B)` — the junior cannot pull below the senior
    claim plus the floor. Strengthened: `amount ≤ V`, `backing ≥ C_eff` (seniors keep their
    liquidity), the post-withdraw senior tranche is still whole (`split V' C_eff = (C_eff, _)`),
    and the frozen FLOOR form holds as a corollary (`ceil ≥ floor`). -/
theorem junior_withdraw_keeps_floor (V Ceff backing amount floorBps : Nat)
    (h : juniorWithdrawAllowed V Ceff backing amount floorBps = true) :
    amount ≤ V ∧ Ceff ≤ backing ∧
    (∃ fl, juniorFloor Ceff floorBps = some fl ∧ Ceff * floorBps ≤ fl * BPS ∧
        Ceff + fl ≤ V - amount) ∧
    Ceff + Ceff * floorBps / BPS ≤ V - amount ∧
    (split (V - amount) Ceff).1 = Ceff := by
  unfold juniorWithdrawAllowed at h
  by_cases hVC : V < Ceff
  · simp [hVC] at h
  simp only [hVC, ↓reduceIte] at h
  unfold juniorWithdrawAllowedV22 at h
  split at h
  · exact absurd h (by simp)
  · rename_i hb
    split at h
    · exact absurd h (by simp)
    · rename_i fl hfl
      have hle : amount + fl ≤ (split V Ceff).2 := of_decide_eq_true h
      have hbps : floorBps ≤ BPS := by
        unfold juniorFloor bpsCeil at hfl; split at hfl <;> simp_all <;> omega
      obtain ⟨c, hc, hlo, _, hfloor, _⟩ := bpsCeil_spec Ceff floorBps hbps
      have hcf : c = fl := by unfold juniorFloor at hfl; rw [hc] at hfl; exact Option.some.inj hfl
      subst hcf
      simp only [split] at hle
      refine ⟨by omega, by omega, ⟨c, hfl, hlo, by omega⟩, by omega, ?_⟩
      simp only [split]; omega

/-- C1 for the EXACT V2.2 gate, under the call-site relation `backing ≤ V`. -/
theorem junior_withdraw_keeps_floor_v22 (V Ceff backing amount floorBps : Nat)
    (hbV : backing ≤ V)
    (h : juniorWithdrawAllowedV22 V Ceff backing amount floorBps = true) :
    Ceff + Ceff * floorBps / BPS ≤ V - amount ∧ (split (V - amount) Ceff).1 = Ceff := by
  rw [← juniorWithdrawAllowed_eq_v22 _ _ _ _ _ hbV] at h
  have := junior_withdraw_keeps_floor V Ceff backing amount floorBps h
  exact ⟨this.2.2.2.1, this.2.2.2.2⟩

/-- `senior_impaired V C_eff := V < C_eff`. -/
def seniorImpaired (V Ceff : Nat) : Bool := decide (V < Ceff)

/-- Senior deposit admission (V2.2 tag-77 order): refuse if impaired, else mint against `C_eff`. -/
def seniorDeposit (V Ceff amount S : Nat) : Option (Nat × Nat) :=
  if seniorImpaired V Ceff then none else seniorMint amount S Ceff

/-- **C2 `impaired_blocks_senior_deposit`**. (Strengthened: an admitted deposit implies the
    senior tranche is whole, `(split V C_eff).1 = C_eff`.) -/
theorem impaired_blocks_senior_deposit (V Ceff amount S : Nat)
    (h : seniorImpaired V Ceff = true) : seniorDeposit V Ceff amount S = none := by
  simp [seniorDeposit, h]

theorem senior_deposit_admitted_whole (V Ceff amount S : Nat) (r : Nat × Nat) (h : seniorDeposit V Ceff amount S = some r) :
    (split V Ceff).1 = Ceff := by
  unfold seniorDeposit seniorImpaired at h
  by_cases hi : V < Ceff
  · simp [hi] at h
  · simp only [split]; omega

-- Part C non-vacuity witnesses (V2.2 unit tests)
example : juniorWithdrawAllowed 150 100 100 40 1_000 = true := by decide
example : juniorWithdrawAllowed 150 100 100 41 1_000 = false := by decide
example : juniorWithdrawAllowed 1_000 100 99 1 0 = false := by decide
example : juniorWithdrawAllowed 70 0 0 70 1_000 = true := by decide
example : seniorImpaired 90 100 = true := by decide
example : seniorDeposit 150 100 50 1_000 = some (500, 1_500) := by decide

end Percolator.TrancheMath
