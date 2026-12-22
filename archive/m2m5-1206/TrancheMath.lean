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
  2'. **AMENDMENT v3 / Decision 3 + gfloor = 1000 DECISION (Khubair, 4 Dec 2026 05:06 GMT).**
     The senior mint is the V2.2 pure fn with its 1:1 genesis (`seniorMintV22`, N1) wrapped in the
     V2.2 tag-75 (deposit) PROCESSOR rule `seniorMintProc F` (v16_program.rs:32522–32559), and the
     port SHIPS `F = GFLOOR = LP_VAULT_MINIMUM_LIQUIDITY = 1000` — exactly shipped V2.2: the first
     senior deposit must exceed 1000, the depositor gets `amount - 1000`, the supply grows by the
     full `amount`, and the 1000-share difference is dead supply never minted to any account and
     never redeemable (`n2c_processor_genesis_floor`, `gfloor_genesis_cost`). This SUPERSEDES the
     earlier "port ships gfloor = 0" decision.
     *Relation to Toly's spec:* with `F = 1000` the "no dead shares" departure DISAPPEARS at senior
     genesis: like `PercolatorVault`'s `DEAD_PV_SHARES = 1000`, 1000 unowned shares are created at
     the first deposit (`DEAD_eq`). Residual difference (precise): Toly mints `amount - DEAD` and
     sets the supply to `senior + amount` (`seniorMint`, Issue-#13 rule, which also counts any
     pre-existing senior value); V2.2/the port take the 1:1 pure-fn share count `amount` as the
     supply and reset the claim to `amount` at genesis (tag 75 claim reset). On a fresh vault
     (`senior = 0`) the two are EQUAL (`gfloor_genesis_eq_toly`).
     Exposure (proved, kernel-generic in `F`): victim loss ≤ one post-deposit share price
     (`n2a_victim_loss_bound`, `victim_loss_bound_gen`); with `F ≥ 1` a single victim cannot be
     skimmed for profit (`n2b_donor_no_profit_with_floor`); with `F = 1000` (`S ≥ 1000` in every
     reachable state with shares) victim loss ≤ `(C - S)/1001 + 2` (`n2c_worst_case_processor`,
     `victim_loss_gfloor`) and the self-ratchet cycle moves the price by < `(p + 1)/1001` per
     cycle (`ratchet_cycle_blocked`, from `deposit_price_step` / `redeem_price_step`).
     RESIDUAL: the genesis depositor forfeits the dead shares' value (1000 atoms at price 1;
     later, the dead shares' pro-rata slice) — a cost to the attacker/first depositor, not a
     theft from anyone else.
     *REJECTED VARIANT `F = 0` (kept as proved facts, not shipped):* Decision 3 read literally
     (pure 1:1 genesis, no floor). There a donor CAN skim (`n2b_profitable_skim_floor0`, profit ≤
     victim loss, worst case ≈ d/2 at S = 1, `n2c_worst_case_S1`), and a sole `S = 1` holder can
     SELF-RATCHET from one 1-atom senior fee crank (review P1-4, `self_ratchet_cycle`: deposit
     `2C-1`, redeem 1; ≤ 1.5× per cycle, `self_ratchet_growth_bound`; next depositor loses ≤
     `(C-1)/2 + 1`, `self_ratchet_victim_loss`; review witness `C = 2 → 13`, victim `25 → 19`).
     *Spec-compliant alternative:* Toly's own `seniorMint` / `DEAD_PV_SHARES` rule (item 2 below,
     retained and proved as `genesis_dead_shares` / `seniorMint_agrees_pvMint`).
  2. **(v1/v2, SUPERSEDED by 2'; retained as the spec-compliant alternative) Genesis dead shares added to the senior mint (departure from
     V2.2 Rust, TOWARD Toly's spec).** V2.2 `senior_shares_for_deposit` mints 1:1 at `S = 0` with no dead shares. This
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

/-! ### B6 — genesis dead shares

    **SUPERSEDED by Amendment v3 (Decision 3).** `seniorMint` / `genesis_dead_shares` model the
    `PercolatorVault` dead-share rule; they stay as PROVED facts about the spec-compliant
    alternative ("re-enable DEAD"). The V2.2 rules the port now follows are `seniorMintV22`
    (pure fn, N1) and `seniorMintProc` (tag-75 deposit processor, N2c) at the end of this file. -/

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

/-- Senior deposit admission (V2.2 tag-75 deposit order): refuse if impaired, else mint against `C_eff`. -/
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

/-! ===========================================================================
    AMENDMENT v3 — DECISION 3: V2.2 1:1 senior genesis (N1, N2a–c)
    =========================================================================== -/

/-- EXACT port of `vault_lp_v18::senior_shares_for_deposit`, returning
    `(minted, post-deposit senior value)`: genesis (`S = 0`) mints `amount` 1:1 with NO dead
    shares; `senior = 0` with supply fails closed; otherwise `floor(amount * S / senior)`
    (the pure fn does not refuse a zero mint — the processor does, see `seniorMintProc`). -/
def seniorMintV22 (amount S senior : Nat) : Option (Nat × Nat) :=
  if S = 0 then some (amount, senior + amount)
  else if senior = 0 then none
  else some (amount * S / senior, senior + amount)

/-- **N1 `genesis_v22_one_to_one`** (frozen form): the V2.2 genesis mints exactly `amount`. -/
theorem genesis_v22_one_to_one (amount senior : Nat) :
    seniorMintV22 amount 0 senior = some (amount, senior + amount) := by
  simp [seniorMintV22]

example : seniorMintV22 1 0 0 = some (1, 1) := genesis_v22_one_to_one 1 0

/-- `LP_VAULT_MINIMUM_LIQUIDITY` (v16_program.rs:1045). -/
def LP_VAULT_MINIMUM_LIQUIDITY : Nat := 1_000

/-- Tag-75 (deposit) PROCESSOR rule (`handle_deposit_to_lp_vault`, v16_program.rs:32522–32559) with a
    genesis floor `F`: shares from the pure fn; zero shares refused (Custom 41); at genesis the
    depositor gets `shares - F` (must be `> 0`, Custom 50) while the supply grows by the FULL
    `shares`, so `F` shares are dead. Returns `(minted to depositor, new supply)`.
    V2.2 ships `F = LP_VAULT_MINIMUM_LIQUIDITY`, and so does the port (`GFLOOR`, Khubair 4 Dec
    05:06); `F = 0` (Decision 3 read literally) is the REJECTED variant. -/
def seniorMintProc (F amount S senior : Nat) : Option (Nat × Nat) :=
  match seniorMintV22 amount S senior with
  | none => none
  | some (sh, _) =>
    if sh = 0 then none
    else if S = 0 then (if F < sh then some (sh - F, S + sh) else none)
    else some (sh, S + sh)

/-- With `F = 0` the processor is the pure V2.2 fn plus the zero-mint refusal. -/
theorem seniorMintProc_zero_floor (amount S senior m S' : Nat)
    (h : seniorMintProc 0 amount S senior = some (m, S')) :
    0 < m ∧ S' = S + m ∧ seniorMintV22 amount S senior = some (m, senior + amount) := by
  unfold seniorMintProc at h
  unfold seniorMintV22 at h ⊢
  by_cases hS : S = 0
  · simp only [hS, ↓reduceIte] at h ⊢
    by_cases ha : amount = 0
    · simp [ha] at h
    · simp only [ha, ↓reduceIte, show 0 < amount by omega, Nat.sub_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨by omega, by omega, rfl⟩
  · simp only [hS, ↓reduceIte] at h ⊢
    by_cases hz : senior = 0
    · simp [hz] at h
    · simp only [hz, ↓reduceIte] at h ⊢
      by_cases hm : amount * S / senior = 0
      · simp [hm] at h
      · simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨Nat.pos_of_ne_zero hm, rfl, rfl⟩

example : seniorMintProc 0 5 0 0 = some (5, 5) := by decide

/-- **N2c (floor PRESENT in the processor)**: the V2.2 tag-75 deposit genesis locks
    `LP_VAULT_MINIMUM_LIQUIDITY = 1000` dead shares: a genesis deposit of `amount` is admitted iff
    `amount > 1000`, mints `amount - 1000` to the depositor and sets the supply to `amount`. -/
theorem n2c_processor_genesis_floor (amount senior : Nat) :
    seniorMintProc LP_VAULT_MINIMUM_LIQUIDITY amount 0 senior =
      if 1_000 < amount then some (amount - 1_000, amount) else none := by
  unfold seniorMintProc seniorMintV22 LP_VAULT_MINIMUM_LIQUIDITY
  by_cases ha : amount = 0
  · simp [ha]
  · simp only [↓reduceIte, ha, Nat.zero_add]

example : seniorMintProc LP_VAULT_MINIMUM_LIQUIDITY 1_500 0 0 = some (500, 1_500) := by decide
example : seniorMintProc LP_VAULT_MINIMUM_LIQUIDITY 1_000 0 0 = none := by decide

/-! ### N2 — first-depositor / donation exposure (pure kernel)

Scenario (frozen): genesis deposit `a0` ⇒ supply `S = a0`, senior value `senior0 = a0`; a donor
raises the senior value by `d` (in V2.2 the ONLY channel is the senior fee-share crank,
`BookOp.crank`: a direct token donation raises `V` but not `C`, so it lands in the JUNIOR —
`split` caps the senior at `C`); then a victim deposits `av` at senior value `P = a0 + d`:
`mv = floor(av*S/P)` (must be `> 0`, the processor refuses a zero mint) and can immediately
redeem `floor(mv*(P+av)/(S+mv))`. -/

/-- Victim `(shares, immediately redeemable)` at supply `S`, senior value `P`. -/
def n2Victim (S P av : Nat) : Nat × Nat :=
  (av * S / P, (av * S / P) * (P + av) / (S + av * S / P))

/-- The frozen N2a bound `loss ≤ d*mv/(S+mv) + 1` is FALSE (not only by rounding: in reals the
    loss here is 3.25 > 2.75 + 0). Counter-witness `a0 = 3, d = 11, av = 9`: `mv = 1`,
    redeemable `5`, loss `4 > 11*1/4 + 1 = 3`. -/
theorem n2a_frozen_form_false :
    let S := 3; let d := 11; let av := 9
    let mv := (n2Victim S (S + d) av).1; let red := (n2Victim S (S + d) av).2
    0 < mv ∧ ¬ (av - red ≤ d * mv / (S + mv) + 1) := by decide

/-- **N2a `victim_loss_bound`** (corrected, PROVED): the victim's loss is at most one
    post-deposit share price: `loss ≤ (d + S - 1)/(S + mv) + 1`. The skim is bounded by the value
    the donor/first depositor put in (`d` plus their own `S`), divided over `S + mv ≥ S + 1`. -/
theorem n2a_victim_loss_bound (S d av : Nat) (hS : 0 < S)
    (hmv : 0 < (n2Victim S (S + d) av).1) :
    av - (n2Victim S (S + d) av).2 ≤ (d + S - 1) / (S + (n2Victim S (S + d) av).1) + 1 := by
  simp only [n2Victim] at *
  generalize hmvdef : av * S / (S + d) = mv at *
  have hP : 0 < S + d := by omega
  have hT : 0 < S + mv := by omega
  -- floor facts
  have h2 : av * S < (S + d) * (mv + 1) := by
    rw [← hmvdef]; exact Nat.lt_mul_div_succ (av * S) hP
  have h1 : mv * (S + d + av) < (S + mv) * (mv * (S + d + av) / (S + mv) + 1) :=
    Nat.lt_mul_div_succ _ hT
  have h3 : d + S - 1 < (S + mv) * ((d + S - 1) / (S + mv) + 1) := Nat.lt_mul_div_succ _ hT
  generalize mv * (S + d + av) / (S + mv) = red at *
  generalize (d + S - 1) / (S + mv) = q at *
  -- expand products into linear facts over product atoms
  have e1 : (S + d) * (mv + 1) = mv * S + mv * d + (S + d) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_comm S mv, Nat.mul_comm d mv]
  have e2 : mv * (S + d + av) = mv * S + mv * d + mv * av := by rw [Nat.mul_add, Nat.mul_add]
  have e3 : (S + mv) * (red + 1) = S * red + mv * red + (S + mv) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  have e4 : (S + mv) * (q + 1) = S * q + mv * q + (S + mv) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  apply Nat.le_of_not_lt
  intro hlt
  have hle : red + q + 2 ≤ av := by omega
  have hm := Nat.mul_le_mul_left (S + mv) hle
  have e5 : (S + mv) * (red + q + 2) = S * red + mv * red + (S * q + mv * q) + 2 * (S + mv) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
  have e6 : (S + mv) * av = av * S + mv * av := by rw [Nat.add_mul, Nat.mul_comm S av]
  rw [e5, e6] at hm
  rw [e1] at h2; rw [e2, e3] at h1; rw [e4] at h3
  omega

example : 0 < (n2Victim 3 14 9).1 := by decide

/-- Donor (= genesis depositor, holding `a0 - F` of the `a0` supply; `F` dead) redeems all after
    the victim. Donor paid `a0 + d`. -/
def n2DonorOut (F a0 d av : Nat) : Nat :=
  (a0 - F) * (a0 + d + av) / (a0 + (n2Victim a0 (a0 + d) av).1)

/-- **N2b EXHIBIT (REJECTED variant floor 0 = Decision 3 literal): a PROFITABLE skim exists.** `a0 = 1, d = 58`:
    the donor pays `59`; a victim depositing `117` gets 1 share and can redeem only `88`; the donor
    redeems `88`. Donor profit `29` = victim loss `29` (= `d/2`). LOGGED AS A FINDING. -/
theorem n2b_profitable_skim_floor0 :
    n2DonorOut 0 1 58 117 = 88 ∧ 1 + 58 < n2DonorOut 0 1 58 117 ∧
    n2Victim 1 59 117 = (1, 88) := by decide

/-- **N2b bound (floor 0)**: the donor's profit never exceeds the victim's loss (the skim is a
    pure transfer from the victim, never value created). -/
theorem n2b_profit_le_victim_loss (a0 d av : Nat) (ha : 0 < a0) :
    n2DonorOut 0 a0 d av ≤ (a0 + d) + (av - (n2Victim a0 (a0 + d) av).2) := by
  simp only [n2DonorOut, n2Victim, Nat.sub_zero]
  generalize av * a0 / (a0 + d) = mv
  have hT : 0 < a0 + mv := by omega
  have hsum := (floor_add_bounds (a0 * (a0 + d + av)) (mv * (a0 + d + av)) (a0 + mv) hT).1
  rw [← Nat.add_mul, Nat.mul_div_cancel_left _ hT] at hsum
  omega

/-- **N2b `donor_no_profit` (any genesis floor `F ≥ 1`, incl. V2.2's processor `F = 1000`)**:
    against a SINGLE victim, once at least one dead share exists the donor/first depositor can
    never take out more than they put in (`a0 + d`), whatever that victim deposits.
    SCOPE (fix1, review P2-2): single-victim only. With `k` victims the donor can collect up to
    `k` rounding losses while having burned only `F` dead-share prices, so `F = 1` does NOT stop
    a two-victim skim (review witness `p2_n2b_two_victims_profit_at_F1`: F = 1, a0 = 1_001,
    d = 1e6, victims 1_999 and 2_001 → donor +994); roughly `F ≥ k` is needed. -/
theorem n2b_donor_no_profit_with_floor (F a0 d av : Nat) (hF : 1 ≤ F) (hFa : F < a0)
    (hmv : 0 < (n2Victim a0 (a0 + d) av).1) :
    n2DonorOut F a0 d av ≤ a0 + d := by
  simp only [n2DonorOut, n2Victim] at *
  generalize hmvdef : av * a0 / (a0 + d) = mv at *
  have hP : 0 < a0 + d := by omega
  have hT : 0 < a0 + mv := by omega
  have h2 : av * a0 < (a0 + d) * (mv + 1) := by rw [← hmvdef]; exact Nat.lt_mul_div_succ _ hP
  -- (a0 - F)(P + av) ≤ (a0 - 1)(P + av)
  have hmono : (a0 - F) * (a0 + d + av) ≤ (a0 - 1) * (a0 + d + av) :=
    Nat.mul_le_mul_right _ (by omega)
  have eY : (a0 - 1) * (a0 + d + av) + (a0 + d + av) = a0 * (a0 + d) + av * a0 := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), Nat.mul_add,
      Nat.mul_comm a0 av]
  have eP : (a0 + d) * (mv + 1) = (a0 + d) * mv + (a0 + d) := by rw [Nat.mul_add, Nat.mul_one]
  have eR : (a0 + mv) * (a0 + d + 1) = a0 * (a0 + d) + (a0 + d) * mv + (a0 + mv) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_comm mv (a0 + d)]
  have hkey : (a0 - F) * (a0 + d + av) < (a0 + mv) * (a0 + d + 1) := by
    rw [eR]; rw [eP] at h2; omega
  have hdiv := Nat.div_mul_le_self ((a0 - F) * (a0 + d + av)) (a0 + mv)
  have hlt : (a0 - F) * (a0 + d + av) / (a0 + mv) * (a0 + mv) < (a0 + d + 1) * (a0 + mv) := by
    rw [Nat.mul_comm (a0 + d + 1)]; omega
  have := Nat.lt_of_mul_lt_mul_right hlt
  omega

example : 0 < (n2Victim 1_500 (1_500 + 10) 3_000).1 := by decide

/-- **N2c worst case at `S = 1` (floor 0)**: the victim's loss is at most `d/2 + 1`, and this is
    attained (`d = 58`: loss `29`, which the donor captures — `n2b_profitable_skim_floor0`). -/
theorem n2c_worst_case_S1 (d av : Nat) (hmv : 0 < (n2Victim 1 (1 + d) av).1) :
    av - (n2Victim 1 (1 + d) av).2 ≤ d / 2 + 1 := by
  have h := n2a_victim_loss_bound 1 d av (by decide) hmv
  have hd : (d + 1 - 1) / (1 + (n2Victim 1 (1 + d) av).1) ≤ d / 2 := by
    rw [Nat.add_sub_cancel]; exact Nat.div_le_div_left (by omega) (by decide)
  omega

example : 117 - (n2Victim 1 (1 + 58) 117).2 = 58 / 2 := by decide

/-- **N2c with the V2.2 processor floor (`S ≥ 1000` after genesis)**: victim loss ≤ `d/1001 + 2`
    — about 0.1% of the donor's injection, and the donor cannot profit
    (`n2b_donor_no_profit_with_floor`). -/
theorem n2c_worst_case_processor (S d av : Nat) (hS : 1_000 ≤ S)
    (hmv : 0 < (n2Victim S (S + d) av).1) :
    av - (n2Victim S (S + d) av).2 ≤ d / 1_001 + 2 := by
  have h := n2a_victim_loss_bound S d av (by omega) hmv
  generalize (n2Victim S (S + d) av).1 = mv at h hmv
  have h1 : (d + S - 1) / (S + mv) ≤ (d + (S + 1)) / (S + 1) :=
    Nat.div_le_div (by omega) (by omega) (by omega)
  rw [Nat.add_div_right d (by omega)] at h1
  have h2 : d / (S + 1) ≤ d / 1_001 := Nat.div_le_div_left (by omega) (by decide)
  omega

example : 0 < (n2Victim 1_000 (1_000 + 50_000) 60_000).1 := by decide

/-! ### fix1 (review P1-1): B1 / B3 for the V2.2 processor mint `seniorMintProc` -/

/-- **B1 (proc)**: an incumbent (`S > 0`) processor mint adds exactly `m` to the supply and never
    dilutes incumbents: `senior * S' ≤ (senior + amount) * S`. -/
theorem seniorMintProc_no_dilution (F amount S senior m S' : Nat) (hS : 0 < S)
    (h : seniorMintProc F amount S senior = some (m, S')) :
    S' = S + m ∧ 0 < m ∧ senior * S' ≤ (senior + amount) * S := by
  unfold seniorMintProc seniorMintV22 at h
  have hS0 : S ≠ 0 := by omega
  by_cases hz : senior = 0
  · simp [hS0, hz] at h
  · simp only [hS0, hz, ↓reduceIte] at h
    by_cases hm : amount * S / senior = 0
    · simp [hm] at h
    · simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, Nat.pos_of_ne_zero hm,
        (Percolator.Verify.T6.lp_mint_le_prorata amount S senior (Nat.pos_of_ne_zero hz)).2⟩

/-- **B3 (proc, genesis)**: at genesis the processor mints `m = amount - F` of a supply
    `S' = amount`; with the V2.2 claim reset (`C := amount`, tag 75 v16_program.rs:32676) the
    post-deposit senior value is `≤ amount`, so redeeming the minted shares pays `≤ m ≤ amount`. -/
theorem seniorMintProc_genesis_roundtrip (F amount senior senior' m S' : Nat)
    (h : seniorMintProc F amount 0 senior = some (m, S')) (hsen : senior' ≤ amount) :
    S' = amount ∧ m + F = amount ∧ m * senior' / S' ≤ m := by
  unfold seniorMintProc seniorMintV22 at h
  by_cases ha : amount = 0
  · simp [ha] at h
  · simp only [ha, ↓reduceIte, Nat.zero_add] at h
    by_cases hF : F < amount
    · simp only [hF, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, by omega, Nat.div_le_of_le_mul ?_⟩
      rw [Nat.mul_comm amount]; exact Nat.mul_le_mul_left _ hsen
    · simp [hF] at h

/-- **B3 (proc, incumbent)**: deposit then immediate full redemption against the post-deposit
    senior value `senior + amount` never profits. -/
theorem seniorMintProc_roundtrip_no_profit (F amount S senior m S' : Nat) (hS : 0 < S)
    (h : seniorMintProc F amount S senior = some (m, S')) :
    m * (senior + amount) / S' ≤ amount := by
  have hsen : senior ≠ 0 := by
    intro hz; unfold seniorMintProc seniorMintV22 at h; simp [show S ≠ 0 by omega, hz] at h
  obtain ⟨rfl, _, _⟩ := seniorMintProc_no_dilution F amount S senior m S' hS h
  unfold seniorMintProc seniorMintV22 at h
  simp only [show S ≠ 0 by omega, hsen, ↓reduceIte] at h
  by_cases hm : amount * S / senior = 0
  · simp [hm] at h
  · simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact Percolator.Verify.T6.lp_roundtrip_no_profit amount S senior hS (Nat.pos_of_ne_zero hsen)

example : seniorMintProc 0 500 1_000 2_000 = some (250, 1_250) := by decide
example : seniorMintProc 0 2_000 0 10_000 = some (2_000, 2_000) := by decide

/-! ### fix1 (review P1-4): the `gfloor = 0` SELF-RATCHET — REJECTED VARIANT (not shipped since the
    gfloor = 1000 decision, 4 Dec 05:06; blocked at the shipped floor: `ratchet_cycle_blocked`)

With no genesis dead shares, a SOLE holder of `S = 1` share over a whole senior claim `C ≥ 2`
(reachable from a 1-atom genesis + ONE 1-atom senior fee crank) can repeat
`deposit (2C - 1)` (mints exactly 1 share) then `redeem 1` (pays `floor((3C-1)/2)`), leaving
`S = 1` and `C' = (3C-1) - floor((3C-1)/2)`. Proved below: (1) each cycle is exactly the kernel
mint/redeem; (2) the claim grows by EXACTLY the attacker's net cash outlay (`C' - C = outlay`),
so the ratchet is capital-neutral for the attacker (their 1 share is worth all of `C`) and the
attacker's position value is their own net capital; (3) growth ≤ 1.5× per cycle
(`2^k · C_k ≤ 3^k · C_0`); (4) the NEXT depositor's loss is ≤ `(C-1)/2 + 1`, i.e. bounded by
half the attacker's own net capital at risk. Review witness: 5 cycles `C = 2 → 13`, victim
`25 → 19`. -/

/-- New claim after one ratchet cycle. -/
def ratchetClaim (c : Nat) : Nat := (3 * c - 1) - (3 * c - 1) / 2

/-- Attacker's net cash outlay in one cycle: deposit `2c - 1`, receive `floor((3c-1)/2)`. -/
def ratchetOutlay (c : Nat) : Nat := (2 * c - 1) - (3 * c - 1) / 2

/-- **Self-ratchet cycle (kernel-exact)**: with `S = 1`, claim `c ≥ 1`, senior whole: the deposit
    of `2c - 1` mints exactly 1 share (processor, floor 0), the redemption of 1 of 2 shares pays
    `floor((3c-1)/2)`, the claim becomes `ratchetClaim c`; the claim grows by EXACTLY the
    attacker's net outlay, and by at most 1.5×. -/
theorem self_ratchet_cycle (c : Nat) (hc : 1 ≤ c) :
    seniorMintProc 0 (2 * c - 1) 1 c = some (1, 2) ∧
    seniorRedeem 1 2 (c + (2 * c - 1)) = some ((3 * c - 1) / 2) ∧
    claimAfterRedeem (c + (2 * c - 1)) 1 2 = some (ratchetClaim c) ∧
    ratchetClaim c = c + ratchetOutlay c ∧
    2 * ratchetClaim c ≤ 3 * c := by
  have hdiv : (2 * c - 1) * 1 / c = 1 := by
    rw [Nat.mul_one]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have h3 : c + (2 * c - 1) = 3 * c - 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold seniorMintProc seniorMintV22
    simp only [show (1 : Nat) ≠ 0 by decide, show c ≠ 0 by omega, ↓reduceIte, hdiv]
  · rw [seniorRedeem_ok 1 2 _ (by decide) (by decide), h3, Nat.one_mul]
  · unfold claimAfterRedeem ratchetClaim
    simp only [show ¬((2 : Nat) = 0 ∨ 2 < 1) by decide, ↓reduceIte, h3, Nat.one_mul]
  · unfold ratchetClaim ratchetOutlay; omega
  · unfold ratchetClaim; omega

example : seniorMintProc 0 3 1 2 = some (1, 2) := by decide

/-- Iterated ratchet. -/
def ratchetIter : Nat → Nat → Nat
  | c, 0 => c
  | c, k + 1 => ratchetIter (ratchetClaim c) k

/-- **Self-ratchet growth bound by the number of cycles**: `2^k · C_k ≤ 3^k · C_0`. -/
theorem self_ratchet_growth_bound (k : Nat) : ∀ c, 2 ^ k * ratchetIter c k ≤ 3 ^ k * c := by
  induction k with
  | zero => intro c; simp [ratchetIter]
  | succ k ih =>
    intro c
    simp only [ratchetIter]
    have h1 := ih (ratchetClaim c)
    have h2 : 2 * ratchetClaim c ≤ 3 * c := by unfold ratchetClaim; omega
    calc 2 ^ (k + 1) * ratchetIter (ratchetClaim c) k
        = 2 * (2 ^ k * ratchetIter (ratchetClaim c) k) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 2 * (3 ^ k * ratchetClaim c) := Nat.mul_le_mul_left 2 h1
      _ = 3 ^ k * (2 * ratchetClaim c) := by ac_rfl
      _ ≤ 3 ^ k * (3 * c) := Nat.mul_le_mul_left _ h2
      _ = 3 ^ (k + 1) * c := by rw [Nat.pow_succ]; ac_rfl

/-- The ratchet never lowers the claim (`c ≤ C_k`); per-cycle exactness `C' = C + outlay` is in
    `self_ratchet_cycle`, so `C_k` is the start claim plus the attacker's summed net outlays. -/
theorem self_ratchet_monotone (k : Nat) : ∀ c, c ≤ ratchetIter c k := by
  induction k with
  | zero => intro c; simp [ratchetIter]
  | succ k ih =>
    intro c; simp only [ratchetIter]
    exact Nat.le_trans (by unfold ratchetClaim; omega) (ih _)

/-- **Next depositor's loss after a ratchet**: with the attacker the sole holder (`S = 1`) of a
    senior value `C ≥ 1` (= the attacker's own net capital in the vault), a victim depositing `av`
    (minting ≥ 1 share) loses at most `(C - 1)/2 + 1` — half the attacker's capital at risk. -/
theorem self_ratchet_victim_loss (C av : Nat) (hC : 1 ≤ C)
    (hmv : 0 < (n2Victim 1 C av).1) :
    av - (n2Victim 1 C av).2 ≤ (C - 1) / 2 + 1 := by
  have hCe : C = 1 + (C - 1) := by omega
  rw [hCe] at hmv ⊢
  have h := n2a_victim_loss_bound 1 (C - 1) av (by decide) hmv
  have hd : (C - 1 + 1 - 1) / (1 + (n2Victim 1 (1 + (C - 1)) av).1) ≤ (C - 1) / 2 := by
    rw [Nat.add_sub_cancel]; exact Nat.div_le_div_left (by omega) (by decide)
  omega

/-- Review witness (machine-checked): 5 cycles from `C = 2` reach `C = 13`; a victim depositing
    `25` gets 1 share redeemable for `19` (loss 6 ≤ (13-1)/2 + 1 = 7). -/
example : ratchetIter 2 5 = 13 ∧ n2Victim 1 13 25 = (1, 19) := by decide
example : 0 < (n2Victim 1 13 25).1 := by decide

/-! ===========================================================================
    gfloor = 1000 DECISION (Khubair, 4 Dec 2026 05:06 GMT): the port's genesis floor is
    `GFLOOR = LP_VAULT_MINIMUM_LIQUIDITY = 1000` (= shipped V2.2 tag-75 processor). The
    `gfloor = 0` results above (`n2b_profitable_skim_floor0`, `self_ratchet_*`) are kept as
    facts about the REJECTED variant. Below: the self-ratchet is BLOCKED at `S ≥ 1000`.
    =========================================================================== -/

/-- The port's shipped senior genesis floor (Khubair 05:06 decision = V2.2). -/
def GFLOOR : Nat := LP_VAULT_MINIMUM_LIQUIDITY

theorem GFLOOR_eq : GFLOOR = 1_000 := rfl

/-- **Genesis with the shipped floor**: admitted iff `amount > 1000`; the supply becomes
    `amount ≥ 1001`, the depositor gets `amount - 1000`, and redeeming ALL of the depositor's
    shares at the reset claim `amount` pays exactly `amount - 1000`. RESIDUAL COST: the genesis
    depositor forfeits exactly `1000` atoms (the dead shares' value at price 1) — cost, not theft. -/
theorem gfloor_genesis_cost (amount senior m S' : Nat)
    (h : seniorMintProc GFLOOR amount 0 senior = some (m, S')) :
    1_001 ≤ S' ∧ S' = amount ∧ m + 1_000 = amount ∧ m * amount / S' = m := by
  rw [GFLOOR, n2c_processor_genesis_floor] at h
  by_cases ha : 1_000 < amount
  · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by omega, rfl, by omega, Nat.mul_div_cancel _ (by omega)⟩
  · simp [ha] at h

example : seniorMintProc GFLOOR 1_001 0 0 = some (1, 1_001) := by decide

/-- **Toly-equivalence on a fresh vault**: with the shipped floor, the V2.2 processor genesis on a
    fresh senior (`senior = 0`) is EXACTLY `PercolatorVault`'s DEAD rule (`seniorMint`, which
    agrees with `pvMintSharesNat`): the no-dead-shares departure disappears at senior genesis. -/
theorem gfloor_genesis_eq_toly (amount : Nat) :
    seniorMintProc GFLOOR amount 0 0 = seniorMint amount 0 0 := by
  rw [GFLOOR, n2c_processor_genesis_floor]
  unfold seniorMint
  rw [DEAD_eq]
  simp

example : seniorMintProc GFLOOR 5_000 0 0 = some (4_000, 5_000) ∧
    pvMintSharesNat 5_000 0 0 = (4_000, 5_000) := by decide
/-- The rejected-variant ratchet's 1-atom / 2-atom genesis is REFUSED at the shipped floor. -/
example : seniorMintProc GFLOOR 1 0 0 = none ∧ seniorMintProc GFLOOR 2 0 0 = none := by decide

/-- **Deposit price step** (any floor, incumbent `S > 0`): an admitted processor mint raises the
    claim-per-share by LESS than one part in `S'`: `(c + a) · S < c · S' + c`, i.e.
    `p' < p · (1 + 1/S')`; equivalently the depositor's rounding gift is `< c/S` (one share). -/
theorem deposit_price_step (F a S c m S' : Nat) (hS : 0 < S)
    (h : seniorMintProc F a S c = some (m, S')) :
    S' = S + m ∧ m * c ≤ a * S ∧ a * S < (m + 1) * c ∧ (c + a) * S < c * S' + c := by
  have hc : c ≠ 0 := by
    intro hz; unfold seniorMintProc seniorMintV22 at h; simp [show S ≠ 0 by omega, hz] at h
  obtain ⟨hS', _, _⟩ := seniorMintProc_no_dilution F a S c m S' hS h
  unfold seniorMintProc seniorMintV22 at h
  simp only [show S ≠ 0 by omega, hc, ↓reduceIte] at h
  by_cases hm : a * S / c = 0
  · simp [hm] at h
  · simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    have hcp : 0 < c := Nat.pos_of_ne_zero hc
    have h1 : a * S / c * c ≤ a * S := Nat.div_mul_le_self _ _
    have h2 : a * S < c * (a * S / c + 1) := Nat.lt_mul_div_succ _ hcp
    have h2' : a * S < (a * S / c + 1) * c := by rw [Nat.mul_comm (a * S / c + 1)]; exact h2
    refine ⟨hS', h1, h2', ?_⟩
    rw [hS']
    have e1 : (c + a) * S = c * S + a * S := Nat.add_mul _ _ _
    have e2 : c * (S + a * S / c) = c * S + c * (a * S / c) := Nat.mul_add _ _ _
    have e3 : c * (a * S / c + 1) = c * (a * S / c) + c := by rw [Nat.mul_add, Nat.mul_one]
    omega

/-- **Redemption price step** (any `S > 0`, `sh ≤ S`): the remaining claim-per-share rises by
    LESS than `1/S'` atom: `c' · S < c · (S - sh) + S` where `c' = c - floor(sh·c/S)`. -/
theorem redeem_price_step (c sh S c' : Nat) (h : claimAfterRedeem c sh S = some c') :
    c' * S < c * (S - sh) + S := by
  unfold claimAfterRedeem at h
  split at h
  · exact absurd h (by simp)
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    have hS : 0 < S := by omega
    have hshS : sh ≤ S := by omega
    have hq : sh * c / S ≤ c := Nat.div_le_of_le_mul (Nat.mul_le_mul_right c hshS)
    have h2 : sh * c < S * (sh * c / S + 1) := Nat.lt_mul_div_succ _ hS
    generalize hq' : sh * c / S = q at hq h2
    have e1 : (c - q) * S + q * S = c * S := by rw [← Nat.add_mul, Nat.sub_add_cancel hq]
    have e2 : c * (S - sh) + c * sh = c * S := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have e3 : S * (q + 1) = q * S + S := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    rw [Nat.mul_comm sh c] at h2
    omega

example : claimAfterRedeem 2_002 1 2_002 = some 2_001 := by decide

/-- **Ratchet cycle at `S ≥ 1001` (gfloor = 1000 BLOCKS the self-ratchet).** The rejected-variant
    cycle (deposit `2c - 1`, redeem 1 share) from `(S, c)` with `S ≥ 1001` — the least supply a
    gfloor-1000 vault can have while any receipt holds a share — mints the pro-rata
    `m = ⌊(2c-1)·S/c⌋` shares (`m · c ≤ (2c-1)·S < (m+1)·c`, so `m ≈ 2S`, NOT the single share
    that loses ~half a share's value at `S = 1`) and leaves claim `c₂` over supply `S₂ ≥ S` with
    `c₂ · S < c · S₂ + c + S`, i.e. the price rises by less than `(p + 1)/S₂ ≤ (p + 1)/1001`
    per cycle (vs up to `+50%` per cycle at `S = 1`, `self_ratchet_cycle`). -/
theorem ratchet_cycle_blocked (S c m S1 c2 : Nat) (hS : 1_001 ≤ S)
    (hd : seniorMintProc GFLOOR (2 * c - 1) S c = some (m, S1))
    (hr : claimAfterRedeem (c + (2 * c - 1)) 1 S1 = some c2) :
    m * c ≤ (2 * c - 1) * S ∧ (2 * c - 1) * S < (m + 1) * c ∧
    S ≤ S1 - 1 ∧ c2 * S < c * (S1 - 1) + c + S := by
  obtain ⟨hS1, h1, h2, h3⟩ := deposit_price_step GFLOOR (2 * c - 1) S c m S1 (by omega) hd
  have h4 := redeem_price_step (c + (2 * c - 1)) 1 S1 c2 hr
  have hm : 0 < m := (seniorMintProc_no_dilution GFLOOR _ S c m S1 (by omega) hd).2.1
  refine ⟨h1, h2, by omega, ?_⟩
  -- combine: c2·S1 < c1·S2 + S1 and c1·S ≤ c·S1 + c - 1, with S2 = S1 - 1 < S1
  generalize hc1 : c + (2 * c - 1) = c1 at h3 h4
  generalize hS2 : S1 - 1 = S2 at h4 ⊢
  have hS12 : S1 = S2 + 1 := by omega
  subst hS12
  apply Nat.lt_of_not_le
  intro hcon
  -- multiply the negation by S1 = S2 + 1 and chain the two step bounds
  have hA := Nat.mul_le_mul_right (S2 + 1) hcon
  have hB : c2 * (S2 + 1) * S + S ≤ (c1 * S2 + (S2 + 1)) * S := by
    have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt h4); rwa [Nat.succ_mul] at this
  have hC : c1 * S * S2 + S2 ≤ (c * (S2 + 1) + c) * S2 := by
    have := Nat.mul_le_mul_right S2 (Nat.succ_le_of_lt h3); rwa [Nat.succ_mul] at this
  have e1 : c2 * S * (S2 + 1) = c2 * (S2 + 1) * S := by ac_rfl
  have e2 : (c1 * S2 + (S2 + 1)) * S = c1 * S * S2 + S * (S2 + 1) := by
    rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_comm (S2 + 1) S]
  have e3 : (c * (S2 + 1) + c) * S2 = c * (S2 + 1) * S2 + c * S2 := Nat.add_mul _ _ _
  have e4 : (c * S2 + c + S) * (S2 + 1) =
      c * (S2 + 1) * S2 + (c * S2 + c) + S * (S2 + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; ac_rfl
  rw [e1, e4] at hA; rw [e2] at hB; rw [e3] at hC
  omega

/-- Non-vacuity: the cycle from the minimal gfloor-1000 vault (`S = 1001`, `c = 1001`, just
    after a 1001-atom genesis) mints 2001 shares and leaves the price EXACTLY 1. -/
example : seniorMintProc GFLOOR (2 * 1_001 - 1) 1_001 1_001 = some (2_001, 3_002) ∧
    claimAfterRedeem (1_001 + (2 * 1_001 - 1)) 1 3_002 = some 3_001 := by decide
/-- …and from an inflated price (`S = 1001`, `c = 2002`, price 2) the cycle mints 1000 shares. -/
example : seniorMintProc GFLOOR (2 * 2_002 - 1) 1_001 2_002 = some (2_001, 3_002) := by decide

/-- **Generalised N2a** (any senior value `P > 0`, any supply `S > 0`): a victim minting
    `mv ≥ 1` shares loses at most `(P - 1)/(S + mv) + 1` on immediate redemption. -/
theorem victim_loss_bound_gen (S P av : Nat) (hS : 0 < S) (hP : 0 < P)
    (hmv : 0 < (n2Victim S P av).1) :
    av - (n2Victim S P av).2 ≤ (P - 1) / (S + (n2Victim S P av).1) + 1 := by
  have hPe : P = S + (P - S) ∨ P < S := by omega
  rcases hPe with hPe | hlt
  · have h := n2a_victim_loss_bound S (P - S) av hS (by rw [← hPe]; exact hmv)
    rw [← hPe] at h
    have : P - S + S - 1 = P - 1 := by omega
    rw [this] at h; exact h
  · -- price below 1: loss ≤ 1 by the same floor algebra
    simp only [n2Victim] at *
    generalize hmvdef : av * S / P = mv at *
    have hT : 0 < S + mv := by omega
    have h2 : av * S < P * (mv + 1) := by rw [← hmvdef]; exact Nat.lt_mul_div_succ (av * S) hP
    have h1 : mv * (P + av) < (S + mv) * (mv * (P + av) / (S + mv) + 1) :=
      Nat.lt_mul_div_succ _ hT
    generalize mv * (P + av) / (S + mv) = red at *
    have hq : (P - 1) / (S + mv) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq]
    apply Nat.le_of_not_lt
    intro hlt2
    have hle : red + 2 ≤ av := by omega
    have hm := Nat.mul_le_mul_left (S + mv) hle
    have e1 : (S + mv) * (red + 2) = (S + mv) * (red + 1) + (S + mv) := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    have e2 : (S + mv) * av = av * S + mv * av := by rw [Nat.add_mul, Nat.mul_comm S av]
    have e3 : mv * (P + av) = mv * P + mv * av := Nat.mul_add _ _ _
    have e4 : P * (mv + 1) = mv * P + P := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    rw [e1, e2] at hm; rw [e3] at h1; rw [e4] at h2
    omega

example : 0 < (n2Victim 2_000 1_500 3_000).1 := by decide

/-- **gfloor = 1000 victim bound (any reachable state)**: whenever the senior supply is at least
    the dead-share floor (`S ≥ 1000` — true in EVERY reachable gfloor-1000 state with shares,
    `TrancheVault.gfloor_supply_floor_run`), a victim's immediate-redemption loss is at most
    `1/1001` of the claim inflation `C - S` (whatever produced it: fee cranks, donations, any
    run of deposit/redeem ratchet cycles) plus 2 atoms of rounding. -/
theorem victim_loss_gfloor (S C av : Nat) (hS : 1_000 ≤ S) (hC : 0 < C)
    (hmv : 0 < (n2Victim S C av).1) :
    av - (n2Victim S C av).2 ≤ (C - S) / 1_001 + 2 := by
  by_cases hCS : S ≤ C
  · have hCe : C = S + (C - S) := by omega
    rw [hCe] at hmv ⊢
    have := n2c_worst_case_processor S (C - S) av hS hmv
    rwa [Nat.add_sub_cancel_left]
  · have h := victim_loss_bound_gen S C av (by omega) hC hmv
    have hq : (C - 1) / (S + (n2Victim S C av).1) = 0 := Nat.div_eq_of_lt (by omega)
    omega

example : 0 < (n2Victim 1_001 1_001 25).1 ∧ 25 - (n2Victim 1_001 1_001 25).2 = 0 := by decide

end Percolator.TrancheMath
