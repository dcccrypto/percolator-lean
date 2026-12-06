/-
  Percolator.StakeMath
  **Module M2 (V2.2 port): first-loss insurance stake pool — pure kernel.**

  Ported from V2.2 `percolator-stake` @50bf3d2 (`src/math.rs`, `src/state.rs::total_pool_value`,
  `src/processor.rs` deposit / withdraw / flush / bind / rotate / propose / accept) and the wrapper
  stake hooks in `percolator-prog` V2.2 (`creator_fee_payee_v22.rs`, tag 65 `UpdateAssetAuthority`,
  tag 87 `WithdrawInsuranceReserveToStake`, `load_bound_stake_pool`).
  Statements: `~/v22-lean-1203/port-notes/STATEMENTS-M2-stake.md` (Parts A–F).

  SPEC DEPARTURE
  1. Authority-bound pool. Toly's core has no operator / authority-bound stake pool (UpdateMarketAuth
     op 3 always fails; the core is adminless). V2.2 binds the market `insurance_authority` to the
     pool's `vault_auth` PDA through a core CPI (tag 65) and keeps a pool `admin` that gates
     FlushToInsurance, RotateInsuranceAuthority and config. Modelled in Part D (`authStep`).
     Spec-compliant alternative (not adopted): Lean insurance receipts (`MAGIC_INSURANCE`, T4) used
     directly as the stake, no authority at all.
     1ec11db UPDATE: core receipts are gone; Toly now has a BIRTH-FROZEN `Market.insuranceAuth`
     (`MktOff.insuranceAuth` @368, set once at InitMarket, 0 = donate-only) that alone may sign
     Op 9 WithdrawInsurance up to unencumbered `I_m`, and pro-rata insurance LP shares live in the
     external `InsuranceModule` PDA program (T11). The departure therefore narrows to (a) ROTATION
     (V2.2 RotateInsuranceAuthority / tag 65 re-binding; Toly's field never changes) and (b) the
     pool `admin`. Spec-compliant alternative now: set `insuranceAuth` at InitMarket to the stake
     pool's `vault_auth` PDA (or use `InsuranceModule` shares as the stake) and drop rotation.
     Not modelled here yet (satellite follow-up).
  2. First-loss subordination. Toly's `I` is one pro-rata class. V2.2 makes the stake-funded tranche
     of `I` absorb a loss before the rest of `I` (Part B, `firstLoss`). Alternative: pro-rata
     receipts (upstream 74d0e1ba: receipt-share bound `ChainAllReceiptsBounded` inside
     `Promises.ChainGlobalInv`, redemption monotone by `T6.nav_ratio_redemption_monotone`;
     1ec11db: pro-rata LP shares in `InsuranceModule`, cash floor in T11).
  3. No dead shares. V2.2 stake refuses the two orphan states (`supply = 0, pv > 0` and
     `supply > 0, pv = 0`, C9 fix) instead of PercolatorVault's `DEAD_PV_SHARES`. Alternative:
     PercolatorVault's dead-share genesis (`T6.first_deposit_locks_donation`).
  4. Zero-key needs TWO burns. Burning the wrapper `asset_admin` alone does NOT make the pool
     zero-key (V2.2 pool.admin survives). The port adds `burnPoolAdmin`; zero-key (D3) is stated
     under both burns. After both, the admin-gated FlushToInsurance is unreachable (owner decision).

  TIES TO THE CORE (Part F). Stated over an abstract FOUR-bucket record `Buckets` (upstream
  74d0e1ba removed the S bucket `totalSurplus`; the dex is 128 bytes with `C + I + R + F = V`)
  whose starting state is exactly the compiled core state read from bytes on the persistent account
  database `Chain`: `bucketsOf df c` reads the dex bucket fields at `df.dexKey` and the SPL vault
  `amount` at `df.vaultTokKey` (`Percolator.ChainBuckets`), and `bucketsOf_inv` maps upstream's
  `Spec.ChainDexConserved df c` to `Inv (bucketsOf df c)`; `bucketsOf_inv_trace` states the
  trace-level reading over every `Promises.PercolatorAgaveTrace` from a `ChainGlobalInv` start
  (`PercolatorAgaveTrace.preserves_globalInv`).
  (9a1eedf4: bridge over `ChainCommit.ChainDexConserved` / `PercolatorBoundedTrace`; before that
  over the deleted `UserSecurity.World` / `WorldInv`.)
  Conservation is Toly's form `C + I + R + F = V ∧ V ≤ T_actual` (NOT `V = T_actual`).
  Option B (comparison only): the old five-bucket `Buckets5` / `Inv5` with `S` read as 0 is kept
  side by side at the end of Part F (`bucketsOf5`, `bucketsOf5_inv`, `inv5_iff_inv`).
  Refinement of `coreStakeStep` to a compiled satellite program is a later stage.

  Arithmetic model: Nat. Rust u64/u128 overflow is fail-closed (`None`) in V2.2, so the Nat model
  is the success-path semantics; every theorem is about a successful step.

  STRICTLY PURE KERNEL: `[propext, Classical.choice, Quot.sound]` only. No sorry, no axiom,
  no native_decide, no bv_decide, no maxHeartbeats.
-/
import Percolator.Verify.T6ShareMath
import Percolator.ChainBuckets

namespace Percolator.StakeMath

/-! ===========================================================================
    PART A — stake share math (`math.rs`)
    =========================================================================== -/

/-- `math.rs::calc_lp_for_deposit`. `none` = blocked (orphan states, C9). -/
def stakeMint (supply pv amt : Nat) : Option Nat :=
  if supply = 0 ∧ pv = 0 then some amt
  else if supply = 0 then none
  else if pv = 0 then none
  else some (amt * supply / pv)

/-- `math.rs::calc_collateral_for_withdraw`. -/
def stakeRedeem (supply pv lp : Nat) : Option Nat :=
  if supply = 0 then none else some (lp * pv / supply)

/-- `state.rs::total_pool_value` (insurance mode 0): `dep - wd - fl + ret`, `none` on underflow. -/
def poolValue (dep wd fl ret : Nat) : Option Nat :=
  if wd + fl ≤ dep then some (dep - wd - fl + ret) else none

/-- One LP burn: `(paid, supply', pv')`. Refused unless `0 < supply ∧ lp ≤ supply`. -/
def redeemStep (s pv lp : Nat) : Option (Nat × Nat × Nat) :=
  if 0 < s ∧ lp ≤ s then some (lp * pv / s, s - lp, pv - lp * pv / s) else none

/-- Any sequence of LP burns; returns the total paid. -/
def redeemAll : Nat → Nat → List Nat → Option Nat
  | _, _, [] => some 0
  | s, pv, lp :: rest =>
    match redeemStep s pv lp with
    | none => none
    | some (c, s', pv') => (redeemAll s' pv' rest).map (c + ·)

theorem stakeMint_some {s pv a m : Nat} (h : stakeMint s pv a = some m) :
    (s = 0 ∧ pv = 0 ∧ m = a) ∨ (s ≠ 0 ∧ pv ≠ 0 ∧ m = a * s / pv) := by
  unfold stakeMint at h
  by_cases hs : s = 0
  · by_cases hpv : pv = 0
    · simp [hs, hpv] at h; exact Or.inl ⟨hs, hpv, h.symm⟩
    · simp [hs, hpv] at h
  · by_cases hpv : pv = 0
    · simp [hs, hpv] at h
    · simp [hs, hpv] at h; exact Or.inr ⟨hs, hpv, h.symm⟩

theorem stakeRedeem_some {s pv lp c : Nat} (h : stakeRedeem s pv lp = some c) :
    0 < s ∧ c = lp * pv / s := by
  unfold stakeRedeem at h
  by_cases hs : s = 0
  · simp [hs] at h
  · simp [hs] at h; exact ⟨Nat.pos_of_ne_zero hs, h.symm⟩

/-- **A1** (strengthened: the draft's `0 < s` hypothesis is dropped). Mint rounds down. -/
theorem stake_mint_rounds_down {s pv a m : Nat} (h : stakeMint s pv a = some m) :
    m * pv ≤ a * s := by
  rcases stakeMint_some h with ⟨hs, hpv, _⟩ | ⟨_, _, hm⟩
  · subst hs hpv; simp
  · subst hm; exact Nat.div_mul_le_self _ _

/-- **A2** (strengthened: `0 < s` dropped). Incumbents' per-share value never drops on a mint. -/
theorem stake_mint_no_dilution {s pv a m : Nat} (h : stakeMint s pv a = some m) :
    pv * (s + m) ≤ (pv + a) * s := by
  have h1 := stake_mint_rounds_down h
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm pv m]
  exact Nat.add_le_add_left h1 _

/-- **A3** Redemption pays at most pro rata. -/
theorem stake_redeem_le_prorata {s pv lp c : Nat} (h : stakeRedeem s pv lp = some c) :
    c * s ≤ lp * pv := by
  obtain ⟨_, hc⟩ := stakeRedeem_some h
  subst hc; exact Nat.div_mul_le_self _ _

/-- **A4** A redemption of at most the supply never exceeds the pool value. -/
theorem stake_redeem_le_pool {s pv lp c : Nat} (hLe : lp ≤ s) (h : stakeRedeem s pv lp = some c) :
    c ≤ pv := by
  obtain ⟨_, hc⟩ := stakeRedeem_some h
  subst hc
  exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right pv hLe)

/-- **A5** Mint-then-redeem round trip never profits. -/
theorem stake_roundtrip_no_profit {s pv a m c : Nat}
    (h1 : stakeMint s pv a = some m) (h2 : stakeRedeem (s + m) (pv + a) m = some c) :
    c ≤ a := by
  have hr := stake_mint_rounds_down h1
  obtain ⟨_, hc⟩ := stakeRedeem_some h2
  subst hc
  apply Nat.div_le_of_le_mul
  have e1 : m * (pv + a) = m * pv + a * m := by rw [Nat.mul_add, Nat.mul_comm m a]
  have e2 : (s + m) * a = a * s + a * m := by rw [Nat.add_mul, Nat.mul_comm s a, Nat.mul_comm m a]
  rw [e1, e2]
  exact Nat.add_le_add_right hr _

/-- **A6** Remaining holders' per-share value never drops on a redemption
    (via the core `T6.lp_redeem_le_prorata`). -/
theorem stake_redeem_no_dilution {s pv lp c : Nat} (hLe : lp ≤ s) (h : stakeRedeem s pv lp = some c) :
    pv * (s - lp) ≤ (pv - c) * s := by
  obtain ⟨hs, hc⟩ := stakeRedeem_some h
  subst hc
  exact (Percolator.Verify.T6.lp_redeem_le_prorata lp s pv hs hLe).2.2

/-- **A7** Orphan states are refused (C9). -/
theorem stake_orphan_blocked (s pv a : Nat) :
    (0 < pv → stakeMint 0 pv a = none) ∧ (0 < s → stakeMint s 0 a = none) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : pv ≠ 0 := Nat.pos_iff_ne_zero.mp h
    simp [stakeMint, this]
  · have : s ≠ 0 := Nat.pos_iff_ne_zero.mp h
    simp [stakeMint, this]

/-- **A8** True first depositor gets exactly 1:1. -/
theorem stake_first_deposit_exact (a : Nat) : stakeMint 0 0 a = some a := by
  simp [stakeMint]

theorem redeemStep_spec {s pv lp c s' pv' : Nat} (h : redeemStep s pv lp = some (c, s', pv')) :
    0 < s ∧ lp ≤ s ∧ c = lp * pv / s ∧ s' = s - lp ∧ pv' = pv - c ∧ c ≤ pv ∧
    stakeRedeem s pv lp = some c := by
  unfold redeemStep at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    have hs0 : s ≠ 0 := Nat.pos_iff_ne_zero.mp hc.1
    exact ⟨hc.1, hc.2, rfl, rfl, rfl,
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right pv hc.2), by simp [stakeRedeem, hs0]⟩
  · exact absurd h (by simp)

/-- **A9** Any sequence of redemptions pays out at most the pool value. -/
theorem stake_sum_redemptions_solvent :
    ∀ (lps : List Nat) (s pv tot : Nat), redeemAll s pv lps = some tot → tot ≤ pv
  | [], s, pv, tot, h => by
    simp only [redeemAll, Option.some.injEq] at h; omega
  | lp :: rest, s, pv, tot, h => by
    cases hs : redeemStep s pv lp with
    | none => simp [redeemAll, hs] at h
    | some x =>
      obtain ⟨c, s', pv'⟩ := x
      obtain ⟨_, _, _, _, hpv', hc, _⟩ := redeemStep_spec hs
      cases hr : redeemAll s' pv' rest with
      | none => simp [redeemAll, hs, hr] at h
      | some t =>
        simp only [redeemAll, hs, hr, Option.map_some, Option.some.injEq] at h
        have ih := stake_sum_redemptions_solvent rest s' pv' t hr
        omega

/-- **A10** Pool value is defined exactly when the counters do not underflow. -/
theorem pool_value_some_iff (dep wd fl ret v : Nat) :
    poolValue dep wd fl ret = some v ↔ (wd + fl ≤ dep ∧ v = dep - wd - fl + ret) := by
  unfold poolValue
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun e => ⟨h, e.symm⟩, fun e => e.2.symm⟩
  · rename_i h
    exact ⟨fun e => absurd e (by simp), fun e => absurd e.1 h⟩

/-! ===========================================================================
    PART B — first-loss ordering (stake tranche absorbs before the rest of I)
    =========================================================================== -/

/-- `(stakeLoss, insLoss, uncovered)` for loss `L` against stake tranche `st` and other insurance `ins`
    (V2.2 `distribute_loss` shape, extended with the uncovered residual that goes to ADL / deficit). -/
def firstLoss (st ins L : Nat) : Nat × Nat × Nat :=
  (min st L, min ins (L - min st L), L - min st L - min ins (L - min st L))

/-- **B1** Exact conservation of the loss. -/
theorem first_loss_conservation (st ins L : Nat) :
    (firstLoss st ins L).1 + (firstLoss st ins L).2.1 + (firstLoss st ins L).2.2 = L := by
  simp only [firstLoss]; omega

/-- **B2** Neither layer loses more than it holds. -/
theorem first_loss_bounds (st ins L : Nat) :
    (firstLoss st ins L).1 ≤ st ∧ (firstLoss st ins L).2.1 ≤ ins := by
  simp only [firstLoss]; omega

/-- **B3** Insurance is touched only after the stake tranche is exhausted. -/
theorem first_loss_stake_first (st ins L : Nat) (h : 0 < (firstLoss st ins L).2.1) :
    (firstLoss st ins L).1 = st := by
  simp only [firstLoss] at *; omega

/-- **B4** A loss the stake covers leaves insurance untouched and nothing uncovered. -/
theorem first_loss_ins_untouched_when_covered (st ins L : Nat) (h : L ≤ st) :
    (firstLoss st ins L).2.1 = 0 ∧ (firstLoss st ins L).2.2 = 0 := by
  simp only [firstLoss]; omega

/-- **B5** An uncovered residual exists only after both layers are exhausted. -/
theorem first_loss_uncovered_only_beyond (st ins L : Nat) (h : 0 < (firstLoss st ins L).2.2) :
    (firstLoss st ins L).1 = st ∧ (firstLoss st ins L).2.1 = ins := by
  simp only [firstLoss] at *; omega

/-- **B6** Nothing is uncovered iff the loss fits in stake + insurance. -/
theorem first_loss_uncovered_zero_iff (st ins L : Nat) :
    (firstLoss st ins L).2.2 = 0 ↔ L ≤ st + ins := by
  simp only [firstLoss]; omega

/-! ===========================================================================
    PART C — stake entitlement ≤ receipt-backed share of I
    =========================================================================== -/

/-- On-chain insurance receipt redemption value (same formula as `T6.nav_ratio_redemption_monotone`). -/
def receiptValue (recSh I S : Nat) : Nat := recSh * I / S

/-- **C1** A receipt never redeems more than the whole pot. -/
theorem receipt_value_le_I {recSh I S : Nat} (_hS : 0 < S) (hLe : recSh ≤ S) :
    receiptValue recSh I S ≤ I :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right I hLe)

/-- **C2** A staker never gets more than the pool's receipt-backed share of I. -/
theorem staker_entitlement_le_receipt {recSh I S s pv lp c : Nat}
    (hPv : pv ≤ receiptValue recSh I S) (hLe : lp ≤ s) (h : stakeRedeem s pv lp = some c) :
    c ≤ receiptValue recSh I S :=
  Nat.le_trans (stake_redeem_le_pool hLe h) hPv

/-- **C3** A staker's payout is at most its pro-rata slice of the receipt value. -/
theorem staker_entitlement_prorata_receipt {recSh I S s pv lp c : Nat}
    (hPv : pv ≤ receiptValue recSh I S) (h : stakeRedeem s pv lp = some c) :
    c * s ≤ lp * receiptValue recSh I S :=
  Nat.le_trans (stake_redeem_le_prorata h) (Nat.mul_le_mul_left lp hPv)

/-- **C4** All stakers together never draw more than I. -/
theorem stakers_total_le_I {recSh I S s pv tot : Nat} {lps : List Nat}
    (hS : 0 < S) (hRec : recSh ≤ S) (hPv : pv ≤ receiptValue recSh I S)
    (h : redeemAll s pv lps = some tot) : tot ≤ I :=
  Nat.le_trans (stake_sum_redemptions_solvent lps s pv tot h)
    (Nat.le_trans hPv (receipt_value_le_I hS hRec))

/-- **C5** Receipt backing is monotone in the per-share insurance NAV
    (directly `T6.nav_ratio_redemption_monotone`; upstream 74d0e1ba moved it from the deleted
    `T4Fronting`). -/
theorem receipt_backing_nav_monotone {recSh I₀ S₀ I₁ S₁ : Nat}
    (hS0 : 0 < S₀) (hS1 : 0 < S₁) (hNav : I₀ * S₁ ≤ I₁ * S₀) :
    receiptValue recSh I₀ S₀ ≤ receiptValue recSh I₁ S₁ :=
  Percolator.Verify.T6.nav_ratio_redemption_monotone recSh hS0 hS1 hNav

/-! ===========================================================================
    PART D — zero-key after burns; insurance authority bound only via the core CPI
    =========================================================================== -/

/-- Authority state. `0` = burned / none. `insAuth` is the market's `insurance_authority`. -/
structure Auth where
  assetAdmin : Nat
  poolAdmin  : Nat
  pending    : Nat
  insAuth    : Nat
deriving DecidableEq, Repr

inductive AuthOp where
  | proposeAdmin  (signer new : Nat)
  | acceptAdmin   (signer : Nat)
  | burnPoolAdmin (signer : Nat)
  | burnAssetAdmin (signer : Nat)
  /-- FlushToInsurance / UpdateConfig / SetHwm / SetTranche / SetMarketResolved: admin-gated, no auth write. -/
  | adminGated    (signer : Nat)
  /-- stake BindInsuranceAuthority → core tag 65 (new = `vault_auth` PDA, signed via invoke_signed). -/
  | bindViaCore   (signer : Nat)
  /-- stake RotateInsuranceAuthority → core tag 65 (PDA signs as current, target co-signs). -/
  | rotateViaCore (signer target : Nat) (targetSigned : Bool)
  /-- direct outer-tx core tag 65 `UpdateAssetAuthority(INSURANCE, new)`. -/
  | coreTag65     (signer new : Nat) (newSigned : Bool)
deriving DecidableEq, Repr

/-- Core tag-65 authorisation for the insurance kind: the current holder (self-rotation) or the
    live asset admin, never the zero key. -/
def coreAuthOk (a : Auth) (sg : Nat) : Prop := sg ≠ 0 ∧ (sg = a.insAuth ∨ sg = a.assetAdmin)

instance (a : Auth) (sg : Nat) : Decidable (coreAuthOk a sg) := by
  unfold coreAuthOk; infer_instance

/-- One authority transition. `pda pool` is the pool's `vault_auth` PDA. A PDA is off-curve, so an
    outer transaction can neither sign as it nor make it co-sign (`sg ≠ pda pool`, `new ≠ pda pool`
    on the direct tag-65 path); only the stake program can sign for it (bind / rotate). -/
def authStep (pda : Nat → Nat) (pool : Nat) (a : Auth) : AuthOp → Option Auth
  | .proposeAdmin sg new =>
    if a.poolAdmin ≠ 0 ∧ sg = a.poolAdmin then some { a with pending := new } else none
  | .acceptAdmin sg =>
    if a.pending ≠ 0 ∧ sg = a.pending then some { a with poolAdmin := a.pending, pending := 0 } else none
  | .burnPoolAdmin sg =>
    if a.poolAdmin ≠ 0 ∧ sg = a.poolAdmin then some { a with poolAdmin := 0, pending := 0 } else none
  | .burnAssetAdmin sg =>
    if a.assetAdmin ≠ 0 ∧ sg = a.assetAdmin then some { a with assetAdmin := 0 } else none
  | .adminGated sg =>
    if a.poolAdmin ≠ 0 ∧ sg = a.poolAdmin then some a else none
  | .bindViaCore sg =>
    if a.poolAdmin ≠ 0 ∧ sg = a.poolAdmin ∧ coreAuthOk a sg then some { a with insAuth := pda pool }
    else none
  | .rotateViaCore sg tgt ts =>
    if a.poolAdmin ≠ 0 ∧ sg = a.poolAdmin ∧ a.insAuth = pda pool ∧ ts = true ∧ tgt ≠ 0 then
      some { a with insAuth := tgt }
    else none
  | .coreTag65 sg new ns =>
    if coreAuthOk a sg ∧ sg ≠ pda pool ∧ ns = true ∧ new ≠ 0 ∧ new ≠ pda pool then
      some { a with insAuth := new }
    else none

/-- Run a sequence; a refused op is a failed transaction and leaves the state unchanged. -/
def authRun (pda : Nat → Nat) (pool : Nat) : Auth → List AuthOp → Auth
  | a, [] => a
  | a, op :: ops => authRun pda pool ((authStep pda pool a op).getD a) ops

/-- **D1** Burning the pool admin leaves no pool admin and no pending admin. -/
theorem burn_pool_admin_zero {pda : Nat → Nat} {pool sg : Nat} {a a' : Auth}
    (h : authStep pda pool a (.burnPoolAdmin sg) = some a') : a'.poolAdmin = 0 ∧ a'.pending = 0 := by
  simp only [authStep] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  · exact absurd h (by simp)

/-- **D2** After both burns, the only successful transition is a direct core tag-65 rotation signed
    by the current non-zero insurance-authority holder; everything else is refused or a no-op. -/
theorem burned_refuses_keyed {pda : Nat → Nat} {pool : Nat} {a a' : Auth} {op : AuthOp}
    (hA : a.assetAdmin = 0) (hP : a.poolAdmin = 0) (hPend : a.pending = 0)
    (h : authStep pda pool a op = some a') :
    a' = a ∨ ∃ sg new, op = .coreTag65 sg new true ∧ sg = a.insAuth ∧ sg ≠ 0 ∧
      a' = { a with insAuth := new } := by
  cases op with
  | proposeAdmin sg new => simp [authStep, hP] at h
  | acceptAdmin sg => simp [authStep, hPend] at h
  | burnPoolAdmin sg => simp [authStep, hP] at h
  | burnAssetAdmin sg => simp [authStep, hA] at h
  | adminGated sg => simp [authStep, hP] at h
  | bindViaCore sg => simp [authStep, hP] at h
  | rotateViaCore sg tgt ts => simp [authStep, hP] at h
  | coreTag65 sg new ns =>
    simp only [authStep] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      obtain ⟨⟨hsg0, hsg⟩, _, hns, _⟩ := hc
      have hsgI : sg = a.insAuth := by
        rcases hsg with e | e
        · exact e
        · exact absurd (e.trans hA) hsg0
      exact Or.inr ⟨sg, new, by rw [hns], hsgI, hsg0, h.symm⟩
    · exact absurd h (by simp)

/-- **D3** Zero-key: once the asset admin and the pool admin are burned and the insurance authority
    is bound to the pool PDA, NO sequence of operations changes any authority. -/
theorem burned_absorbing {pda : Nat → Nat} {pool : Nat} {a : Auth}
    (hA : a.assetAdmin = 0) (hP : a.poolAdmin = 0) (hPend : a.pending = 0)
    (hBound : a.insAuth = pda pool) :
    ∀ ops : List AuthOp, authRun pda pool a ops = a := by
  intro ops
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have hstep : authStep pda pool a op = none := by
      cases op with
      | proposeAdmin sg new => simp [authStep, hP]
      | acceptAdmin sg => simp [authStep, hPend]
      | burnPoolAdmin sg => simp [authStep, hP]
      | burnAssetAdmin sg => simp [authStep, hA]
      | adminGated sg => simp [authStep, hP]
      | bindViaCore sg => simp [authStep, hP]
      | rotateViaCore sg tgt ts => simp [authStep, hP]
      | coreTag65 sg new ns =>
        simp only [authStep]
        split
        · rename_i hc
          obtain ⟨⟨hsg0, hsg⟩, hne, _⟩ := hc
          exfalso
          rcases hsg with e | e
          · exact hne (e.trans hBound)
          · exact hsg0 (e.trans hA)
        · rfl
    simp only [authRun, hstep, Option.getD_none]
    exact ih

/-- **D4** The insurance authority changes only through a core tag-65 path, each authorised. -/
theorem insAuth_changes_only_via_tag65 {pda : Nat → Nat} {pool : Nat} {a a' : Auth} {op : AuthOp}
    (h : authStep pda pool a op = some a') (hne : a'.insAuth ≠ a.insAuth) :
    (∃ sg, op = .bindViaCore sg ∧ sg = a.poolAdmin ∧ coreAuthOk a sg ∧ a'.insAuth = pda pool) ∨
    (∃ sg tgt, op = .rotateViaCore sg tgt true ∧ sg = a.poolAdmin ∧ sg ≠ 0 ∧
        a.insAuth = pda pool ∧ a'.insAuth = tgt) ∨
    (∃ sg new, op = .coreTag65 sg new true ∧ coreAuthOk a sg ∧ a'.insAuth = new) := by
  cases op with
  | proposeAdmin sg new =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)
  | acceptAdmin sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)
  | burnPoolAdmin sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)
  | burnAssetAdmin sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)
  | adminGated sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)
  | bindViaCore sg =>
    simp only [authStep] at h; split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact Or.inl ⟨sg, rfl, hc.2.1, hc.2.2, rfl⟩
    · exact absurd h (by simp)
  | rotateViaCore sg tgt ts =>
    simp only [authStep] at h; split at h
    · rename_i hc
      obtain ⟨hp0, hsg, hb, hts, _⟩ := hc
      simp only [Option.some.injEq] at h; subst h hts
      exact Or.inr (Or.inl ⟨sg, tgt, rfl, hsg, hsg ▸ hp0, hb, rfl⟩)
    · exact absurd h (by simp)
  | coreTag65 sg new ns =>
    simp only [authStep] at h; split at h
    · rename_i hc
      obtain ⟨hok, _, hns, _⟩ := hc
      simp only [Option.some.injEq] at h; subst h hns
      exact Or.inr (Or.inr ⟨sg, new, rfl, hok, rfl⟩)
    · exact absurd h (by simp)

/-- **D5** A successful stake bind sets the insurance authority to the pool PDA. -/
theorem bind_sets_pda {pda : Nat → Nat} {pool sg : Nat} {a a' : Auth}
    (h : authStep pda pool a (.bindViaCore sg) = some a') : a'.insAuth = pda pool := by
  simp only [authStep] at h; split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · exact absurd h (by simp)

/-- **D6** With an injective PDA derivation (a hypothesis, not an axiom), the bound pool is unique:
    tag 87's destination can only be the one pool whose PDA is the insurance authority. -/
theorem bound_pool_unique {pda : Nat → Nat} (hInj : ∀ x y, pda x = pda y → x = y)
    {a : Auth} {p₁ p₂ : Nat} (h₁ : a.insAuth = pda p₁) (h₂ : a.insAuth = pda p₂) : p₁ = p₂ :=
  hInj p₁ p₂ (h₁.symm.trans h₂)

/-- **D7** The pool admin changes only by its pending successor accepting, or by its holder burning it. -/
theorem pool_admin_changes_only_by_holder {pda : Nat → Nat} {pool : Nat} {a a' : Auth} {op : AuthOp}
    (h : authStep pda pool a op = some a') (hne : a'.poolAdmin ≠ a.poolAdmin) :
    (op = .acceptAdmin a.pending ∧ a.pending ≠ 0 ∧ a'.poolAdmin = a.pending) ∨
    (op = .burnPoolAdmin a.poolAdmin ∧ a.poolAdmin ≠ 0 ∧ a'.poolAdmin = 0) := by
  cases op with
  | acceptAdmin sg =>
    simp only [authStep] at h; split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact Or.inl ⟨by rw [hc.2], hc.1, rfl⟩
    · exact absurd h (by simp)
  | burnPoolAdmin sg =>
    simp only [authStep] at h; split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact Or.inr ⟨by rw [hc.2], hc.1, rfl⟩
    · exact absurd h (by simp)
  | proposeAdmin sg new =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)
  | burnAssetAdmin sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)
  | adminGated sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)
  | bindViaCore sg =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)
  | rotateViaCore sg tgt ts =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)
  | coreTag65 sg new ns =>
    simp only [authStep] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hne
    · exact absurd h (by simp)

/-! ===========================================================================
    PART E — creator-fee payee leg (`creator_fee_payee_v22.rs`)
    =========================================================================== -/

inductive ClaimRoute where
  | adminSigned | payee | refused
deriving DecidableEq, Repr

/-- `claim_route`: the single routing rule for tag 90. -/
def claimRoute (assetAdmin : Nat) (payeeFlag : Bool) : ClaimRoute :=
  if assetAdmin ≠ 0 then .adminSigned else if payeeFlag then .payee else .refused

/-- `payee_update_allowed` (tag 125). -/
def payeeUpdateAllowed (assetAdmin signer : Nat) (cur : Option Nat) (new vaultAuth : Nat) : Bool :=
  decide (assetAdmin ≠ 0) && decide (assetAdmin = signer) && decide (new ≠ 0) &&
    decide (new ≠ vaultAuth) && decide (cur ≠ some new)

/-- `split_claim_debit`: asset counter first, then the legacy counter. -/
def splitClaimDebit (assetPot legacyPot amt : Nat) : Option (Nat × Nat) :=
  if amt = 0 then none
  else if assetPot + legacyPot < amt then none
  else some (assetPot - min amt assetPot, legacyPot - (amt - min amt assetPot))

/-- `creator_pot_orphaned` (CloseSlab re-book rule). -/
def creatorPotOrphaned (assetAdmin : Nat) (payeeFlag : Bool) (pot : Nat) (graceOver : Bool) : Bool :=
  decide (pot ≠ 0) &&
    match claimRoute assetAdmin payeeFlag with
    | .refused => true
    | .payee => graceOver
    | .adminSigned => false

/-- `CREATOR_PAYEE_GRACE_SLOTS = 7 * 216_000`. -/
def CREATOR_PAYEE_GRACE_SLOTS : Nat := 7 * 216000

/-- `payee_grace_elapsed`: fail closed without a clock. -/
def payeeGraceElapsed (resolved : Bool) (resolvedSlot : Nat) (now : Option Nat) : Bool :=
  match now with
  | none => false
  | some n => resolved && decide (resolvedSlot + CREATOR_PAYEE_GRACE_SLOTS ≤ n)

/-- **E1** The claim route, exactly. -/
theorem claim_route_exact (adm : Nat) (f : Bool) :
    (claimRoute adm f = .adminSigned ↔ adm ≠ 0) ∧
    (claimRoute adm f = .payee ↔ adm = 0 ∧ f = true) ∧
    (claimRoute adm f = .refused ↔ adm = 0 ∧ f = false) := by
  unfold claimRoute
  by_cases h : adm = 0 <;> cases f <;> simp [h]

/-- **E2** After the asset admin is burned, no signer can change the payee. -/
theorem payee_frozen_after_burn (sg : Nat) (cur : Option Nat) (new va : Nat) :
    payeeUpdateAllowed 0 sg cur new va = false := by
  simp [payeeUpdateAllowed]

/-- **E3** A claim debits exactly `amt`, and neither counter grows. -/
theorem split_claim_debit_conserves {ap lp amt ap' lp' : Nat}
    (h : splitClaimDebit ap lp amt = some (ap', lp')) :
    ap' + lp' + amt = ap + lp ∧ ap' ≤ ap ∧ lp' ≤ lp := by
  unfold splitClaimDebit at h
  by_cases h0 : amt = 0
  · simp [h0] at h
  · by_cases h1 : ap + lp < amt
    · simp [h0, h1] at h
    · simp only [h0, h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨e1, e2⟩ := h
      subst e1 e2
      omega

/-- **E4** A claim is refused exactly when it is zero or over the pot. -/
theorem split_claim_debit_none_iff (ap lp amt : Nat) :
    splitClaimDebit ap lp amt = none ↔ (amt = 0 ∨ ap + lp < amt) := by
  unfold splitClaimDebit
  by_cases h0 : amt = 0
  · simp [h0]
  · by_cases h1 : ap + lp < amt
    · simp [h0, h1]
    · simp [h0, h1]

/-- **E5** A live admin's pot is never taken. -/
theorem live_admin_pot_never_orphaned {adm : Nat} (f : Bool) (pot : Nat) (g : Bool) (h : adm ≠ 0) :
    creatorPotOrphaned adm f pot g = false := by
  simp [creatorPotOrphaned, claimRoute, h]

/-- **E6** A payee-backed pot is re-booked only after the grace period. -/
theorem payee_pot_orphaned_only_after_grace {pot : Nat} {g : Bool}
    (h : creatorPotOrphaned 0 true pot g = true) : g = true := by
  simp [creatorPotOrphaned, claimRoute] at h
  exact h.2

/-- **E6b** The grace check fails closed with no clock, and before resolution. -/
theorem payee_grace_fail_closed (r : Bool) (rs : Nat) (now : Option Nat) :
    payeeGraceElapsed r rs none = false ∧ payeeGraceElapsed false rs now = false := by
  cases now <;> simp [payeeGraceElapsed]

/-- Creator leg accounting. -/
structure Leg where
  assetPot  : Nat
  legacyPot : Nat
  accrued   : Nat
  claimed   : Nat
  rebooked  : Nat
deriving DecidableEq, Repr

inductive LegOp where
  | accrue (x : Nat)
  | claim (amt : Nat)
  /-- CloseSlab re-book of an orphaned pot to the protocol leg (gated by `creatorPotOrphaned`). -/
  | rebook (orphaned : Bool)
deriving DecidableEq, Repr

def legStep (l : Leg) : LegOp → Leg
  | .accrue x => { l with assetPot := l.assetPot + x, accrued := l.accrued + x }
  | .claim amt =>
    match splitClaimDebit l.assetPot l.legacyPot amt with
    | none => l
    | some (ap', lp') => { l with assetPot := ap', legacyPot := lp', claimed := l.claimed + amt }
  | .rebook o =>
    if o then { l with assetPot := 0, legacyPot := 0,
                       rebooked := l.rebooked + (l.assetPot + l.legacyPot) } else l

def legRun : Leg → List LegOp → Leg
  | l, [] => l
  | l, op :: ops => legRun (legStep l op) ops

def LegInv (l : Leg) : Prop := l.assetPot + l.legacyPot + l.claimed + l.rebooked = l.accrued

/-- **E7** Over any sequence of accruals, claims and re-books: `pot + claimed + rebooked = accrued`. -/
theorem creator_leg_trace_conservation :
    ∀ (ops : List LegOp) (l : Leg), LegInv l → LegInv (legRun l ops)
  | [], _, h => h
  | op :: ops, l, h => by
    apply creator_leg_trace_conservation ops
    unfold LegInv at *
    cases op with
    | accrue x => simp only [legStep]; omega
    | claim amt =>
      simp only [legStep]
      cases hs : splitClaimDebit l.assetPot l.legacyPot amt with
      | none => simpa using h
      | some p =>
        obtain ⟨ap', lp'⟩ := p
        have := (split_claim_debit_conserves hs).1
        simp only
        omega
    | rebook o =>
      simp only [legStep]
      cases o
      · simpa using h
      · simp only [↓reduceIte]; omega

/-! ===========================================================================
    PART F — ties to the core invariants
    =========================================================================== -/

/-- Abstract four-bucket record of one market's core ledger (74d0e1ba layout: `C`, `I`, `R`, `F`,
    vault-tracked `V`), plus `T` = actual SPL vault balance. -/
structure Buckets where
  C : Nat
  I : Nat
  R : Nat
  F : Nat
  V : Nat
  T : Nat
deriving DecidableEq, Repr

/-- Toly's 4-bucket conservation form: `C + I + R + F = V ∧ V ≤ T_actual`. -/
def Inv (b : Buckets) : Prop := b.C + b.I + b.R + b.F = b.V ∧ b.V ≤ b.T

/-- The compiled core state as buckets, read from the real bytes on `Chain`: the dex account at
    `df.dexKey` (`DexOff` bucket fields) and the SPL vault token account at `df.vaultTokKey`
    (`amount`). Total readers (`Chain.acctOrEmpty`). -/
def bucketsOf (df : Percolator.Verify.DeploymentFacts) (c : LeanSVM.Verify.Chain) : Buckets :=
  { C := ChainBuckets.chainDexC df c, I := ChainBuckets.chainDexI df c,
    R := ChainBuckets.chainDexR df c, F := ChainBuckets.chainDexF df c,
    V := ChainBuckets.chainDexV df c, T := ChainBuckets.chainSplVaultBalance df c }

/-- **F0** The abstract invariant holds at every compiled core state satisfying upstream's
    `Spec.ChainDexConserved` (hence after any `PercolatorAgaveTrace` from a `ChainGlobalInv` start;
    see `bucketsOf_inv_trace`). -/
theorem bucketsOf_inv {df : Percolator.Verify.DeploymentFacts} {c : LeanSVM.Verify.Chain}
    (h : Percolator.Verify.Spec.ChainDexConserved df c) : Inv (bucketsOf df c) :=
  ChainBuckets.chainDexConserved_readers h

/-- **F0-trace (re-based on 87290e9e)** Trace-level form: from any start state satisfying upstream's
    `Promises.ChainGlobalInv`, `Inv (bucketsOf df cₙ)` holds at EVERY `PercolatorAgaveTrace` end
    state (ticks, external txs, user txs, inbound CPIs, matcher txs). Hypotheses are exactly those of
    `PercolatorAgaveTrace.preserves_globalInv`; the proof goes through the dex-only theorem
    `ChainBuckets.chainDexConserved_trace_dexOnly` (only `ChainDexConserved` of the start is used). -/
theorem bucketsOf_inv_trace
    (df : Percolator.Verify.DeploymentFacts) {vaultBump : UInt8}
    (tcb : Percolator.Verify.PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : LeanSVM.Verify.Pubkey → Prop}
    {c₀ cₙ : LeanSVM.Verify.Chain}
    (hAvoid : Percolator.Verify.Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hInv₀ : Percolator.Verify.Promises.ChainGlobalInv df c₀)
    (hTr : Percolator.Verify.Promises.PercolatorAgaveTrace df tcb allowedSigners
      allowedInboundPdas c₀ cₙ) :
    Inv (bucketsOf df cₙ) :=
  bucketsOf_inv (ChainBuckets.chainDexConserved_trace_dexOnly df tcb hAvoid hInv₀.1 hTr)

/-- Non-vacuity of the trace hypotheses on the concrete mainnet-key witness and the real mainnet
    inbound-PDA set. -/
theorem bucketsOf_inv_trace_nonvacuous :
    Percolator.Verify.Promises.ChainGlobalInv
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain ∧
    Percolator.Verify.Promises.InboundPdasAvoidVault
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts
      Percolator.Verify.MainnetFacts.mainnetAllowedInboundPdas :=
  ⟨ChainBuckets.wChain_globalInv, ChainBuckets.mainnet_inboundAvoidVault⟩

/-- **F0-trace (dex-only)** Same conclusion as `bucketsOf_inv_trace`, from a start state that
    needs only `Spec.ChainDexConserved` (no receipt bounds, no S1(a) ADL invariants; on 87290e9e
    there is no `rewardBps` side condition): `ChainBuckets.chainDexConserved_trace_dexOnly`. -/
theorem bucketsOf_inv_trace_dexOnly
    (df : Percolator.Verify.DeploymentFacts) {vaultBump : UInt8}
    (tcb : Percolator.Verify.PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : LeanSVM.Verify.Pubkey → Prop}
    {c₀ cₙ : LeanSVM.Verify.Chain}
    (hAvoid : Percolator.Verify.Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hCons₀ : Percolator.Verify.Spec.ChainDexConserved df c₀)
    (hTr : Percolator.Verify.Promises.PercolatorAgaveTrace df tcb allowedSigners
      allowedInboundPdas c₀ cₙ) :
    Inv (bucketsOf df cₙ) :=
  bucketsOf_inv (ChainBuckets.chainDexConserved_trace_dexOnly df tcb hAvoid hCons₀ hTr)

/-- `bucketsOf_inv_trace` re-derived through the dex-only theorem (`ChainGlobalInv` start). -/
theorem bucketsOf_inv_trace_of_dexOnly
    (df : Percolator.Verify.DeploymentFacts) {vaultBump : UInt8}
    (tcb : Percolator.Verify.PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : LeanSVM.Verify.Pubkey → Prop}
    {c₀ cₙ : LeanSVM.Verify.Chain}
    (hAvoid : Percolator.Verify.Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hInv₀ : Percolator.Verify.Promises.ChainGlobalInv df c₀)
    (hTr : Percolator.Verify.Promises.PercolatorAgaveTrace df tcb allowedSigners
      allowedInboundPdas c₀ cₙ) :
    Inv (bucketsOf df cₙ) :=
  bucketsOf_inv_trace_dexOnly df tcb hAvoid hInv₀.1 hTr

/-- Non-vacuity (and strictness) of the dex-only trace hypotheses: on `ChainBuckets.wChainR`
    (mainnet dex / vault / USDC keys plus one live market with `maxFrontBps > BPS_DEN`) the dex-only start holds,
    the full `ChainGlobalInv` does NOT, the real mainnet inbound-PDA side condition holds, and the
    bridged buckets satisfy `Inv`. The same start also holds on `ChainBuckets.wChain`. -/
theorem bucketsOf_inv_trace_dexOnly_nonvacuous :
    Percolator.Verify.Spec.ChainDexConserved
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChainR ∧
    ¬ Percolator.Verify.Promises.ChainGlobalInv
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChainR ∧
    Percolator.Verify.Promises.InboundPdasAvoidVault
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts
      Percolator.Verify.MainnetFacts.mainnetAllowedInboundPdas ∧
    Inv (bucketsOf Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChainR) ∧
    ChainBuckets.ChainDexOnlyInv
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain :=
  ⟨ChainBuckets.wChainR_dexOnlyInv,
   ChainBuckets.wChainR_not_globalInv, ChainBuckets.mainnet_inboundAvoidVault,
   bucketsOf_inv ChainBuckets.wChainR_dexOnlyInv, ChainBuckets.wChain_dexOnlyInv⟩

/-- **F0 non-vacuity**: on the concrete `ChainBuckets.wChain` (real mainnet dex / vault / USDC keys,
    `mainnetDeploymentFacts`) `ChainDexConserved` holds and the bridged buckets are non-trivial. -/
theorem bucketsOf_inv_nonvacuous :
    Percolator.Verify.Spec.ChainDexConserved
      Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain ∧
    bucketsOf Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain =
      ⟨100, 50, 30, 20, 200, 250⟩ ∧
    Inv (bucketsOf Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ChainBuckets.wChain_readers
  refine ⟨ChainBuckets.wChain_dexConserved, ?_, bucketsOf_inv ChainBuckets.wChain_dexConserved⟩
  simp only [bucketsOf, h1, h2, h3, h4, h5, h6]

/-! #### Option B (comparison only): the pre-74d0e1ba five-bucket form, `S` read as 0

  Kept side by side so the old statements can be compared with Option A. Upstream 74d0e1ba has no
  `S` field, so `bucketsOf5` reads `S := 0`; `inv5_iff_inv` shows the two invariants then agree. -/

/-- Pre-74d0e1ba five-bucket record (`S` = the deleted `totalSurplus`). -/
structure Buckets5 where
  C : Nat
  I : Nat
  R : Nat
  S : Nat
  F : Nat
  V : Nat
  T : Nat
deriving DecidableEq, Repr

/-- Pre-74d0e1ba conservation form: `C + I + R + S + F = V ∧ V ≤ T_actual`. -/
def Inv5 (b : Buckets5) : Prop := b.C + b.I + b.R + b.S + b.F = b.V ∧ b.V ≤ b.T

/-- Embed a four-bucket record as a five-bucket one with `S = 0`. -/
def Buckets.toBuckets5 (b : Buckets) : Buckets5 := ⟨b.C, b.I, b.R, 0, b.F, b.V, b.T⟩

/-- Five-bucket reading of the compiled core (`S` read as 0: the field no longer exists). -/
def bucketsOf5 (df : Percolator.Verify.DeploymentFacts) (c : LeanSVM.Verify.Chain) : Buckets5 :=
  (bucketsOf df c).toBuckets5

/-- With `S = 0` the old five-bucket invariant is exactly the new four-bucket one. -/
theorem inv5_iff_inv (b : Buckets) : Inv5 b.toBuckets5 ↔ Inv b := by
  unfold Inv5 Inv Buckets.toBuckets5; simp only [Nat.add_zero]

/-- **F0 (Option B)** Old-form bridge: `Spec.ChainDexConserved` gives the five-bucket `Inv5`. -/
theorem bucketsOf5_inv {df : Percolator.Verify.DeploymentFacts} {c : LeanSVM.Verify.Chain}
    (h : Percolator.Verify.Spec.ChainDexConserved df c) : Inv5 (bucketsOf5 df c) :=
  (inv5_iff_inv _).2 (bucketsOf_inv h)

/-- **F0-trace (Option B)** Old-form trace bridge, same hypotheses as `bucketsOf_inv_trace`. -/
theorem bucketsOf5_inv_trace
    (df : Percolator.Verify.DeploymentFacts) {vaultBump : UInt8}
    (tcb : Percolator.Verify.PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : LeanSVM.Verify.Pubkey → Prop}
    {c₀ cₙ : LeanSVM.Verify.Chain}
    (hAvoid : Percolator.Verify.Promises.InboundPdasAvoidVault df allowedInboundPdas)
    (hInv₀ : Percolator.Verify.Promises.ChainGlobalInv df c₀)
    (hTr : Percolator.Verify.Promises.PercolatorAgaveTrace df tcb allowedSigners
      allowedInboundPdas c₀ cₙ) :
    Inv5 (bucketsOf5 df cₙ) :=
  (inv5_iff_inv _).2 (bucketsOf_inv_trace df tcb hAvoid hInv₀ hTr)

/-- **F0 non-vacuity (Option B)** on the mainnet-key witness. -/
theorem bucketsOf5_inv_nonvacuous :
    bucketsOf5 Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain =
      ⟨100, 50, 30, 0, 20, 200, 250⟩ ∧
    Inv5 (bucketsOf5 Percolator.Verify.MainnetFacts.mainnetDeploymentFacts ChainBuckets.wChain) := by
  refine ⟨?_, bucketsOf5_inv ChainBuckets.wChain_dexConserved⟩
  unfold bucketsOf5; rw [bucketsOf_inv_nonvacuous.2.1]; rfl

inductive CoreStakeOp where
  /-- deposit / withdraw / accrue / config / auth ops: no core bucket write. -/
  | stakeLocal
  /-- FlushToInsurance → core TopUpInsurance CPI: stake vault tokens into the market vault and I. -/
  | flush (a : Nat)
  /-- tag 87 / ReturnInsurance: `a` out of I to the stake vault, bounded by the entitlement `ent`. -/
  | returnIns (a ent : Nat)
  /-- unsolicited SPL donation to the market vault. -/
  | donate (d : Nat)
deriving DecidableEq, Repr

def coreStakeStep (b : Buckets) : CoreStakeOp → Option Buckets
  | .stakeLocal => some b
  | .flush a => some { b with I := b.I + a, V := b.V + a, T := b.T + a }
  | .returnIns a ent =>
    if a ≤ ent ∧ a ≤ b.I then some { b with I := b.I - a, V := b.V - a, T := b.T - a } else none
  | .donate d => some { b with T := b.T + d }

def coreStakeRun : Buckets → List CoreStakeOp → Option Buckets
  | b, [] => some b
  | b, op :: ops =>
    match coreStakeStep b op with
    | none => none
    | some b' => coreStakeRun b' ops

/-- **F1** Every stake op preserves `C + I + R + F = V ∧ V ≤ T_actual`. -/
theorem conservation_tie {b b' : Buckets} {op : CoreStakeOp}
    (hInv : Inv b) (h : coreStakeStep b op = some b') : Inv b' := by
  obtain ⟨hE, hT⟩ := hInv
  cases op with
  | stakeLocal => simp only [coreStakeStep, Option.some.injEq] at h; subst h; exact ⟨hE, hT⟩
  | flush a =>
    simp only [coreStakeStep, Option.some.injEq] at h; subst h
    exact ⟨by simp only; omega, by simp only; omega⟩
  | returnIns a ent =>
    simp only [coreStakeStep] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨by simp only; omega, by simp only; omega⟩
    · exact absurd h (by simp)
  | donate d =>
    simp only [coreStakeStep, Option.some.injEq] at h; subst h
    exact ⟨hE, by simp only; omega⟩

/-- **F2** Trace form of F1. -/
theorem conservation_trace_tie :
    ∀ (ops : List CoreStakeOp) (b b' : Buckets), Inv b → coreStakeRun b ops = some b' → Inv b'
  | [], b, b', hInv, h => by
    simp only [coreStakeRun, Option.some.injEq] at h; subst h; exact hInv
  | op :: ops, b, b', hInv, h => by
    cases hs : coreStakeStep b op with
    | none => simp [coreStakeRun, hs] at h
    | some b₁ =>
      simp only [coreStakeRun, hs] at h
      exact conservation_trace_tie ops b₁ b' (conservation_tie hInv hs) h

/-- Per-market step: only market `m`'s buckets are written. -/
def mktStep {M : Type} [DecidableEq M] (mk : M → Buckets) (m : M) (op : CoreStakeOp) :
    Option (M → Buckets) :=
  (coreStakeStep (mk m) op).map (fun b' => fun m' => if m' = m then b' else mk m')

/-- **F3** Isolation footprint: a stake op on market `m` leaves every other market unchanged. -/
theorem isolation_footprint_tie {M : Type} [DecidableEq M] {mk mk' : M → Buckets} {m : M}
    {op : CoreStakeOp} (h : mktStep mk m op = some mk') : ∀ m', m' ≠ m → mk' m' = mk m' := by
  intro m' hne
  unfold mktStep at h
  cases hs : coreStakeStep (mk m) op with
  | none => simp [hs] at h
  | some b' =>
    simp only [hs, Option.map_some, Option.some.injEq] at h
    subst h
    simp [hne]

/-- **F3b** Per-market conservation is preserved on every market by a stake op on any one market. -/
theorem isolation_inv_tie {M : Type} [DecidableEq M] {mk mk' : M → Buckets} {m : M}
    {op : CoreStakeOp} (hInv : ∀ x, Inv (mk x)) (h : mktStep mk m op = some mk') : ∀ x, Inv (mk' x) := by
  intro x
  by_cases hx : x = m
  · subst hx
    unfold mktStep at h
    cases hs : coreStakeStep (mk x) op with
    | none => simp [hs] at h
    | some b' =>
      simp only [hs, Option.map_some, Option.some.injEq] at h
      subst h
      simpa using conservation_tie (hInv x) hs
  · rw [isolation_footprint_tie h x hx]; exact hInv x

/-- **F4** Insurance drops only by an entitlement-bounded return, by exactly that amount. -/
theorem insurance_entitlement_tie {b b' : Buckets} {op : CoreStakeOp}
    (h : coreStakeStep b op = some b') (hlt : b'.I < b.I) :
    ∃ a ent, op = .returnIns a ent ∧ a ≤ ent ∧ b.I - b'.I = a := by
  cases op with
  | stakeLocal => simp only [coreStakeStep, Option.some.injEq] at h; subst h; omega
  | flush a => simp only [coreStakeStep, Option.some.injEq] at h; subst h; simp only at hlt; omega
  | returnIns a ent =>
    simp only [coreStakeStep] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨a, ent, rfl, hc.1, by simp only; omega⟩
    · exact absurd h (by simp)
  | donate d => simp only [coreStakeStep, Option.some.injEq] at h; subst h; simp only at hlt; omega

/-- **F5** Stake-local ops never draw I (or touch any bucket). -/
theorem insurance_never_drawn_by_local {b b' : Buckets}
    (h : coreStakeStep b .stakeLocal = some b') : b' = b := by
  simp only [coreStakeStep, Option.some.injEq] at h; exact h.symm

/-- **F6** can_always_withdraw tie: stake ops never touch user capital `C`, and after any stake op
    `C` stays fully backed (`C ≤ V ≤ T_actual`), so a withdrawal Thm 4a/4b allows before the op is
    still backed after it. -/
theorem can_always_withdraw_tie {b b' : Buckets} {op : CoreStakeOp}
    (hInv : Inv b) (h : coreStakeStep b op = some b') : b'.C = b.C ∧ b'.C ≤ b'.V ∧ b'.V ≤ b'.T := by
  have hI' := conservation_tie hInv h
  have hC : b'.C = b.C := by
    cases op with
    | stakeLocal => simp only [coreStakeStep, Option.some.injEq] at h; subst h; rfl
    | flush a => simp only [coreStakeStep, Option.some.injEq] at h; subst h; rfl
    | returnIns a ent =>
      simp only [coreStakeStep] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · exact absurd h (by simp)
    | donate d => simp only [coreStakeStep, Option.some.injEq] at h; subst h; rfl
  refine ⟨hC, ?_, hI'.2⟩
  have := hI'.1
  omega

/-! ===========================================================================
    NON-VACUITY WITNESSES (every theorem's hypotheses are satisfiable)
    =========================================================================== -/

example : stakeMint 100 200 50 = some 25 := by decide
example : stakeRedeem 125 250 25 = some 50 := by decide
example : stakeMint 3 10 7 = some 2 ∧ stakeRedeem 5 17 2 = some 6 := by decide   -- A5 witness
example : redeemAll 100 1000 [10, 20, 70] = some 1000 := by decide              -- A9 witness
example : poolValue 1000 200 300 100 = some 600 := by decide                     -- A10 witness
example : firstLoss 1000 5000 1500 = (1000, 500, 0) := by decide                 -- B3 witness (0 < insLoss)
example : firstLoss 1000 5000 10000 = (1000, 5000, 4000) := by decide            -- B5 witness (0 < uncovered)
example : firstLoss 1000 5000 800 = (800, 0, 0) := by decide                     -- B4 witness
example : receiptValue 40 1000 100 = 400 := by decide                            -- C1/C2 witness
example : stakeRedeem 10 400 5 = some 200 ∧ 400 ≤ receiptValue 40 1000 100 := by decide  -- C2/C3
example : redeemAll 10 400 [5, 5] = some 400 ∧ 40 ≤ 100 := by decide            -- C4 witness
example : 1000 * 100 ≤ 1200 * 100 := by decide                                   -- C5 witness

/-- D1 witness: a live admin burns. -/
example : authStep id 9 ⟨1, 2, 0, 3⟩ (.burnPoolAdmin 2) = some ⟨1, 0, 0, 3⟩ := by decide
/-- D2 witness: the only live move after both burns, when unbound, is the holder's own tag 65. -/
example : authStep id 9 ⟨0, 0, 0, 3⟩ (.coreTag65 3 4 true) = some ⟨0, 0, 0, 4⟩ := by decide
/-- D3 witness: fully burned + bound state exists, and a nonempty op list leaves it fixed. -/
example : authRun id 9 ⟨0, 0, 0, 9⟩ [.coreTag65 9 4 true, .bindViaCore 0, .acceptAdmin 0] = ⟨0, 0, 0, 9⟩ := by
  decide
/-- D4/D5 witness: a bind by the pool admin who is the current insurance authority. -/
example : authStep id 9 ⟨1, 2, 0, 2⟩ (.bindViaCore 2) = some ⟨1, 2, 0, 9⟩ := by decide
/-- D4 rotate witness. -/
example : authStep id 9 ⟨1, 2, 0, 9⟩ (.rotateViaCore 2 5 true) = some ⟨1, 2, 0, 5⟩ := by decide
/-- D6 witness: `id` is injective and binds pool 9. -/
example : ∀ x y : Nat, id x = id y → x = y := fun _ _ h => h
/-- D7 witness: accept by the pending admin. -/
example : authStep id 9 ⟨1, 2, 7, 3⟩ (.acceptAdmin 7) = some ⟨1, 7, 0, 3⟩ := by decide

example : claimRoute 0 true = .payee := by decide                                -- E1
example : splitClaimDebit 30 50 60 = some (0, 20) := by decide                   -- E3
example : splitClaimDebit 30 50 81 = none := by decide                           -- E4
example : creatorPotOrphaned 0 true 5 true = true := by decide                   -- E6
example : LegInv ⟨0, 0, 0, 0, 0⟩ ∧
    legRun ⟨0, 0, 0, 0, 0⟩ [.accrue 100, .claim 30, .rebook true] = ⟨0, 0, 100, 30, 70⟩ := by
  refine ⟨rfl, by decide⟩                                                         -- E7

/-- F1/F4/F6 witness: a conserving state and a successful entitlement-bounded return. -/
example : Inv ⟨10, 20, 0, 0, 30, 35⟩ ∧
    coreStakeStep ⟨10, 20, 0, 0, 30, 35⟩ (.returnIns 5 8) = some ⟨10, 15, 0, 0, 25, 30⟩ := by
  refine ⟨⟨rfl, by decide⟩, by decide⟩
/-- F3 witness. -/
example : mktStep (M := Bool) (fun _ => ⟨10, 20, 0, 0, 30, 35⟩) true (.flush 1) ≠ none := by
  simp [mktStep, coreStakeStep]

end Percolator.StakeMath
