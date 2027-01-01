/-
  Percolator.PercolatorVault
  Minimal, formally verified, zero-key permissionless Percolator Liquidity Vault program
  that composes with `percolator-lean` via CPI (`sol_invoke_signed_c`) with ZERO core changes.

  Capabilities & Mainnet Security Guarantees:
  - Owns a cross-margin `percolator` `Portfolio` via cryptographically verified PDA
    `SHA-256("pvlt" || vault.key || [pdaBump] || progId || "ProgramDerivedAddress")`
    (`!(isSigner vaultAuthPda)` + `sysSha256` check in `InitVault` closes EOA signer spoofing!).
  - **Zero Persistent Operator / Strategist Keys (Compact `320 B` Adminless Layout)**:
    * `SetVaultMatcher` is strictly ONE-SHOT (`vaultPfl.matcherCtx == 0`), authorized by `isSigner vault`,
      and pins `ammCtx.percolatorProg == percProg` + immutable `allowedMarkets` subset + safe AMM bounds.
      Deployers bundle `InitVault + SetVaultMatcher` atomically and discard the `vault` keypair; LPs
      verify `vaultPfl.matcherCtx != 0` on-chain before depositing.
    * `VaultTakeoverLiquidate` is 100% permissionless, EV+-gated against live spot, `≤ 10%` IM-capped
      (entry cap, while `WithdrawVault` exits at `≤ 20%`: Issue #59 hysteresis band),
      exclusively for reduce-only Liquidation Vaults (`ammCtx.paused == 1`), and pins `ammCtx.percolatorProg == percProg`.
    * Deposits and withdrawals have no pause field. `WithdrawVault` still needs core `WithdrawCollateral`
      AND the vault's own `20%` exit gate (`VErr.imCapExceeded`). Zero-payout dust burns skip that gate.
  - **100% Auto-Compounding Yield**: Matcher spread profits accrue directly to `vaultPfl.capital`,
    AND `VaultTakeoverLiquidate` routes keeper liquidation fees into `vaultFeeTok` and immediately
    CPIs `percolator::DepositCollateral` back into `vaultPfl` for vault depositors!
  - **Anti-Arbitrage Dual-NAV Pricing & Full 5-Dimension Coherent Freshness**:
    * Every open leg on `vaultPfl` MUST be refreshed in `curSlot`, post-oracle, non-bankrupt,
      with live `entryK == mkt.kSide` AND live `cachedMm == computeMarginWithFloor(rawB * adl / ADL_ONE, markP, mmBps, minMm)`
      before minting OR burning shares!
    * Deposits require symmetric realized equity (`navDep == totCap`, i.e., `Σ posPnl == 0`),
      pricing shares against `totCap = freeCap + totalLockedMm` (zero incumbent dilution & zero newcomer skim).
    * Withdrawals price redemptions pro-rata against realized `totCap = freeCap + totalLockedMm`
      (`payout = floor(burnSh * totCap / totSh)`), succeeding when remaining equity satisfies core
      `WithdrawCollateral` (`freeCap >= payout ∧ totCap - payout >= totalIm`) AND the exit gate
      `postIm == 0 ∨ postIm <= postEq / 5` (Issue #52 F14a). New risk enters only at `totalIm <= equity / 10`
      (takeovers here, risk-increasing `OracleAmmMatcher` fills there), so at the entry cap a withdrawal
      of up to 50% of equity passes the exit gate (`pv_hysteresis_half_equity_withdrawal_headroom`).
      Adverse price moves after entry can erode that headroom. 100% is withdrawable once positions unwind.
  - **Uniswap-V2 Permanent Dead Shares (`DEAD_PV_SHARES = 1_000`) & Anti-Donation-Capture**:
    * First deposit requires `amount ≥ minDeposit ≥ 1_000_000`, mints `amount - 1_000` user shares,
      and sets `totalShares := navDep + amount` — permanently locking `navDep + 1_000` dead shares!
    * `WithdrawVault` enforces `totSh - burnSh ≥ 1_000`, making post-partial-withdraw share-inflation
      attacks strictly unprofitable (~99.9% of any donation burned to dead shares, `pv_donation_attack_unprofitable`)!
  - **Zero Rent Leak**: Full `WithdrawVault` (`receipt.shares == 0`) auto-closes `VaultReceipt`
    (`zeroWords` + `MAGIC_CLOSED` + full rent lamport refund to `owner`).
-/
import LeanSVM.Math
import LeanSVM.Token2022
import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.Token2022Specs
import Percolator.Layout
import Percolator.OracleAdapter
import Percolator.OracleAmmMatcher
import Percolator.Vault.Impl.VaultGuardsDsl

namespace Percolator.PercolatorVault

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

theorem pv_layout_sizes_valid :
    PvOff.allowedMarkets + MAX_LEGS * 8 ≤ PvOff.size ∧ PvOff.size % 8 == 0 ∧
    PvOff.totalTakeoverCount + 8 ≤ PvOff.size ∧ PvRecOff.lastAccrualSlot + 8 ≤ PvRecOff.size ∧
    PvRecOff.minShares + 8 ≤ PvRecOff.size ∧
    PvRecOff.lastDepositSlot + 8 ≤ PvRecOff.size ∧ PvRecOff.size % 8 == 0 ∧
    PvOff.totalPendingShares + 8 ≤ PvOff.size := by
  decide

/-! ### Pure PercolatorVault Share-Pool Specification & Formal Proofs (0 `sorry`, 0 custom axioms) -/

/-- Pure vault deposit share minting: returns `(mintShares, newTotalShares)`.
    When `totalShares = 0`, permanently locks `navDep + DEAD_PV_SHARES` unowned dead shares
    (`mintShares = amount - DEAD_PV_SHARES`, `newTotalShares = navDep + amount`), blocking BOTH
    pre-deposit donation capture AND post-partial-withdrawal share-inflation attacks (Issue #13)! -/
def pvMintSharesNat (amount totalShares navDep : Nat) : Nat × Nat :=
  if totalShares = 0 then
    (amount - DEAD_PV_SHARES.toNat, navDep + amount)
  else if navDep = 0 then
    (0, totalShares)
  else
    let m := (amount * totalShares) / navDep
    (m, totalShares + m)

/-- Pure vault redemption payout against conservative realized `capital`:
    `floor(burnShares * capital / totalShares)`. -/
def pvWithdrawPayoutNat (burnShares totalShares capital : Nat) : Nat :=
  if totalShares = 0 then 0 else (burnShares * capital) / totalShares

/-- **THEOREM 1 (`pv_first_deposit_locks_donation`)**:
    When `totalShares = 0` and an attacker/donor previously sent `preCap` directly into `vaultPfl`,
    depositing `amount` mints `amount - DEAD_PV_SHARES` shares out of `preCap + posPnl + amount`
    total shares, so immediate full redemption yields `≤ amount` (ZERO stolen donation!). -/
theorem pv_first_deposit_locks_donation (preCap posPnl amount : Nat) :
    let (minted, newTot) := pvMintSharesNat amount 0 (preCap + posPnl)
    pvWithdrawPayoutNat minted newTot (preCap + amount) ≤ amount := by
  unfold pvMintSharesNat pvWithdrawPayoutNat
  simp only [↓reduceIte]
  by_cases hz : preCap + posPnl + amount = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < preCap + posPnl + amount := by omega
    have hle1 : (amount - DEAD_PV_SHARES.toNat) * (preCap + amount) ≤ amount * (preCap + amount) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hle2 : amount * (preCap + amount) ≤ amount * (preCap + posPnl + amount) :=
      Nat.mul_le_mul_left amount (by omega)
    have hdiv := Nat.div_le_div_right (c := preCap + posPnl + amount) (Nat.le_trans hle1 hle2)
    rwa [Nat.mul_div_cancel _ hpos] at hdiv

/-- **THEOREM 1B (`pv_dead_shares_invariant` — Issue #13 Permanent Dead-Share Floor)**:
    1. After the first deposit (`amount ≥ MIN_FIRST_PV_DEPOSIT`), `newTotalShares ≥ DEAD_PV_SHARES`
       and `minted + DEAD_PV_SHARES ≤ newTotalShares`.
    2. Every subsequent deposit preserves `totalShares' ≥ DEAD_PV_SHARES`.
    3. Every withdrawal enforcing `totalShares - burnShares ≥ DEAD_PV_SHARES` preserves
       `totalShares' ≥ DEAD_PV_SHARES`. -/
theorem pv_dead_shares_invariant
    (amount navDep totalShares burnShares : Nat)
    (hFirstAmt : MIN_FIRST_PV_DEPOSIT.toNat ≤ amount)
    (hTotGe : DEAD_PV_SHARES.toNat ≤ totalShares)
    (hWdrFloor : DEAD_PV_SHARES.toNat ≤ totalShares - burnShares) :
    let (m0, t0) := pvMintSharesNat amount 0 navDep
    (DEAD_PV_SHARES.toNat ≤ t0 ∧ m0 + DEAD_PV_SHARES.toNat ≤ t0) ∧
    DEAD_PV_SHARES.toNat ≤ (pvMintSharesNat amount totalShares navDep).2 ∧
    DEAD_PV_SHARES.toNat ≤ totalShares - burnShares := by
  have hDlt : DEAD_PV_SHARES.toNat ≤ MIN_FIRST_PV_DEPOSIT.toNat := by decide
  refine ⟨?_, ?_, hWdrFloor⟩
  · omega
  · unfold pvMintSharesNat
    by_cases ht : totalShares = 0
    · omega
    · simp only [ht, ↓reduceIte]
      by_cases hn : navDep = 0
      · simp only [hn, ↓reduceIte]; exact hTotGe
      · simp only [hn, ↓reduceIte]; exact Nat.le_trans hTotGe (Nat.le_add_right _ _)

/-- **THEOREM 1C (`pv_donation_attack_unprofitable` — Issue #13 Share-Inflation Impossibility)**:
    For ANY dead-share floor `D ≥ 1` (on-chain `D = DEAD_PV_SHARES = 1_000`), attacker shares `s`,
    pre-donation vault capital `cap`, attacker direct `DepositCollateral` donation `C`, and victim
    deposit `A`: whenever `s * cap ≤ C * (D * D + (D - 1) * s)` (covering EVERY partial-withdrawal +
    donation attack such as `s = 1, cap = 1001, C = 10B` with `D = 1_000`!), the attacker's post-victim
    redemption payout is STRICTLY bounded by their pre-attack value plus their own donation:
      `pvWithdrawPayoutNat s (D + s + m) (cap + C + A) ≤ pvWithdrawPayoutNat s (D + s) cap + C`
    (ZERO profit — and for `D = 1_000, s = 1`, `~99.9%` of the attacker's donation `C` is permanently
    burned to dead shares!). -/
theorem pv_donation_attack_unprofitable
    (D s cap C A : Nat)
    (hD : 1 ≤ D)
    (hN1Pos : 0 < cap + C)
    (hCond : s * cap ≤ C * (D * D + (D - 1) * s)) :
    let T0 := D + s
    let N1 := cap + C
    let m  := (pvMintSharesNat A T0 N1).1
    pvWithdrawPayoutNat s (T0 + m) (N1 + A) ≤ pvWithdrawPayoutNat s T0 cap + C := by
  dsimp only
  have hT0Pos : 0 < D + s := by omega
  have hT0Ne : D + s ≠ 0 := by omega
  have hN1Ne : cap + C ≠ 0 := by omega
  unfold pvMintSharesNat pvWithdrawPayoutNat
  simp only [hT0Ne, hN1Ne, ↓reduceIte]
  let T0 := D + s
  let N1 := cap + C
  let m  := (A * T0) / N1
  let q0 := (s * cap) / T0
  have hT2Pos : 0 < T0 + m := Nat.lt_of_lt_of_le hT0Pos (Nat.le_add_right T0 m)
  have hT2Ne : T0 + m ≠ 0 := Nat.ne_of_gt hT2Pos
  change (if T0 + m = 0 then 0 else (s * (N1 + A)) / (T0 + m)) ≤ q0 + C
  simp only [hT2Ne, ↓reduceIte]
  -- Exact floor bounds: `A * T0 < (m + 1) * N1` and `s * cap < (q0 + 1) * T0`:
  have hAT0 : A * T0 + 1 ≤ (m + 1) * N1 := by
    have hdm := Nat.div_add_mod (A * T0) N1
    have hmod : (A * T0) % N1 < N1 := Nat.mod_lt (A * T0) hN1Pos
    dsimp only [m]
    rw [Nat.mul_comm N1] at hdm
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hq0 : s * cap + 1 ≤ (q0 + 1) * T0 := by
    have hdm := Nat.div_add_mod (s * cap) T0
    have hmod : (s * cap) % T0 < T0 := Nat.mod_lt (s * cap) hT0Pos
    dsimp only [q0]
    rw [Nat.mul_comm T0] at hdm
    rw [Nat.add_mul, Nat.one_mul]; omega
  -- Key algebraic margin from `hCond`: `s * cap + s * C ≤ C * D * (T0 + m)`:
  have hKey : s * cap + s * C ≤ C * D * (T0 + m) := by
    have h1 : C * (D * D + (D - 1) * s) + s * C = C * D * (D + s) := by
      have hsub : D * D + (D - 1) * s + s = D * (D + s) := by
        rw [Nat.mul_add, Nat.sub_mul, Nat.one_mul]
        have : s ≤ D * s := by
          calc s = 1 * s := (Nat.one_mul s).symm
            _ ≤ D * s := Nat.mul_le_mul_right s hD
        omega
      calc C * (D * D + (D - 1) * s) + s * C
          = C * (D * D + (D - 1) * s) + C * s := by rw [Nat.mul_comm s C]
        _ = C * (D * D + (D - 1) * s + s) := (Nat.mul_add C _ s).symm
        _ = C * (D * (D + s)) := by rw [hsub]
        _ = C * D * (D + s) := by ac_rfl
    have h2 : C * D * (D + s) ≤ C * D * (T0 + m) := Nat.mul_le_mul_left (C * D) (Nat.le_add_right T0 m)
    omega
  -- Show `s * (N1 + A) * T0 < (q0 + C + 1) * (T0 + m) * T0`:
  have hLhs : s * (N1 + A) * T0 + s ≤ s * N1 * (T0 + m) + s * N1 := by
    have hMul := Nat.mul_le_mul_left s hAT0
    have hA1 : s * (N1 + A) * T0 + s = s * N1 * T0 + s * (A * T0 + 1) := by
      rw [Nat.mul_add s N1 A, Nat.add_mul, Nat.mul_add s (A * T0) 1, Nat.mul_one, Nat.mul_assoc s A T0]
      omega
    have hA2 : s * N1 * T0 + s * ((m + 1) * N1) = s * N1 * (T0 + m) + s * N1 := by
      rw [Nat.mul_add (s * N1) T0 m, Nat.add_mul m 1 N1, Nat.one_mul, Nat.mul_add s (m * N1) N1]
      have : s * (m * N1) = s * N1 * m := by ac_rfl
      rw [this]; omega
    rw [hA1, ← hA2]; exact Nat.add_le_add_left hMul _
  have hRhs : (s * cap + 1 + C * T0) * (T0 + m) ≤ (q0 + C + 1) * (T0 + m) * T0 := by
    have h1 : s * cap + 1 + C * T0 ≤ (q0 + C + 1) * T0 := by
      have : (q0 + C + 1) * T0 = (q0 + 1) * T0 + C * T0 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      omega
    have h2 := Nat.mul_le_mul_right (T0 + m) h1
    have h3 : (q0 + C + 1) * T0 * (T0 + m) = (q0 + C + 1) * (T0 + m) * T0 := by ac_rfl
    omega
  have hGap : s * N1 * (T0 + m) + s * N1 < (s * cap + 1 + C * T0) * (T0 + m) + s := by
    have hSN1 : s * N1 = s * cap + s * C := Nat.mul_add s cap C
    have hCT0 : C * T0 = C * D + s * C := by rw [Nat.mul_add C D s, Nat.mul_comm C s]
    have hExp1 : (s * cap + 1 + C * T0) * (T0 + m) =
        s * N1 * (T0 + m) + C * D * (T0 + m) + (T0 + m) := by
      rw [hSN1, hCT0, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    rw [hExp1, hSN1]
    omega
  have hStrictMul : s * (N1 + A) * T0 < (q0 + C + 1) * (T0 + m) * T0 := by omega
  have hStrict : s * (N1 + A) < (q0 + C + 1) * (T0 + m) :=
    Nat.lt_of_mul_lt_mul_right hStrictMul
  have hDivLt : (s * (N1 + A)) / (T0 + m) < q0 + C + 1 :=
    (Nat.div_lt_iff_lt_mul hT2Pos).mpr hStrict
  omega

/-- **THEOREM 2 (`pv_nav_no_dilution_arb` — Zero Deposit-Then-Withdraw Arbitrage!)**:
    For ANY existing pool (`totalShares > 0`, `capital > 0`, `posPnl ≥ 0`), depositing `amount`
    at optimistic `navDep = capital + posPnl` and immediately burning the minted shares at
    realized `navWdr = capital + amount` can NEVER return more than `amount`! -/
theorem pv_nav_no_dilution_arb (amount totalShares capital posPnl : Nat)
    (hTot : 0 < totalShares) (hCap : 0 < capital) :
    let (minted, newTot) := pvMintSharesNat amount totalShares (capital + posPnl)
    pvWithdrawPayoutNat minted newTot (capital + amount) ≤ amount := by
  unfold pvMintSharesNat pvWithdrawPayoutNat
  have hTne : totalShares ≠ 0 := by omega
  have hNne : capital + posPnl ≠ 0 := by omega
  simp only [hTne, hNne, ↓reduceIte]
  let m := (amount * totalShares) / (capital + posPnl)
  have hDenPos : 0 < totalShares + m := Nat.add_pos_left hTot m
  have hDenNe : totalShares + m ≠ 0 := Nat.ne_of_gt hDenPos
  change (if totalShares + m = 0 then 0 else (m * (capital + amount)) / (totalShares + m)) ≤ amount
  simp only [hDenNe, ↓reduceIte]
  have hmMul : m * (capital + posPnl) ≤ amount * totalShares := Nat.div_mul_le_self _ _
  have hmCap : m * capital ≤ amount * totalShares := by
    have : m * capital ≤ m * (capital + posPnl) := Nat.mul_le_mul_left m (by omega)
    omega
  have hnum : m * (capital + amount) ≤ amount * (totalShares + m) := by
    rw [Nat.mul_add m capital amount, Nat.mul_add amount totalShares m, Nat.mul_comm m amount]
    omega
  have hdiv := Nat.div_le_div_right (c := totalShares + m) hnum
  rwa [Nat.mul_div_cancel _ hDenPos] at hdiv

/-- **THEOREM 2B (`pv_deposit_symmetric_no_newcomer_loss` — Issue #121 Fix!)**:
    When `handleDepositVault` enforces `navDep == totCap` (`posPnl = 0`, zero unsettled pending PnL),
    deposit NAV and withdrawal NAV are 100% SYMMETRIC (`navDep = capital`):
    1. Incumbents experience ZERO dilution (`payout ≤ amount`), AND
    2. Newcomers experience ZERO `%` value transfer to incumbents:
       `amount * (totalShares + minted) < (minted + 1) * (capital + amount)` (within 1 share's
       floor-rounding atom — ZERO `posPnl / (totCap + posPnl)` skimming!). -/
theorem pv_deposit_symmetric_no_newcomer_loss (amount totalShares capital : Nat)
    (hTot : 0 < totalShares) (hCap : 0 < capital) :
    let (minted, newTot) := pvMintSharesNat amount totalShares capital
    pvWithdrawPayoutNat minted newTot (capital + amount) ≤ amount ∧
    amount * newTot < (minted + 1) * (capital + amount) := by
  have hNoDil := pv_nav_no_dilution_arb amount totalShares capital 0 hTot hCap
  simp only [Nat.add_zero] at hNoDil
  have hTne : totalShares ≠ 0 := by omega
  have hCne : capital ≠ 0 := by omega
  have hEq : pvMintSharesNat amount totalShares capital =
      ((amount * totalShares) / capital, totalShares + (amount * totalShares) / capital) := by
    unfold pvMintSharesNat
    simp only [hTne, hCne, ↓reduceIte]
  rw [hEq] at hNoDil ⊢
  dsimp only at hNoDil ⊢
  refine ⟨hNoDil, ?_⟩
  have hlt : amount * totalShares < ((amount * totalShares) / capital + 1) * capital := by
    have hdm := Nat.div_add_mod (amount * totalShares) capital
    have hmc := Nat.mul_comm capital ((amount * totalShares) / capital)
    have hmod : (amount * totalShares) % capital < capital := Nat.mod_lt _ hCap
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h1 : amount * (totalShares + (amount * totalShares) / capital) =
      amount * totalShares + amount * ((amount * totalShares) / capital) := Nat.mul_add _ _ _
  have h2 : ((amount * totalShares) / capital + 1) * (capital + amount) =
      ((amount * totalShares) / capital + 1) * capital + ((amount * totalShares) / capital) * amount + amount := by
    rw [Nat.mul_add ((amount * totalShares) / capital + 1) capital amount,
        Nat.add_mul ((amount * totalShares) / capital) 1 amount, Nat.one_mul]; omega
  rw [h1, h2, Nat.mul_comm ((amount * totalShares) / capital) amount]
  omega

/-- **THEOREM 3 (`pv_withdraw_le_capital`)**:
    For any `burnShares ≤ totalShares`, `pvWithdrawPayoutNat burnShares totalShares capital ≤ capital`. -/
theorem pv_withdraw_le_capital (burnShares totalShares capital : Nat) (hle : burnShares ≤ totalShares) :
    pvWithdrawPayoutNat burnShares totalShares capital ≤ capital := by
  unfold pvWithdrawPayoutNat
  by_cases hz : totalShares = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < totalShares := by omega
    have hm : burnShares * capital ≤ totalShares * capital := Nat.mul_le_mul_right capital hle
    have hd := Nat.div_le_div_right (c := totalShares) hm
    rwa [Nat.mul_div_cancel_left _ hpos] at hd

/-- **THEOREM 3B (`pv_hysteresis_half_equity_withdrawal_headroom`, Issue #59 hysteresis band)**:
    New risk enters a vault only at or below the `10%` ENTRY cap (`totalIm ≤ equity / 10`: enforced after
    `VaultTakeoverLiquidate`, and on risk-increasing `OracleAmmMatcher` fills). From any such state, ANY
    withdrawal of up to 50% of equity (`payout ≤ equity / 2`) satisfies `WithdrawVault`'s `20%` EXIT gate
    `totalIm ≤ (equity - payout) / 5`. So no taker or keeper can use an admitted fill or takeover to leave a
    vault at its withdrawal gate. (Tight: `totalIm = 1`, `equity = 10`, `payout = 5` meets the gate with equality.) -/
theorem pv_hysteresis_half_equity_withdrawal_headroom (totalIm equity payout : Nat)
    (hEntry : totalIm ≤ equity / 10) (hPay : payout ≤ equity / 2) :
    totalIm ≤ (equity - payout) / 5 := by
  omega

/-- **THEOREM 3C (`pv_hysteresis_exit_gate_passes`)**: the same headroom for the `UInt64` boolean that
    `handleWithdrawVault` requires (`payout == 0 || postIm == 0 || postIm <= postEq / 5`), ASSUMING a withdrawal
    leaves `totalIm` unchanged and `postEq = preEq - payout`. Pure arithmetic, not a handler simulation: the handler
    facts (dust burns skip the Core CPI and this gate, paying withdrawals must pass it) are
    `Verify.TypedCompanionSuite.percolatorVault_deposit_withdraw_nav_bounds` (`WithdrawChecks`). -/
theorem pv_hysteresis_exit_gate_passes (payout totalIm preEq postEq : UInt64)
    (hPost : postEq.toNat = preEq.toNat - payout.toNat)
    (hEntry : totalIm ≤ preEq / 10) (hPay : payout ≤ preEq / 2) :
    (payout == 0 || totalIm == 0 || totalIm <= postEq / 5) = true := by
  have hIm : totalIm.toNat ≤ preEq.toNat / 10 := by simpa using UInt64.le_iff_toNat_le.mp hEntry
  have hOut : payout.toNat ≤ preEq.toNat / 2 := by simpa using UInt64.le_iff_toNat_le.mp hPay
  have hGate : totalIm ≤ postEq / 5 := UInt64.le_iff_toNat_le.mpr (by
    simpa [hPost] using pv_hysteresis_half_equity_withdrawal_headroom _ _ _ hIm hOut)
  simp [hGate]

private theorem sum_floor_pv_le (C T : Nat) (xs : List Nat) :
    (xs.map (fun b => (b * C) / T)).sum ≤ (xs.sum * C) / T := by
  induction xs with
  | nil => simp
  | cons b tl ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hT : T = 0
    · subst hT; simp at ih ⊢; exact ih
    · have hpos : 0 < T := by omega
      have h1 : (b * C) / T * T ≤ b * C := Nat.div_mul_le_self _ _
      have h2 : (tl.sum * C) / T * T ≤ tl.sum * C := Nat.div_mul_le_self _ _
      have h3 : ((b * C) / T + (tl.sum * C) / T) * T ≤ (b + tl.sum) * C := by
        rw [Nat.add_mul, Nat.add_mul]; omega
      have h4 := (Nat.le_div_iff_mul_le hpos).mpr h3
      omega

/-- **THEOREM 4 (`pv_sum_withdrawals_solvent`)**:
    For ANY finite set of vault depositors with `sharesList.sum ≤ totalShares`, the sum of all
    individual pro-rata redemptions is strictly `≤ capital` (100% solvent, zero rounding shortfall!). -/
theorem pv_sum_withdrawals_solvent (totalShares capital : Nat) (sharesList : List Nat)
    (hsum : sharesList.sum ≤ totalShares) :
    (sharesList.map (fun b => pvWithdrawPayoutNat b totalShares capital)).sum ≤ capital := by
  unfold pvWithdrawPayoutNat
  by_cases hz : totalShares = 0
  · simp only [hz, ↓reduceIte]
    have h0 : ∀ xs : List Nat, (xs.map (fun _ => 0)).sum = 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ tl ih => simp [ih]
    rw [h0]; exact Nat.zero_le _
  · simp only [hz, ↓reduceIte]
    have hle1 := sum_floor_pv_le capital totalShares sharesList
    have hpos : 0 < totalShares := by omega
    have hle2 : (sharesList.sum * capital) / totalShares ≤ capital := by
      have hm := Nat.mul_le_mul_right capital hsum
      have hd := Nat.div_le_div_right (c := totalShares) hm
      rwa [Nat.mul_div_cancel_left _ hpos] at hd
    omega

/-- **THEOREM 5 (`pv_strategist_subset_blocks_scam`)**:
    If `matcherAllowed ⊆ vaultAllowed` (`∀ m ∈ matcherAllowed, m ∈ vaultAllowed`), then any
    scam market `scamMid ∉ vaultAllowed` is automatically excluded from `matcherAllowed` too —
    so strategist can NEVER rug depositors via an unwhitelisted `M_scam` market! -/
theorem pv_strategist_subset_blocks_scam (vaultAllowed matcherAllowed : List Nat) (scamMid : Nat)
    (hSub : ∀ m ∈ matcherAllowed, m ∈ vaultAllowed)
    (hScam : scamMid ∉ vaultAllowed) :
    scamMid ∉ matcherAllowed :=
  fun hmem => hScam (hSub scamMid hmem)

/-! ### Runtime Helpers & Outlined CPIs -/

def copyPvMarketsLoop (dst src : Ptr) (i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let mid ← loadU64 src (i * 8)
    SolanaM.require (mid > 0) PErr.invalidParams
    storeU64 dst (i * 8) mid
    copyPvMarketsLoop dst src (i + 1) count
  else
    return ()
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

def checkPvMarketAllowedLoop (vData : Ptr) (mid i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    if (← loadU64 vData (PvOff.allowedMarkets + i * 8)) == mid then
      return ()
    else
      checkPvMarketAllowedLoop vData mid (i + 1) count
  else
    SolanaM.fail VErr.marketNotAllowed
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

def checkSubsetMarketsLoop (vData mcMarketsPtr : Ptr) (vCount i mcCount : UInt64) : SolanaM Unit := do
  if h : i < mcCount then
    let mid ← loadU64 mcMarketsPtr (i * 8)
    checkPvMarketAllowedLoop vData mid 0 vCount
    checkSubsetMarketsLoop vData mcMarketsPtr vCount (i + 1) mcCount
  else
    return ()
termination_by (mcCount.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < mcCount.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := mcCount.toNat_lt; omega)]
  omega

/-- Raw basis of the active leg with `marketId == mid` in portfolio data `pData` (`0` when no such leg). -/
def pvLegRawByMid (pData mid idx : UInt64) : SolanaM UInt64 := do
  if h : idx < MAX_LEGS then
    let lp := pData + PflOff.headerSize + idx * PflOff.legStride
    if (← loadU8 lp LegOff.active) != 0 && (← loadU64 lp LegOff.marketId) == mid then
      loadU64 lp LegOff.rawBasis
    else pvLegRawByMid pData mid (idx + 1)
  else
    return 0
termination_by (MAX_LEGS.toNat - idx.toNat)
decreasing_by
  have hlt : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := MAX_LEGS.toNat_lt; omega)]
  omega

/-- Takeover live-spot guard: same-slot market mark, then the `ammCtx`-pinned oracle feed must be within
    `markP * liqFeeBps / 2` of `markP`. Returns the worst-case gap `|feedP - markP| + confPad`. -/
@[noinline] def pvTakeoverSpotGap (ammData mData : Ptr) (feedAcc : AccountView) (mid : UInt64) :
    SolanaM UInt64 := do
  let (curSlot, curTs) ← OracleAdapter.getClockSlotAndTs
  SolanaM.require ((← loadU64 mData MktOff.lastOracleSlot) == curSlot) PErr.oracleStale
  let nAllowed := (← loadU8 ammData OracleAmmMatcher.AmmOff.allowedCount).toUInt64
  SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS) VErr.marketNotAllowed
  let mSlot ← OracleAmmMatcher.findAmmMarketSlotLoop ammData mid 0 nAllowed
  SolanaM.require (mSlot < nAllowed) VErr.marketNotAllowed
  let sPtr := ammData + OracleAmmMatcher.AmmOff.slotsBase + mSlot * OracleAmmMatcher.AmmOff.slotStride
  let feedType   ← loadU8  sPtr OracleAmmMatcher.AmmSlotOff.feedType
  let flags      ← loadU8  sPtr OracleAmmMatcher.AmmSlotOff.flags
  let maxFeedAge ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxFeedAge
  let maxConfBps ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxConfBps
  SolanaM.require (feedType != OracleAdapter.FEED_CUSTOM) VErr.matcherNotAllowed
  let (feedP, feedC) ← OracleAdapter.parseOracleFeed feedAcc
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedAccount)
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedOwner)
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedId)
    feedType ((flags &&& 1) != 0) false maxFeedAge curSlot curTs
  let maxC ← mulDiv64 feedP maxConfBps BPS_DEN
  SolanaM.require (feedC <= maxC) OracleAdapter.OErr.feedWideConf
  let markP     ← loadU64 mData MktOff.markPrice
  let liqFeeBps ← loadU64 mData MktOff.liqFeeBps
  let gap       := if feedP >= markP then feedP - markP else markP - feedP
  let maxGap    ← mulDiv64 markP (liqFeeBps >>> 1) BPS_DEN
  -- Issue #56 #3b: fold the feed confidence shield (`feedC * confMultBps / BPS_DEN`) into the worst-case gap.
  let confMult  ← loadU64 ammData OracleAmmMatcher.AmmOff.confMultBps
  let confPad   ← if feedC > 0 && confMult > 0 then mulDiv64Ceil feedC confMult BPS_DEN else pure 0
  let worstGap  ← checkedAdd64 gap confPad
  SolanaM.require (worstGap <= maxGap) VErr.spotDiverged
  return worstGap

/-- Takeover EV+ gate: the REALIZED fee must cover `ceil(takenQty * gap / POS_SCALE)`. -/
def pvTakeoverFeeCovers (takenQty gap realized : UInt64) : SolanaM Unit := do
  SolanaM.require (realized >= (← mulDiv64Ceil takenQty gap POS_SCALE)) VErr.takeoverFeeShort

/-- Post-CPI takeover settlement check (Grok R22). Core Op 12 pays `min(maxFee, victim.availCap)` into
    `feeTok`, so this reads the REALIZED fee balance delta (`postFee - preFee`, which must not shrink) and the
    victim's raw close `takenQty = preRaw - postRaw`, then requires `realized >= ceil(takenQty * gap / POS_SCALE)`.
    Returns `postFee`. -/
@[noinline] def pvCheckTakeoverFee (feeTok : AccountView) (victimData : Ptr)
    (mid gap preFee preRaw : UInt64) : SolanaM UInt64 := do
  let postFee ← loadU64 (AccountView.dataPtr feeTok) 64
  let postRaw ← pvLegRawByMid victimData mid 0
  SolanaM.require (postFee >= preFee && preRaw >= postRaw) VErr.takeoverFeeShort
  pvTakeoverFeeCovers (preRaw - postRaw) gap (postFee - preFee)
  return postFee

/-- Check that a 32-byte Pubkey at `p` is all zero bytes (e.g., burned `OracleAmmMatcher` owner). -/
def pvPubkeyIsZero (p : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 p 0
  let w1 ← loadU64 p 8
  let w2 ← loadU64 p 16
  let w3 ← loadU64 p 24
  return (w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0)

/-- Verify that NONE of the `mcCount` slots in a `1,792 B` `OracleAmmCtx` use `FEED_CUSTOM (0)`!
    Blocks a compromised strategist from binding a fake strategist-controlled custom price feed
    to a whitelisted market (`AmmOff.slotsBase = 384`, `slotStride = 184`, `feedType @ +0`). -/
def checkAmmNoCustomFeedLoop (mcData : Ptr) (i mcCount : UInt64) : SolanaM Unit := do
  if h : i < mcCount then
    let sPtr := mcData + OracleAmmMatcher.AmmOff.slotsBase + i * OracleAmmMatcher.AmmOff.slotStride
    let ft ← loadU8 sPtr OracleAmmMatcher.AmmSlotOff.feedType
    let mcConf ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxConfBps
    let mcAge ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxFeedAge
    -- F8: canonical `OracleAmmMatcher` caps `maxFeedAge` at `1..=300`.
    SolanaM.require (ft != OracleAdapter.FEED_CUSTOM && mcConf <= 500 && mcAge >= 1 && mcAge <= 300) VErr.matcherNotAllowed
    checkAmmNoCustomFeedLoop mcData (i + 1) mcCount
  else
    return ()
termination_by (mcCount.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < mcCount.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := mcCount.toNat_lt; omega)]
  omega

def writePvPdaSeeds (sbuf : Ptr) (vaultKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_PV_AUTH
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 vaultKeyPtr; storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

def getClockSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) rc
  loadU64 buf 0

/-- Check non-duplicate account marker before reading/mutating a vault account. -/

def requireNonDup (acc : AccountView) : SolanaM Unit := do
  SolanaM.require ((← rawLoadU8 acc) == ABI.nonDupMarker) PErr.aliasedAccounts

/-- Post-ADL 5-move keeper rounding cushion matching `Core.Kernels.adlDustMargin` bit-for-bit. -/
@[inline] def pvAdlDustMargin (eff oi raw : UInt64) : UInt64 :=
  if raw == 0 || oi >= raw || eff == 0 then 0
  else (eff - 1) / 2_000_000 + 1

/-- Exact margin requirement helper matching core `computeMarginWithAdlFloor` (for live ADL/margin verification). -/
def pvComputeMarginWithAdlFloor (effQty oi raw markPrice bps floor : UInt64) : SolanaM UInt64 := do
  if effQty == 0 then return 0
  let r0 ← mulDiv64Ceil (← mulDiv64Ceil effQty markPrice POS_SCALE) bps BPS_DEN
  let r  ← checkedAdd64 r0 (pvAdlDustMargin effQty oi raw)
  return if r < floor then floor else r

/-- Exact margin requirement helper matching core `computeMarginWithFloor`. -/
def pvComputeMarginWithFloor (effQty markPrice bps floor : UInt64) : SolanaM UInt64 := do
  if effQty == 0 then return 0
  let r ← mulDiv64Ceil (← mulDiv64Ceil effQty markPrice POS_SCALE) bps BPS_DEN
  return if r < floor then floor else r

/-- Live-mark freshness mode for `verifyLegMarketEntryKLoop`:
    - `0` = lax (`WithdrawVault`): `lastOrac != curSlot || postOracle == 1`
    - `1` = strict (`DepositVault`): `lastOrac == curSlot` AND `postOracle == 1`
    - `2` = active-only strict (`RequestWithdrawVault`):
      strict when `mkt.status == STATUS_ACTIVE`, lax otherwise -/
def verifyLegMarketEntryKLoop
    (mktCur lp percProgKeyPtr curSlot rem : UInt64)
    (liveMarkMode : UInt8 := 0) : SolanaM Unit := do
  if h : rem > 0 then
    requireNonDup mktCur
    if (← pubkeyEq (AccountView.keyPtr mktCur) (lp + LegOff.market)) then
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr mktCur) percProgKeyPtr) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen mktCur) == MktOff.size) Err.invalidAccountData
      let mData := AccountView.dataPtr mktCur
      SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
      let side ← loadU8 lp LegOff.side
      let kSide ← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
      SolanaM.require ((← loadU64 lp LegOff.entryK) == kSide) PErr.stalePortfolioLeg
      let lastOrac ← loadU64 mData MktOff.lastOracleSlot
      let mktStatus ← loadU8 mData MktOff.status
      let needStrict :=
        liveMarkMode == 1 ||
        (liveMarkMode == 2 && mktStatus == STATUS_ACTIVE)
      if needStrict then do
        SolanaM.require (lastOrac == curSlot) PErr.oracleStale
        SolanaM.require ((← loadU8 lp LegOff.postOracle) == 1)
          PErr.stalePortfolioLeg
      else
        SolanaM.require
          (lastOrac != curSlot || (← loadU8 lp LegOff.postOracle) == 1)
          PErr.stalePortfolioLeg
      let rawB    ← loadU64 lp LegOff.rawBasis
      let oiSide  ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
      let rawSide ← loadU64 mData (if side == SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)
      let markP   ← loadU64 mData MktOff.markPrice
      let mmBps   ← loadU64 mData MktOff.mmBps
      let minMm   ← loadU64 mData MktOff.minMm
      let effRaw  ←
        if rawSide == 0 then pure 0
        else if oiSide >= rawSide then pure rawB
        else mulDiv64Ceil rawB oiSide rawSide
      let expMm0  ← pvComputeMarginWithAdlFloor effRaw oiSide rawSide markP mmBps minMm
      let expMm   := if rawB > 0 && expMm0 < minMm then minMm else expMm0
      SolanaM.require ((← loadU64 lp LegOff.cachedMm) == expMm) PErr.stalePortfolioLeg
      return ()
    else
      let nxt ← AccountView.nextCursor mktCur
      verifyLegMarketEntryKLoop nxt lp percProgKeyPtr curSlot (rem - 1) liveMarkMode
  else
    SolanaM.fail PErr.stalePortfolioLeg
termination_by rem.toNat
decreasing_by
  have hpos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

/-- Scan all `MAX_LEGS = 8` slots of `vaultPfl`: require every active open leg to be refreshed
    in `curSlot`, non-bankrupt, exact `entryK == mkt.kSide`, post-oracle, AND live ADL/margin
    coherent (zero stale-NAV / same-slot sandwich!), and sum unclaimed `posPnl`.
    `mCtx` holds `[mktStart, percProgKeyPtr, nMkts]`.
    `liveMarkMode`: 0 = lax, 1 = strict, 2 = active-market-only strict. -/
def scanPvPflPosPnlLoop
    (fData mCtx : Ptr) (curSlot idx acc : UInt64)
    (liveMarkMode : UInt8 := 0) : SolanaM UInt64 := do
  if h : idx < MAX_LEGS then
    let lp := fData + PflOff.headerSize + idx * PflOff.legStride
    let act ← loadU8 lp LegOff.active
    if act != 0 then
      let side ← loadU8 lp LegOff.side
      if side != SIDE_FLAT then
        SolanaM.require ((← loadU64 lp LegOff.lastRefreshSlot) == curSlot) PErr.stalePortfolioLeg
        SolanaM.require ((← loadU8 lp LegOff.bankruptMark) == 0) PErr.insufficientMargin
        let mktStart ← loadU64 mCtx 0
        let percKey  ← loadU64 mCtx 8
        let nMkts    ← loadU64 mCtx 16
        verifyLegMarketEntryKLoop mktStart lp percKey curSlot nMkts liveMarkMode
      let p ← loadU64 lp LegOff.posPnl
      let acc' ← checkedAdd64 acc p
      scanPvPflPosPnlLoop fData mCtx curSlot (idx + 1) acc' liveMarkMode
    else
      scanPvPflPosPnlLoop fData mCtx curSlot (idx + 1) acc liveMarkMode
  else
    return acc
termination_by (MAX_LEGS.toNat - idx.toNat)
decreasing_by
  all_goals
    have hlt : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp h
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Validate `vaultPfl` matches `vault` and return
    `(totalCap = freeCap + totalLockedMm, navDep = totalCap + Σ posPnl)`.
    `liveMarkMode`: 0 = lax, 1 = strict, 2 = active-market-only strict. -/
def loadFreshPvNav
    (vData : Ptr) (vaultPfl percProg : AccountView) (mCtx : Ptr)
    (curSlot : UInt64) (liveMarkMode : UInt8 := 0) :
    SolanaM (UInt64 × UInt64) := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl) (vData + PvOff.vaultPortfolio)) VErr.pflMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr vaultPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  let posPnlSum ← scanPvPflPosPnlLoop fData mCtx curSlot 0 0 liveMarkMode
  let freeCap   ← loadU64 fData PflOff.capital
  let lockedMm  ← loadU64 fData PflOff.totalLockedMm
  let totCap    ← checkedAdd64 freeCap lockedMm
  let navDep    ← checkedAdd64 totCap posPnlSum
  return (totCap, navDep)

/-- Skip `rem` account cursors forward from `cur` (variable-size aware via `nextCursor`). -/
def pvSkipAccounts (cur rem : UInt64) : SolanaM UInt64 := do
  if h : rem > 0 then
    let nxt ← AccountView.nextCursor cur
    pvSkipAccounts nxt (rem - 1)
  else
    return cur
termination_by rem.toNat
decreasing_by
  have hpos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

/-- `DepositVault` trailing-market count. Flat vault (`vaultPfl.totalIm == 0`): `n - 10` markets, no extras.
    Open vault: `n = 11 + 2k` (`k >= 1` markets, then `ammCtx`, then `k` live feeds) and returns `k`. -/
@[noinline] def pvDepositMktCount (vData : Ptr) (vaultPfl : AccountView) (n : UInt64) : SolanaM UInt64 := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl) (vData + PvOff.vaultPortfolio)) VErr.pflMismatch
  SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
  let preIm ← loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalIm
  if preIm == 0 then
    return n - 10
  else
    SolanaM.require (n >= 13 && ((n - 11) &&& 1) == 0) Err.notEnoughAccountKeys
    return (n - 11) >>> 1

/-- One `(market, feed)` pair of the deposit live-spot alignment: same-slot crank and the `ammCtx`-pinned
    feed accepted within `maxConfBps` with `feedP == markP` exactly (zero mid-ramp catch-up lag). -/
@[noinline] def pvDepositPairAligned (vData ammData : Ptr) (percProg mkt feed : AccountView)
    (curSlot curTs : UInt64) (isWithdraw : Bool := false) : SolanaM Unit := do
  requireNonDup mkt
  if !isWithdraw then requireNonDup feed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (vData + PvOff.dex)) PErr.dexMismatch
  if isWithdraw then
    let status ← loadU8 mData MktOff.status
    if status == STATUS_WINDDOWN || status == STATUS_RESOLVED then return ()
    SolanaM.require (status == STATUS_ACTIVE) PErr.invalidStatus
    requireNonDup feed
  else
    SolanaM.require ((← loadU64 mData MktOff.lastOracleSlot) == curSlot) PErr.oracleStale
  let mid ← loadU64 mData MktOff.marketId
  let nAllowed := (← loadU8 ammData OracleAmmMatcher.AmmOff.allowedCount).toUInt64
  SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS) VErr.marketNotAllowed
  let mSlot ← OracleAmmMatcher.findAmmMarketSlotLoop ammData mid 0 nAllowed
  SolanaM.require (mSlot < nAllowed) VErr.marketNotAllowed
  let sPtr := ammData + OracleAmmMatcher.AmmOff.slotsBase + mSlot * OracleAmmMatcher.AmmOff.slotStride
  let feedType   ← loadU8  sPtr OracleAmmMatcher.AmmSlotOff.feedType
  let flags      ← loadU8  sPtr OracleAmmMatcher.AmmSlotOff.flags
  let maxFeedAge ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxFeedAge
  let maxConfBps ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxConfBps
  SolanaM.require (feedType != OracleAdapter.FEED_CUSTOM) VErr.matcherNotAllowed
  let (feedP, feedC) ← OracleAdapter.parseOracleFeed feed
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedAccount)
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedOwner)
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedId)
    feedType ((flags &&& 1) != 0) false maxFeedAge curSlot curTs
  let maxC ← mulDiv64 feedP maxConfBps BPS_DEN
  SolanaM.require (feedC <= maxC) OracleAdapter.OErr.feedWideConf
  SolanaM.require ((← loadU64 mData MktOff.markPrice) == feedP) VErr.spotDiverged

/-- Walk the `k` `(market, feed)` pairs of an open-vault deposit. -/
def pvDepositPairsLoop (vData ammData : Ptr) (percProg : AccountView)
    (mc fc rem curSlot curTs : UInt64) (isWithdraw : Bool := false) :
    SolanaM Unit := do
  if h : rem > 0 then
    pvDepositPairAligned vData ammData percProg mc fc curSlot curTs isWithdraw
    let mn ← AccountView.nextCursor mc
    let fn ← AccountView.nextCursor fc
    pvDepositPairsLoop vData ammData percProg mn fn (rem - 1) curSlot curTs isWithdraw
  else
    return ()
termination_by rem.toNat
decreasing_by
  have hpos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
  omega

/-- Live-spot alignment of an open-vault deposit (#95-C). No-op when `vaultPfl.totalIm == 0`. Otherwise `ammCtx`
    follows the `k` markets (`mCtx = [mktStart, percKey, k]`) and is bound to `vaultPfl.matcherCtx`, and each market
    must match its live feed exactly. -/
@[noinline] def pvCheckDepositSpotAligned (vData : Ptr) (vaultPfl percProg : AccountView)
    (mCtx : Ptr) (isWithdraw : Bool := false) : SolanaM Unit := do
  if (← loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalIm) != 0 then
    let fData := AccountView.dataPtr vaultPfl
    let mktStart ← loadU64 mCtx 0
    let nMkts ← loadU64 mCtx 16
    let ammCtx ← pvSkipAccounts mktStart nMkts
    requireNonDup ammCtx
    SolanaM.require (← pubkeyEq (AccountView.keyPtr ammCtx) (fData + PflOff.matcherCtx)) VErr.matcherNotAllowed
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr ammCtx) (vData + PvOff.allowedMatcherProg))
      VErr.matcherNotAllowed
    SolanaM.require ((← AccountView.dataLen ammCtx) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
    let ammData := AccountView.dataPtr ammCtx
    SolanaM.require ((← loadU32 ammData 0) == MAGIC_MRET) VErr.matcherNotAllowed
    let feedStart ← AccountView.nextCursor ammCtx
    let (curSlot, curTs) ← OracleAdapter.getClockSlotAndTs
    pvDepositPairsLoop vData ammData percProg mktStart feedStart nMkts curSlot curTs isWithdraw

/-- Accrue the time-weighted ACTIVE share-slot counter of a receipt up to `curSlot`:
    `cumShareSlots += (shares - pendingWithdrawShares) * (curSlot - lastAccrualSlot)` (saturating),
    so queued shares earn ZERO reward slots once an exit was requested! -/
@[noinline] def accruePvReceipt (rData : Ptr) (curSlot : UInt64) : SolanaM Unit := do
  let shares   ← loadU64 rData PvRecOff.shares
  let pending  ← loadU64 rData PvRecOff.pendingWithdrawShares
  let lastSlot ← loadU64 rData PvRecOff.lastAccrualSlot
  let cum      ← loadU64 rData PvRecOff.cumShareSlots
  let active := if shares >= pending then shares - pending else 0
  let dt     := if curSlot > lastSlot then curSlot - lastSlot else 0
  (LeanSVM.Writes.put PvRecOff.cumShareSlots (satAdd64 cum (satMul64 active dt)) <|
    LeanSVM.Writes.put PvRecOff.lastAccrualSlot curSlot .nil).emit rData (pure ())

/-- Queued-withdrawal gate: requires a pending request, `burnSh <= pending`, `curSlot >= unlock`, and
    returns `min(livePayout, floor(burnSh * exitCapPayout / pending))` (upside capped at request time;
    downside losses still flow through `livePayout`). -/
@[noinline] def pvExitCapLimit (rData : Ptr) (burnSh livePayout curSlot : UInt64) : SolanaM UInt64 := do
  let pendingSh ← loadU64 rData PvRecOff.pendingWithdrawShares
  let unlockSlot ← loadU64 rData PvRecOff.withdrawUnlockSlot
  SolanaM.require (pendingSh > 0) VErr.withdrawNotRequested
  SolanaM.require (burnSh <= pendingSh) VErr.withdrawExceedsRequest
  SolanaM.require (curSlot >= unlockSlot) VErr.withdrawTimerActive
  let exitCap ← loadU64 rData PvRecOff.exitCapPayout
  let capLimit ← mulDiv64 burnSh exitCap pendingSh
  return (if livePayout <= capLimit then livePayout else capLimit)

/-- Receipt/vault bookkeeping of a deposit: accrues existing receipts, keeps the SMALLEST size held
    (`minShares` never grows on top-ups; a fresh/empty receipt starts at its minted size), stamps the
    LATEST `startSlot` on EVERY deposit, and adds to the saturating `totalDeposited` counter. -/
@[noinline] def pvApplyDepositReceipt (rData vData : Ptr) (existing : Bool)
    (curSlot amount mintSh newTotSh : UInt64) : SolanaM Unit := do
  if existing then accruePvReceipt rData curSlot
  let oldRecSh ← loadU64 rData PvRecOff.shares
  let oldMin   ← loadU64 rData PvRecOff.minShares
  let newRecSh ← checkedAdd64 oldRecSh mintSh
  let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
  storeU64 vData PvOff.totalShares newTotSh
  storeU64 rData PvRecOff.shares newRecSh
  storeU64 rData PvRecOff.lastDepositSlot curSlot
  storeU64 rData PvRecOff.startSlot curSlot
  storeU64 rData PvRecOff.lastAccrualSlot curSlot
  storeU64 rData PvRecOff.minShares newMin
  let oldDep ← loadU64 vData PvOff.totalDeposited
  storeU64 vData PvOff.totalDeposited (satAdd64 oldDep amount)

/-- Withdrawal payout: `livePayout` when `delay == 0`, else the queued-withdrawal gate/cap of `pvExitCapLimit`. -/
@[noinline] def pvQueuedPayout (rData : Ptr) (delay burnSh livePayout curSlot : UInt64) : SolanaM UInt64 :=
  if delay > 0 then pvExitCapLimit rData burnSh livePayout curSlot else pure livePayout

/-- Consume `burnSh` of the queued request after a partial withdrawal; clears the queue when drained. -/
@[noinline] def pvCommitExitQueue (rData : Ptr) (burnSh : UInt64) : SolanaM Unit := do
  let pendingSh ← loadU64 rData PvRecOff.pendingWithdrawShares
  if pendingSh > 0 then
    if burnSh >= pendingSh then
      storeU64 rData PvRecOff.pendingWithdrawShares 0
      storeU64 rData PvRecOff.withdrawRequestSlot 0
      storeU64 rData PvRecOff.withdrawUnlockSlot 0
      storeU64 rData PvRecOff.exitCapPayout 0
    else
      let exitCap ← loadU64 rData PvRecOff.exitCapPayout
      let used ← mulDiv64 burnSh exitCap pendingSh
      storeU64 rData PvRecOff.pendingWithdrawShares (pendingSh - burnSh)
      storeU64 rData PvRecOff.exitCapPayout (exitCap - used)

/-- Receipt bookkeeping of a withdrawal that leaves `remSh` shares: auto-closes an emptied receipt
    (rent refund), otherwise stores `remSh`, shrinks `minShares` to the smallest size held, and consumes
    the queued request. -/
@[noinline] def pvApplyWithdrawReceipt (receipt owner : AccountView) (remSh burnSh : UInt64) : SolanaM Unit := do
  let rData := AccountView.dataPtr receipt
  if remSh == 0 then
    zeroWords rData 0 (PvRecOff.size >>> 3)
    storeU32 rData PvRecOff.magic MAGIC_CLOSED
    let recLam ← AccountView.lamports receipt
    let ownLam ← AccountView.lamports owner
    AccountView.setLamports owner (← checkedAdd64 ownLam recLam)
    AccountView.setLamports receipt 0
  else
    let oldMin ← loadU64 rData PvRecOff.minShares
    storeU64 rData PvRecOff.shares remSh
    storeU64 rData PvRecOff.minShares (if oldMin <= remSh then oldMin else remSh)
    pvCommitExitQueue rData burnSh

@[noinline] def cpiInitPvPortfolio (percProg dex vaultPfl vaultAuthPda : AccountView)
    (vaultKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.initPortfolio
  writeMeta metas        dex          1 0
  writeMeta (metas + 16) vaultPfl     1 0
  writeMeta (metas + 32) vaultAuthPda 0 1
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  vaultPfl
  writeAccountInfo (infos + 112) vaultAuthPda
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writePvPdaSeeds sbuf vaultKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Append up to `nTrail ≤ 16` trailing non-dup read-only accounts (`Market`s) to CPI `metas`/`infos`. -/
def appendTrailReadonlyLoop (cur : AccountView) (metas infos : Ptr) (i nTrail : UInt64) : SolanaM Unit := do
  if _h : i < 16 then
    if i < nTrail then
      requireNonDup cur
      writeMeta (metas + i * 16) cur 0 0
      writeAccountInfo (infos + i * 56) cur
      if i + 1 < nTrail then
        let next ← AccountView.nextCursor cur
        appendTrailReadonlyLoop next metas infos (i + 1) nTrail
termination_by (16 - i.toNat)
decreasing_by
  have hlt : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Unified 7-account (+ optional up to 8 trailing read-only `Market`s for `WithdrawCollateral`)
    CPI into `percolator::DepositCollateral` (op=6) or `WithdrawCollateral` (op=7).
    `usePdaSigner = 1` signs with PDA `["pvlt", vault, bump]`; `0` forwards depositor's top-level signature. -/
@[noinline] def cpiVaultTransfer7 (percProg : AccountView) (accs7 : Ptr) (op : UInt8) (amount : UInt64)
    (vaultKeyPtr : Ptr) (bump : UInt8) (usePdaSigner : UInt8)
    (trailStart : AccountView := 0) (nTrail : UInt64 := 0) : SolanaM Unit := do
  SolanaM.require (nTrail <= MAX_LEGS) PErr.invalidParams
  let dex      ← loadU64 accs7 0
  let vaultPfl ← loadU64 accs7 8
  let owner    ← loadU64 accs7 16
  let tokAcc   ← loadU64 accs7 24
  let mint     ← loadU64 accs7 32
  let dexVault ← loadU64 accs7 40
  let tokProg  ← loadU64 accs7 48
  let buf ← stackAlloc 1208
  let metas := buf + 40
  let infos := buf + 280
  let data  := buf + 1120
  let sbuf  := buf + 1136
  storeU8  data 0 op
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) vaultPfl 1 0
  writeMeta (metas + 32) owner    0 1
  writeMeta (metas + 48) tokAcc   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  vaultPfl
  writeAccountInfo (infos + 112) owner
  writeAccountInfo (infos + 168) tokAcc
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  if nTrail > 0 then
    appendTrailReadonlyLoop trailStart (metas + 112) (infos + 392) 0 nTrail
  let nAccs := 7 + nTrail
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data 9
  let rc ← if usePdaSigner != 0 then do
      let signersArr ← writePvPdaSeeds sbuf vaultKeyPtr bump
      sysInvokeSignedC buf infos nAccs signersArr 1
    else
      sysInvokeSignedC buf infos nAccs 0 0
  SolanaM.require (rc == 0) rc

@[noinline] def cpiTakeoverLiquidateSigned (percProg : AccountView) (accs9 : Ptr) (reqQty : UInt64)
    (vaultKeyPtr : Ptr) (bump : UInt8)
    (trailStart : AccountView := 0) (nTrail : UInt64 := 0) : SolanaM Unit := do
  SolanaM.require (nTrail <= 16) PErr.invalidParams
  let dex          ← loadU64 accs9 0
  let mkt          ← loadU64 accs9 8
  let victimPfl    ← loadU64 accs9 16
  let vaultFeeTok  ← loadU64 accs9 24
  let mint         ← loadU64 accs9 32
  let dexVault     ← loadU64 accs9 40
  let tokProg      ← loadU64 accs9 48
  let vaultPfl     ← loadU64 accs9 56
  let vaultAuthPda ← loadU64 accs9 64
  let buf ← stackAlloc 1928
  let metas := buf + 40
  let infos := buf + 440
  let data  := buf + 1840
  let sbuf  := buf + 1856
  storeU8  data 0 IxOp.liquidate
  storeU8  data 1 1 -- mode = 1 (Zero-ADL Percolator Vault Takeover!)
  storeU64 data 2 reqQty
  writeMeta metas         dex          1 0
  writeMeta (metas + 16)  mkt          1 0
  writeMeta (metas + 32)  victimPfl    1 0
  writeMeta (metas + 48)  vaultFeeTok  1 0
  writeMeta (metas + 64)  mint         0 0
  writeMeta (metas + 80)  dexVault     1 0
  writeMeta (metas + 96)  tokProg      0 0
  writeMeta (metas + 112) vaultPfl     1 0
  writeMeta (metas + 128) vaultAuthPda 0 1
  writeAccountInfo infos          dex
  writeAccountInfo (infos + 56)   mkt
  writeAccountInfo (infos + 112)  victimPfl
  writeAccountInfo (infos + 168)  vaultFeeTok
  writeAccountInfo (infos + 224)  mint
  writeAccountInfo (infos + 280)  dexVault
  writeAccountInfo (infos + 336)  tokProg
  writeAccountInfo (infos + 392)  vaultPfl
  writeAccountInfo (infos + 448)  vaultAuthPda
  if nTrail > 0 then
    appendTrailReadonlyLoop trailStart (metas + 144) (infos + 504) 0 nTrail
  let nAccs := 9 + nTrail
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data 10
  let signersArr ← writePvPdaSeeds sbuf vaultKeyPtr bump
  let rc ← sysInvokeSignedC buf infos nAccs signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### 5 Minimal Permissionless Percolator Liquidity Vault Instructions -/

/-- Op 0 (`InitVault`): Initialize a 100% ownerless, strategist-free (`320 B`)
    `PercolatorVault` with IMMUTABLE `(allowedMatcherProg, allowedMarkets)`
    and CPI `percolator::InitPortfolio` owned by off-curve `vaultAuthPda`.
    Requires `isSigner vault` (closes 2-tx mempool front-running hijack on `vault`!) AND
    `!(isSigner vaultAuthPda)` + `cpiInitPvPortfolio` (`invoke_signed` with `["pvlt", vault, pdaBump]`,
    enforcing exact off-curve PDA derivation via Agave runtime!).
    Accounts (8): `0. vault (W, S)`, `1. payer (unused)`, `2. dex (W)`, `3. vaultPfl (W)`,
    `4. vaultAuthPda`, `5. vaultFeeTok`, `6. percProg`, `7. allowedMatcherProg`. -/
def handleInitVault (input : Ptr) : SolanaM Unit := do
  let (vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId) ← parseStrict8 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 36) Err.invalidInstructionData
  let slot (i : InitPos) := match i with
    | .vault => vault
    | .dex => dex
    | .vaultAuthPda => vaultAuthPda
    | .vaultFeeTok => vaultFeeTok
    | .percProg => percProg
    | .allowedMatcherProg => allowedMatcherProg
  initVaultQuery.run (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)

  let pdaBump     ← loadU8  ix.ptr 1
  let nAllowed8   ← loadU8  ix.ptr 2
  let nAllowed    := nAllowed8.toUInt64
  let lockupSlots ← loadU64 ix.ptr 4
  let depositCap  ← loadU64 ix.ptr 12
  let minDeposit  ← loadU64 ix.ptr 20
  SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS && ix.len >= 28 + nAllowed * 8) PErr.invalidParams
  SolanaM.require (lockupSlots <= MAX_PV_LOCKUP && minDeposit >= MIN_FIRST_PV_DEPOSIT &&
    (depositCap == 0 || minDeposit <= depositCap)) PErr.invalidParams
  -- Optional trailing `withdrawDelaySlots:u64` after the market allowlist (absent = 0 = instant withdraw).
  let withdrawDelaySlots ← OracleAmmMatcher.ammOptIxU64 ix (28 + nAllowed * 8 + 8) (28 + nAllowed * 8)
  SolanaM.require (withdrawDelaySlots <= MAX_PV_WITHDRAW_DELAY) PErr.invalidParams

  -- Issue #13 Bug 1 + S6: forbid top-level signer EOA spoofing; `cpiInitPvPortfolio` (`invoke_signed`
  -- with `["pvlt", vault, pdaBump]`) enforces exact off-curve PDA derivation via Agave runtime!
  SolanaM.require (!(← AccountView.isSigner vaultAuthPda)) PErr.unauthorized

  -- Validate genuine `dex` owned by `percProg`, executable `allowedMatcherProg != percProg`,
  -- and canonical SPL Token `vaultFeeTok` (165B initialized, amount == 0, mint == dex.quoteMint, owner == vaultAuthPda, != dexVault)!
  SolanaM.require (← AccountView.isExecutable allowedMatcherProg) VErr.matcherNotAllowed
  initAccountsQuery.run (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)

  let vData := AccountView.dataPtr vault
  zeroWords vData 0 (PvOff.size >>> 3)
  storeU32 vData PvOff.magic MAGIC_PVAULT
  storeU8  vData PvOff.pdaBump pdaBump
  storeU8  vData PvOff.allowedCount nAllowed8
  pubkeyCopy (vData + PvOff.percProg)           (AccountView.keyPtr percProg)
  pubkeyCopy (vData + PvOff.dex)                (AccountView.keyPtr dex)
  pubkeyCopy (vData + PvOff.vaultPortfolio)     (AccountView.keyPtr vaultPfl)
  pubkeyCopy (vData + PvOff.vaultFeeTok)        (AccountView.keyPtr vaultFeeTok)
  pubkeyCopy (vData + PvOff.allowedMatcherProg) (AccountView.keyPtr allowedMatcherProg)
  storeU64 vData PvOff.lockupSlots lockupSlots
  storeU64 vData PvOff.depositCap  depositCap
  storeU64 vData PvOff.minDeposit  minDeposit
  storeU64 vData PvOff.withdrawDelaySlots withdrawDelaySlots
  copyPvMarketsLoop (vData + PvOff.allowedMarkets) (ix.ptr + 28) 0 nAllowed

  cpiInitPvPortfolio percProg dex vaultPfl vaultAuthPda (AccountView.keyPtr vault) pdaBump

/-- Op 1 (`SetVaultMatcher`): Strictly ONE-SHOT immutable binding (`vaultPfl.matcherCtx == 0`)
    of a verified `1,792 B` `OracleAmmMatcher` context onto `vaultPfl`, authorized by `isSigner vault`!
    - NEVER allows swapping (`vaultPfl.matcherCtx != 0` unconditionally fails `PErr.unauthorized`!).
    - NEVER allows revoking (`n < 6` fails!).
    - NEVER pauses deposits or withdrawals.
    - Rejects `272 B` mutable `PropAMM`, rejects `FEED_CUSTOM`, enforces safe spread/conf/util bounds!
    - Requires lamports in the context. No `OracleAmmMatcher` instruction (init, quote, request exit, cancel exit)
      closes a context, takes its lamports or changes its parameters, and only the owner program can take lamports,
      so a context with lamports stays the same account. If `OracleAmmMatcher` ever gets an instruction that closes
      a context or changes its parameters, this check is no longer enough.
    - The vault trusts the matcher program named at its creation. That program can be any program.
    Accounts (6): `0. vault (W, S)`, `1. payer (unused)`, `2. vaultPfl (W)`, `3. vaultAuthPda`,
    `4. percProg`, `5. matcherCtx`. -/
def handleSetVaultMatcher (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let payer        ← AccountView.nextCursor vault
  let vaultPfl     ← AccountView.nextCursor payer
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let percProg     ← AccountView.nextCursor vaultAuthPda
  let mc           ← AccountView.nextCursor percProg

  requireNonDup vault; requireNonDup payer; requireNonDup vaultPfl
  requireNonDup vaultAuthPda; requireNonDup percProg; requireNonDup mc
  let slot (i : SetMatcherPos) := match i with
    | .vault => vault
    | .vaultPfl => vaultPfl
    | .percProg => percProg
    | .mc => mc
  setMatcherQuery.run (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)
  let vData := AccountView.dataPtr vault
  let fData := AccountView.dataPtr vaultPfl
  SolanaM.require (← pvPubkeyIsZero (fData + PflOff.matcherCtx)) PErr.unauthorized
  setMatcherCtxQuery.run (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)
  let mcData := AccountView.dataPtr mc
  let mcCount := (← loadU8 mcData OracleAmmMatcher.AmmOff.allowedCount).toUInt64
  let vCount  := (← loadU8 vData PvOff.allowedCount).toUInt64
  SolanaM.require (mcCount >= 1 && mcCount <= MAX_LEGS && vCount >= 1 && vCount <= MAX_LEGS) VErr.marketNotAllowed
  checkSubsetMarketsLoop vData (mcData + OracleAmmMatcher.AmmOff.allowedMarkets) vCount 0 mcCount
  checkAmmNoCustomFeedLoop mcData 0 mcCount
  SolanaM.require ((← AccountView.lamports mc) != 0) Err.accountNotRentExempt
  let baseSp  ← loadU64 mcData OracleAmmMatcher.AmmOff.baseSpreadBps
  let confM   ← loadU64 mcData OracleAmmMatcher.AmmOff.confMultBps
  let maxUtil ← loadU64 mcData OracleAmmMatcher.AmmOff.maxUtilBps
  SolanaM.require (baseSp >= 1 && confM >= 10_000 && maxUtil >= 1 && maxUtil <= 20_000) VErr.matcherNotAllowed

  let bump ← loadU8 vData PvOff.pdaBump
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.setPortfolioMatcher
  writeMeta metas        vaultPfl     1 0
  writeMeta (metas + 16) vaultAuthPda 0 1
  writeMeta (metas + 32) mc           0 0
  writeAccountInfo infos         vaultPfl
  writeAccountInfo (infos + 56)  vaultAuthPda
  writeAccountInfo (infos + 112) mc
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writePvPdaSeeds sbuf (AccountView.keyPtr vault) bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Op 2 (`DepositVault`): Permissionless passive LP deposit minting pro-rata shares against
    fresh optimistic equity `navDeposit = capital + Σ posPnl` (locks any pre-existing direct
    donation behind dead shares on first deposit!).
    Accounts (10+): `0. vault (W)`, `1. receipt (W, S on first deposit)`, `2. depositor (S)`, `3. depositorTok (W)`,
    `4. dex (W)`, `5. vaultPfl (W)`, `6. mint`, `7. dexVault (W)`, `8. tokProg`, `9. percProg`,
    followed by trailing readonly `Market` accounts for open legs. Open vault (`totalIm > 0`, #95-C): `n = 11 + 2k`,
    i.e. `k` markets, then the bound `ammCtx`, then `k` matching live `Feed` accounts.
    Ix data (9B or 17B): `[2, amount:u64]` or `[2, amount:u64, minSharesOut:u64]`. -/
def handleDepositVault (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData
  let receipt      ← AccountView.nextCursor vault
  let depositor    ← AccountView.nextCursor receipt
  let depositorTok ← AccountView.nextCursor depositor
  let dex          ← AccountView.nextCursor depositorTok
  let vaultPfl     ← AccountView.nextCursor dex
  let mint         ← AccountView.nextCursor vaultPfl
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg

  requireNonDup vault; requireNonDup receipt; requireNonDup depositor; requireNonDup depositorTok
  requireNonDup dex; requireNonDup vaultPfl; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup percProg
  let slot (i : DepositPos) := match i with
    | .vault => vault
    | .receipt => receipt
    | .depositor => depositor
    | .dex => dex
    | .tokProg => tokProg
    | .percProg => percProg
  let amount ← depositQuery.run (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let rMagic ← loadU32 rData PvRecOff.magic
  if rMagic == 0 then
    SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
    zeroWords rData 0 (PvRecOff.size >>> 3)
    storeU32 rData PvRecOff.magic MAGIC_PVREC
    pubkeyCopy (rData + PvRecOff.vault) (AccountView.keyPtr vault)
    pubkeyCopy (rData + PvRecOff.owner) (AccountView.keyPtr depositor)
  else
    SolanaM.require (rMagic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr depositor)) PErr.ownerMismatch
    -- #367: a top-up would restart the lockup of a queued request, so the LP cancels it (Op 6) first.
    SolanaM.require ((← loadU64 rData PvRecOff.pendingWithdrawShares) == 0) VErr.withdrawAlreadyPending

  let minSharesOut ← OracleAmmMatcher.ammOptIxU64 ix 17 9
  let curSlot ← getClockSlot
  let nMkts ← pvDepositMktCount vData vaultPfl n
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let (totCap, navDep) ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot 1
  -- Issue #95-C: open-vault deposits must price at exact live spot (`markP == feedP`), never mid-ramp.
  pvCheckDepositSpotAligned vData vaultPfl percProg mCtx
  -- Issue #121 fix (0 ABI change): require symmetric realized NAV (`navDep == totCap`, i.e.,
  -- `Σ posPnl == 0`) on deposits! Prevents newcomers from paying face value for unsettled or
  -- ADL-haircutted `posPnl` that is excluded from withdrawal NAV (`totCap`), while preserving
  -- zero incumbent dilution (`pv_nav_no_dilution_arb` + `pv_deposit_symmetric_no_newcomer_loss`).
  -- On healthy markets, depositors prepend permissionless `RefreshLeg(loser) + RefreshLeg(vault)`
  -- so `posPnl` realizes 1:1 into `totCap`; withdrawals remain 100% open even when `posPnl > 0`.
  SolanaM.require (navDep == totCap) PErr.nonzeroState
  let depCap ← loadU64 vData PvOff.depositCap
  let postNav ← checkedAdd64 navDep amount
  if depCap > 0 then SolanaM.require (postNav <= depCap) VErr.capExceeded

  let totSh ← loadU64 vData PvOff.totalShares
  let (mintSh, newTotSh) ← if totSh == 0 then do
      let minDep ← loadU64 vData PvOff.minDeposit
      SolanaM.require (amount >= minDep && amount > DEAD_PV_SHARES) PErr.invalidParams
      let tot ← checkedAdd64 navDep amount
      pure (amount - DEAD_PV_SHARES, tot)
    else do
      SolanaM.require (navDep > 0) PErr.nonzeroState
      let m ← mulDiv64 amount totSh navDep
      SolanaM.require (m > 0) PErr.invalidParams
      let tot ← checkedAdd64 totSh m
      pure (m, tot)

  -- Optional slippage guard (BEFORE any further state writes or CPI): `mintSh >= minSharesOut`.
  SolanaM.require (mintSh >= minSharesOut) VErr.minSharesNotMet

  pvApplyDepositReceipt rData vData (rMagic != 0) curSlot amount mintSh newTotSh

  let accs7 ← stackAlloc 56
  storeU64 accs7 0  dex
  storeU64 accs7 8  vaultPfl
  storeU64 accs7 16 depositor
  storeU64 accs7 24 depositorTok
  storeU64 accs7 32 mint
  storeU64 accs7 40 dexVault
  storeU64 accs7 48 tokProg
  cpiVaultTransfer7 percProg accs7 IxOp.depositCollateral amount 0 0 0

/-- `WithdrawVault` exit gate on the vault Portfolio `fData`, run after the optional Core withdrawal.
    Issue #52 #2 (F14a): post-withdraw `totalIm <= (capital + totalLockedMm) / 5` whenever a position is open.
    Issue #59: a zero-payout dust burn does not lower equity, so it is exempt (`20%` exit vs `10%` entry band). -/
@[inline] def pvRequireExitGate (fData : Ptr) (payout : UInt64) : SolanaM Unit := do
  let postIm   ← loadU64 fData PflOff.totalIm
  let postEq   ← checkedAdd64 (← loadU64 fData PflOff.capital) (← loadU64 fData PflOff.totalLockedMm)
  SolanaM.require (payout == 0 || postIm == 0 || postIm <= postEq / 5) VErr.imCapExceeded

@[noinline] def pvCloseReceipt (receipt owner : AccountView) : SolanaM Unit := do
  let rData := AccountView.dataPtr receipt
  zeroWords rData 0 (PvRecOff.size >>> 3)
  storeU32 rData PvRecOff.magic MAGIC_CLOSED
  let recLam ← AccountView.lamports receipt
  let ownLam ← AccountView.lamports owner
  AccountView.setLamports owner (← checkedAdd64 ownLam recLam)
  AccountView.setLamports receipt 0

/-- Op 9: release `amount` shares from the armed snapshot if this receipt was queued before the arm. -/
@[noinline] def pvReleaseArmed (vData rData : Ptr) (amount : UInt64) : SolanaM Unit := do
  let epoch ← loadU64 vData PvOff.ammExitEpoch
  let word0 ← loadU64 rData PvRecOff.magic
  let armed ← loadU64 vData PvOff.armedPendingShares
  storeU64 vData PvOff.armedPendingShares (pvArmedAfter epoch (pvStampOf word0) armed amount)

/-- Op 7: start a new arm epoch and snapshot the shares queued before it. -/
@[noinline] def pvArmAmmExit (vData : Ptr) : SolanaM Unit := do
  let epoch ← loadU64 vData PvOff.ammExitEpoch
  let pend ← loadU64 vData PvOff.totalPendingShares
  storeU64 vData PvOff.ammExitEpoch (epoch + 1)
  storeU64 vData PvOff.armedPendingShares pend

@[inline] def withdrawAfter (n : UInt64) (a : WithdrawRead) (_slot : UInt64) (b : WithdrawPlan)
    (p : LeanSVM.Verify.Query.Cursor WithdrawPos) : SolanaM Unit := do
  if b.newRecSh == 0 then
    pvCloseReceipt (p.slot .receipt) (p.slot .owner)
  if b.payout > 0 then
    let nBox ← stackAlloc 8
    storeU64 nBox 0 (if a.preIm == 0 then n - 11 else (n - 12) >>> 1)
    let nMkts ← loadU64 nBox 0
    SolanaM.require (nMkts <= MAX_LEGS) PErr.invalidParams
    SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  (p.slot .dex)
    storeU64 accs7 8  (p.slot .vaultPfl)
    storeU64 accs7 16 (p.slot .vaultAuthPda)
    storeU64 accs7 24 (p.slot .destTok)
    storeU64 accs7 32 (p.slot .mint)
    storeU64 accs7 40 (p.slot .dexVault)
    storeU64 accs7 48 (p.slot .tokProg)
    if n > 11 && nMkts > 0 then
      let mktStart ← AccountView.nextCursor (p.slot .percProg)
      cpiVaultTransfer7 (p.slot .percProg) accs7 IxOp.withdrawCollateral b.payout
        (AccountView.keyPtr (p.slot .vault)) a.bump 1 mktStart nMkts
    else
      cpiVaultTransfer7 (p.slot .percProg) accs7 IxOp.withdrawCollateral b.payout
        (AccountView.keyPtr (p.slot .vault)) a.bump 1 0 0
  pvRequireExitGate (AccountView.dataPtr (p.slot .vaultPfl)) b.payout

@[inline] def withdrawAction (n : UInt64) :
    LeanSVM.Verify.Query.CpiUpdate2 WithdrawPos 9 WithdrawRead WithdrawPlan where
  first := .vault
  second := .receipt
  read := withdrawQuery
  compute := withdrawCompute
  fields₁ := withdrawVaultWrites
  fields₂ := withdrawReceiptWrites
  after := withdrawAfter n

@[inline] def withdrawClock (n : UInt64) (vault vaultPfl percProg : AccountView) : SolanaM UInt64 := do
  let curSlot ← getClockSlot
  let vData := AccountView.dataPtr vault
  let preIm ← loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalIm
  let nMkts ← pvDepositMktCount vData vaultPfl (n - 1)
  let mktStart ← if n > 11 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let loadedCount ← loadU64 mCtx 16
  SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
  let nMkts := if preIm == 0 then n - 11 else loadedCount
  SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
  let _ ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot
  pvCheckDepositSpotAligned vData vaultPfl percProg mCtx true
  pure curSlot

/-- Op 3 (`WithdrawVault`): permissionless (no pause field) pro-rata withdrawal against
    conservative realized `vaultPfl.capital`. Auto-closes `VaultReceipt` (`MAGIC_CLOSED` + rent
    refund to `owner`) when `receipt.shares` reaches 0!
    Exit gate (Issue #52 F14a / #59): a paying withdrawal must leave `postIm == 0 ∨ postIm <= postEq / 5`,
    while a zero-payout dust burn leaves equity unchanged and skips the gate.
    Accounts (11+): `0. vault (W)`, `1. receipt (W)`, `2. owner (W, S)`, `3. destTok (W)`,
    `4. dex (W)`, `5. vaultPfl (W)`, `6. vaultAuthPda`, `7. mint`, `8. dexVault (W)`,
    `9. tokProg`, `10. percProg`, followed by trailing readonly `Market` accounts for open legs.
    Ix data (9B): `[3, burnShares:u64]`. -/
def handleWithdrawVault (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11) Err.invalidInstructionData
  let receipt      ← AccountView.nextCursor vault
  let owner        ← AccountView.nextCursor receipt
  let destTok      ← AccountView.nextCursor owner
  let dex          ← AccountView.nextCursor destTok
  let vaultPfl     ← AccountView.nextCursor dex
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let mint         ← AccountView.nextCursor vaultAuthPda
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg
  requireNonDup vault
  requireNonDup receipt
  requireNonDup owner
  requireNonDup destTok
  requireNonDup dex
  requireNonDup vaultPfl
  requireNonDup vaultAuthPda
  requireNonDup mint
  requireNonDup dexVault
  requireNonDup tokProg
  requireNonDup percProg
  let slot (i : WithdrawPos) := match i with
    | .vault => vault
    | .receipt => receipt
    | .owner => owner
    | .destTok => destTok
    | .dex => dex
    | .vaultPfl => vaultPfl
    | .vaultAuthPda => vaultAuthPda
    | .mint => mint
    | .dexVault => dexVault
    | .tokProg => tokProg
    | .percProg => percProg
  (withdrawAction n).run (withdrawClock n vault vaultPfl percProg)
      (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)

/-- Op 4 (`VaultTakeoverLiquidate`): 100% permissionless, live-spot EV+-gated, `≤ 10%` IM-capped
    zero-ADL liquidation takeover (`percolator::Liquidate(mode=1)`) exclusively for reduce-only
    Liquidation Vaults (`ammCtx.paused == 1`)!
    - On AMM vaults (`ammCtx.paused == 0`), unconditionally FAILS (`amm_and_liq_vault_disjoint_risk` ON-CHAIN!).
    - Requires `mkt.lastOracleSlot == curSlot` AND `|feedP - markP| <= markP * (liqFeeBps / 2) / 10_000`
      using `ammCtx`'s cryptographically-pinned `OracleAdapter` feed metadata (zero lagging-mark dump!).
    - Routes 100% of keeper liquidation fees to `vaultFeeTok` and immediately auto-deposits them into `vaultPfl.capital`.
    - Enforces the post-takeover ENTRY cap `totalIm <= (capital + totalLockedMm) / 10`, strictly inside
      `WithdrawVault`'s `/ 5` exit gate (Issue #59: no takeover can leave the vault at the withdrawal gate).
    Accounts (13+): `0. vault`, `1. ammCtx (R)`, `2. dex (W)`, `3. mkt (W)`, `4. victimPfl (W)`,
    `5. vaultFeeTok (W)`, `6. mint`, `7. dexVault (W)`, `8. tokProg`, `9. vaultPfl (W)`,
    `10. vaultAuthPda`, `11. percProg`, `12. feedAcc (R)`, plus optional trailing readonly `Market` accounts.
    Ix data (9B): `[4, reqQty:u64]` (`0` = full takeover, `> 0` = partial). -/
def handleVaultTakeoverLiquidate (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 13 && ix.len >= 9) Err.invalidInstructionData
  let ammCtx       ← AccountView.nextCursor vault
  let dex          ← AccountView.nextCursor ammCtx
  let mkt          ← AccountView.nextCursor dex
  let victimPfl    ← AccountView.nextCursor mkt
  let vaultFeeTok  ← AccountView.nextCursor victimPfl
  let mint         ← AccountView.nextCursor vaultFeeTok
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let vaultPfl     ← AccountView.nextCursor tokProg
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let percProg     ← AccountView.nextCursor vaultAuthPda
  let feedAcc      ← AccountView.nextCursor percProg

  requireNonDup vault; requireNonDup ammCtx; requireNonDup dex; requireNonDup mkt; requireNonDup victimPfl
  requireNonDup vaultFeeTok; requireNonDup mint; requireNonDup dexVault
  requireNonDup tokProg; requireNonDup vaultPfl; requireNonDup vaultAuthPda
  requireNonDup percProg; requireNonDup feedAcc
  let slot (i : TakeoverPos) := match i with
    | .vault => vault
    | .ammCtx => ammCtx
    | .dex => dex
    | .mkt => mkt
    | .vaultFeeTok => vaultFeeTok
    | .tokProg => tokProg
    | .vaultPfl => vaultPfl
    | .percProg => percProg
  takeoverQuery.run (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)
  let vData := AccountView.dataPtr vault
  let fData := AccountView.dataPtr vaultPfl
  let ammData := AccountView.dataPtr ammCtx
  let mData := AccountView.dataPtr mkt
  let mid ← loadU64 mData MktOff.marketId
  let vCount := (← loadU8 vData PvOff.allowedCount).toUInt64
  checkPvMarketAllowedLoop vData mid 0 vCount

  -- Live-spot EV+ guard via `ammCtx`'s pinned `OracleAdapter` feed slot (same-slot mark + `gap <= maxGap`):
  let gap ← pvTakeoverSpotGap ammData mData feedAcc mid

  let reqQty ← loadU64 ix.ptr 1
  let bump   ← loadU8 vData PvOff.pdaBump
  let preFee ← loadU64 (AccountView.dataPtr vaultFeeTok) 64
  -- Grok R22: Core Op 12 pays `min(maxFee, victim.availCap)`, so measure the REALIZED fee and victim raw delta.
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr victimPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen victimPfl) == PflOff.size) Err.invalidAccountData
  let victimData := AccountView.dataPtr victimPfl
  let preRaw ← pvLegRawByMid victimData mid 0

  let accs9 ← stackAlloc 72
  storeU64 accs9 0  dex
  storeU64 accs9 8  mkt
  storeU64 accs9 16 victimPfl
  storeU64 accs9 24 vaultFeeTok
  storeU64 accs9 32 mint
  storeU64 accs9 40 dexVault
  storeU64 accs9 48 tokProg
  storeU64 accs9 56 vaultPfl
  storeU64 accs9 64 vaultAuthPda
  let nTrail := n - 13
  let trailStart ← if nTrail > 0 then AccountView.nextCursor feedAcc else pure 0
  cpiTakeoverLiquidateSigned percProg accs9 reqQty (AccountView.keyPtr vault) bump trailStart nTrail

  -- Immediately sweep 100% of keeper liquidation fee into `vaultPfl.capital` for vault depositors!
  let postFee ← pvCheckTakeoverFee vaultFeeTok victimData mid gap preFee preRaw
  if postFee > preFee then
    let gained := postFee - preFee
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  vaultPfl
    storeU64 accs7 16 vaultAuthPda
    storeU64 accs7 24 vaultFeeTok
    storeU64 accs7 32 mint
    storeU64 accs7 40 dexVault
    storeU64 accs7 48 tokProg
    cpiVaultTransfer7 percProg accs7 IxOp.depositCollateral gained (AccountView.keyPtr vault) bump 1

  -- Takeover counters (only when the caller passed `vault` writable; read-only callers keep working unchanged).
  if (← AccountView.isWritable vault) then
    let gained := if postFee > preFee then postFee - preFee else 0
    storeU64 vData PvOff.totalTakeoverCount (satAdd64 (← loadU64 vData PvOff.totalTakeoverCount) 1)
    storeU64 vData PvOff.totalTakeoverFees (satAdd64 (← loadU64 vData PvOff.totalTakeoverFees) gained)

  -- Post-takeover `≤ 10%` IM ENTRY cap (`totalIm <= equity / 10`, overflow-free, Issue #59 hysteresis band):
  let postCap  ← loadU64 fData PflOff.capital
  let postLock ← loadU64 fData PflOff.totalLockedMm
  let postIm   ← loadU64 fData PflOff.totalIm
  let postEq   ← checkedAdd64 postCap postLock
  SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded

@[inline] def requestClock (n : UInt64) (vault vaultPfl percProg : AccountView) : SolanaM UInt64 := do
  let curSlot ← getClockSlot
  let nMkts := n - 5
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let _ ← loadFreshPvNav (AccountView.dataPtr vault) vaultPfl percProg mCtx curSlot 2
  pure curSlot

/-- Op 5 (`RequestWithdrawVault`): queue `reqShares` for withdrawal after the vault's pre-set
    `withdrawDelaySlots`. Shares are NOT burned (the LP stays at risk), but stop earning reward slots,
    `withdrawRequestSlot` freezes the risk-reward window, and `exitCapPayout` snapshots realized equity.
    Bug #3: active-market legs require same-slot oracle (`liveMarkMode = 2`).
    Bug #5: adds `reqShares` to `vault.totalPendingShares`.
    Accounts (5+): `0. vault (W)`, `1. receipt (W)`, `2. owner (S)`, `3. vaultPfl (R)`, `4. percProg (R)`,
    followed by trailing readonly `Market` accounts for open legs. Ix data (`>= 9` B): `[5, reqShares:u64]`. -/
def handleRequestWithdrawVault (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.invalidInstructionData
  let receipt  ← AccountView.nextCursor vault
  let owner    ← AccountView.nextCursor receipt
  let vaultPfl ← AccountView.nextCursor owner
  let percProg ← AccountView.nextCursor vaultPfl
  requireNonDup vault
  requireNonDup receipt
  requireNonDup owner
  requireNonDup vaultPfl
  requireNonDup percProg
  let slot (i : RequestPos) := match i with
    | .vault => vault
    | .receipt => receipt
    | .owner => owner
    | .vaultPfl => vaultPfl
    | .percProg => percProg
  requestAction.run (requestClock n vault vaultPfl percProg)
      (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)

/-- Op 6 (`CancelWithdrawVault`): clear a queued withdrawal and reset the receipt's LATEST `startSlot`.
    Bug #5: subtracts receipt's `pendingWithdrawShares` from `vault.totalPendingShares`.
    Issue #378: a request queued before the current arm is rejected (`withdrawAlreadyPending`) while
    other armed shares remain (`pendingWithdrawShares < armedPendingShares`). Otherwise a large request
    could arm the exit and be withdrawn from the snapshot, leaving a dust request to hold Op 8 shut.
    Accounts (3): `0. vault (W)`, `1. receipt (W)`, `2. owner (S)`. Ix data (`>= 1` B): `[6]`. -/
def handleCancelWithdrawVault (input : Ptr) : SolanaM Unit := do
  let (vault, receipt, owner, ix, progId) ← parseStrict3 input PErr.aliasedAccounts
  let slot (i : CancelPos) := match i with
    | .vault => vault
    | .receipt => receipt
    | .owner => owner
  cancelAction.run getClockSlot (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)

@[noinline] def cpiVaultAmmExit (matcherProg ammCtx vaultPfl vaultAuthPda : AccountView)
    (vaultKeyPtr : Ptr) (bump : UInt8) (op : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 op
  writeMeta metas        ammCtx       1 0
  writeMeta (metas + 16) vaultPfl     0 0
  writeMeta (metas + 32) vaultAuthPda 0 1
  writeAccountInfo infos         ammCtx
  writeAccountInfo (infos + 56)  vaultPfl
  writeAccountInfo (infos + 112) vaultAuthPda
  writeInstruction buf (AccountView.keyPtr matcherProg) metas 3 data 1
  let signersArr ← writePvPdaSeeds sbuf vaultKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

@[inline] def runVaultAmmExit (q : LeanSVM.Verify.Query AmmExitPos 0 UInt8) (op : UInt8)
    (commit : Ptr → SolanaM Unit) (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.invalidInstructionData
  let vaultPfl     ← AccountView.nextCursor vault
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let matcherProg  ← AccountView.nextCursor vaultAuthPda
  let ammCtx       ← AccountView.nextCursor matcherProg
  requireNonDup vault
  requireNonDup vaultPfl
  requireNonDup vaultAuthPda
  requireNonDup matcherProg
  requireNonDup ammCtx
  let slot (i : AmmExitPos) := match i with
    | .vault => vault
    | .vaultPfl => vaultPfl
    | .vaultAuthPda => vaultAuthPda
    | .matcherProg => matcherProg
    | .ammCtx => ammCtx
  let bump ← q.run (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)
  commit (AccountView.dataPtr vault)
  cpiVaultAmmExit matcherProg ammCtx vaultPfl vaultAuthPda
    (AccountView.keyPtr vault) bump op

/-- Op 7 (`RequestVaultAmmExit`): permissionless trigger for the vault-owned LP AMM exit
    cooldown, gated on a genuine liquidity shortfall (pending withdrawal value exceeds free
    cash, or post-exit IM exceeds 20% of remaining equity). Validates all five accounts and
    requires `matcherProg == vault.allowedMatcherProg`, `ammCtx.key == vaultPfl.matcherCtx`,
    `ammCtx.owner == matcherProg`, `ammCtx` writable, and `vaultPfl` owned by `percProg` with correct magic.
    Issue #367: requires `armedPendingShares == 0`, then bumps `ammExitEpoch` and snapshots
    `armedPendingShares := totalPendingShares`, the requests Op 8 will wait for.
    Vault PDA signed CPI to `matcherProg` Op 3 (`RequestAmmExit`).
    Accounts (5): `0. vault (W)`, `1. vaultPfl (R)`, `2. vaultAuthPda`,
    `3. matcherProg`, `4. ammCtx (W)`. Ix data (`>= 1` B): `[7]`. -/
def handleRequestVaultAmmExit (input : Ptr) : SolanaM Unit :=
  runVaultAmmExit requestAmmExitQuery 3 pvArmAmmExit input

/-- Op 8 (`CancelVaultAmmExit`): permissionless cancel of vault-owned LP AMM exit,
    allowed ONLY when `armedPendingShares == 0`: every request queued before the current arm has been
    paid, cancelled by Op 6 as the whole remaining snapshot (Issue #378), or released by Op 10 (small and not
    due yet). No deposit + cancel + trade can happen while another of those owners is unpaid (Issue #189).
    Issue #367: a request made after the arm (including a cancel and re-request) carries the current
    `ammExitEpoch` and does not hold this gate. Op 2 rejects a deposit onto a queued receipt, so a
    top-up cannot move a queued request's lockup. A matured pre-arm request whose owner never returns
    is settled by any keeper with Op 9 (Issue #194).
    Validates accounts identically to Op 7 (matcher isolation, `vaultPfl` ownership).
    Vault PDA signed CPI to `matcherProg` Op 4 (`CancelAmmExit`).
    Accounts (5): `0. vault (R)`, `1. vaultPfl (R)`, `2. vaultAuthPda`,
    `3. matcherProg`, `4. ammCtx (W)`. Ix data (`>= 1` B): `[8]`. -/
def handleCancelVaultAmmExit (input : Ptr) : SolanaM Unit :=
  runVaultAmmExit cancelAmmExitQuery 4 (fun _ => pure ()) input

/-- Op 9 (`SettleMaturedWithdrawVault`, Issue #194): PERMISSIONLESS settlement of a MATURED queued
    withdrawal. A departed LP whose pre-arm dust request stays queued forever would otherwise pin
    `armedPendingShares > 0`, so Op 8 (`CancelVaultAmmExit`, Issue #189) could never reopen the AMM.
    Any keeper may burn exactly the receipt's `pendingWithdrawShares` once `curSlot >= withdrawUnlockSlot`.
    - No signature is needed, and nothing is paid to the caller: `destTok` must be an initialized SPL token
      account whose `owner` field equals `receipt.owner` and whose `mint` equals the pinned `dex.quoteMint`.
    - `owner` (account 2) must be the receipt owner's wallet (writable): an emptied receipt refunds rent there.
    - The burn amount is NOT caller-chosen (`burnSh = receipt.pendingWithdrawShares`), and the queue gate
      `pvExitCapLimit` runs UNCONDITIONALLY, so the payout is `min(livePayout, exitCapPayout)` as in Op 3's
      queued path. On a `withdrawDelaySlots == 0` vault this is stricter than Op 3, which pays `livePayout`.
    - Lockup, same-slot NAV guard, live NAV, spot alignment, dead-share reserve, share burn,
      `totalPendingShares` decrement, Core payout CPI and the `/ 5` exit gate are identical to Op 3.
    Accounts (11+): identical to Op 3 except `2. owner (W)` does not sign.
    Ix data (`>= 1` B): `[9]`. -/
def handleSettleMaturedWithdrawVault (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 1) Err.invalidInstructionData
  let receipt      ← AccountView.nextCursor vault
  let owner        ← AccountView.nextCursor receipt
  let destTok      ← AccountView.nextCursor owner
  let dex          ← AccountView.nextCursor destTok
  let vaultPfl     ← AccountView.nextCursor dex
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let mint         ← AccountView.nextCursor vaultAuthPda
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg

  requireNonDup vault
  requireNonDup receipt
  requireNonDup owner
  requireNonDup destTok
  requireNonDup dex
  requireNonDup vaultPfl
  requireNonDup vaultAuthPda
  requireNonDup mint
  requireNonDup dexVault
  requireNonDup tokProg
  requireNonDup percProg
  let slot (i : SettlePos) := match i with
    | .vault => vault
    | .receipt => receipt
    | .owner => owner
    | .destTok => destTok
    | .dex => dex
    | .tokProg => tokProg
    | .percProg => percProg
  settleQuery.run (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt

  let curSlot ← getClockSlot
  let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot) (← loadU64 vData PvOff.lockupSlots)
  SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive
  SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
  let preIm ← loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalIm
  SolanaM.require (preIm == 0 || curSlot > (← loadU64 rData PvRecOff.lastDepositSlot)) VErr.lockupActive

  -- The whole matured request is settled: a present request (`> 0`) past its unlock slot.
  let burnSh ← loadU64 rData PvRecOff.pendingWithdrawShares
  SolanaM.require (burnSh > 0) VErr.withdrawNotRequested
  SolanaM.require (curSlot >= (← loadU64 rData PvRecOff.withdrawUnlockSlot)) VErr.withdrawTimerActive
  let curPend ← loadU64 vData PvOff.totalPendingShares
  let newPend ← checkedSub64 curPend burnSh
  storeU64 vData PvOff.totalPendingShares newPend

  let nMkts ← pvDepositMktCount vData vaultPfl (n - 1)
  let mktStart ← if n > 11 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let loadedCount ← loadU64 mCtx 16
  SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
  let nMkts := if preIm == 0 then n - 11 else loadedCount
  SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
  let (cap, _) ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot
  pvCheckDepositSpotAligned vData vaultPfl percProg mCtx true
  let curSh  ← loadU64 rData PvRecOff.shares
  let totSh  ← loadU64 vData PvOff.totalShares
  SolanaM.require (burnSh <= curSh && curSh <= totSh &&
                   totSh - burnSh >= DEAD_PV_SHARES) PErr.insufficientFunds

  let livePayout ← if cap == 0 then pure 0 else mulDiv64 burnSh cap totSh
  let payout ← pvExitCapLimit rData burnSh livePayout curSlot
  accruePvReceipt rData curSlot

  -- Checks-Effects-Interactions: burn shares & auto-close empty receipt BEFORE CPI!
  storeU64 vData PvOff.totalShares (totSh - burnSh)
  pvReleaseArmed vData rData burnSh  -- before the receipt close wipes the epoch stamp (#367)
  pvApplyWithdrawReceipt receipt owner (curSh - burnSh) burnSh

  if payout > 0 then
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  vaultPfl
    storeU64 accs7 16 vaultAuthPda
    storeU64 accs7 24 destTok
    storeU64 accs7 32 mint
    storeU64 accs7 40 dexVault
    storeU64 accs7 48 tokProg
    let bump ← loadU8 vData PvOff.pdaBump
    cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral payout (AccountView.keyPtr vault) bump 1 mktStart nMkts

  pvRequireExitGate (AccountView.dataPtr vaultPfl) payout

/-- Op 10 (`ReleaseEarlyRequest`): permissionless. Takes one queued request out of the snapshot Op 8 waits for, if it
    was queued before the current arm, is still inside its lockup or its withdrawal delay, and all queued shares outside
    the snapshot, this request included, are at most a quarter of the shares left once the rest of the snapshot is paid.
    The request stays queued with the same shares, unlock slot and payout cap; its receipt gets the current
    `ammExitEpoch`, as if it had been made after the arm, so the next Op 7 counts it again.
    A younger request is refused (`withdrawTimerActive`), and one that is due (`withdrawAlreadyPending`): Op 3 or Op 9 pays it.
    Why a quarter: the AMM opens up to 10% margin use (Issue #59) and an exit may leave 20%, so at the prices of those
    trades three quarters of the equity still carry them.
    A request made later is not limited by this. With a lockup no longer than the delay it is due at least
    `RELEASE_MIN_AGE` slots later; with a longer lockup it can be due, and paid, before a released one.
    Accounts (2): `0. vault (W)`, `1. receipt (W)`. Ix data (`>= 1` B): `[10]`. -/
def handleReleaseEarlyRequest (input : Ptr) : SolanaM Unit := do
  let (vault, receipt, ix, progId) ← parseStrict2 input PErr.aliasedAccounts
  let slot (i : ReleasePos) := match i with
    | .vault => vault
    | .receipt => receipt
  releaseAction.run getClockSlot (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitVault input
  else if op == 1 then handleSetVaultMatcher input
  else if op == 2 then handleDepositVault input
  else if op == 3 then handleWithdrawVault input
  else if op == 4 then handleVaultTakeoverLiquidate input
  else if op == 5 then handleRequestWithdrawVault input
  else if op == 6 then handleCancelWithdrawVault input
  else if op == 7 then handleRequestVaultAmmExit input
  else if op == 8 then handleCancelVaultAmmExit input
  else if op == 9 then handleSettleMaturedWithdrawVault input
  else if op == 10 then handleReleaseEarlyRequest input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.PercolatorVault
