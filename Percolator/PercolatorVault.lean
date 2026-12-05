/-
  Percolator.PercolatorVault
  Minimal, formally verified, zero-key permissionless Percolator Liquidity Vault program
  that composes with `percolator-lean` via CPI (`sol_invoke_signed_c`) with ZERO core changes.

  Capabilities & Mainnet Security Guarantees:
  - Owns a cross-margin `percolator` `Portfolio` via cryptographically verified PDA
    `SHA-256("pvlt" || vault.key || [pdaBump] || progId || "ProgramDerivedAddress")`
    (`!(isSigner vaultAuthPda)` + `sysSha256` check in `InitVault` closes EOA signer spoofing!).
  - **Zero Persistent Operator / Strategist Keys (Compact `264 B` Adminless Layout)**:
    * `SetVaultMatcher` is strictly ONE-SHOT (`vaultPfl.matcherCtx == 0`), authorized by `isSigner vault`,
      and pins `ammCtx.percolatorProg == percProg` + immutable `allowedMarkets` subset + safe AMM bounds.
      Deployers bundle `InitVault + SetVaultMatcher` atomically and discard the `vault` keypair; LPs
      verify `vaultPfl.matcherCtx != 0` on-chain before depositing.
    * `VaultTakeoverLiquidate` is 100% permissionless, EV+-gated against live spot, `≤ 20%` IM-capped,
      exclusively for reduce-only Liquidation Vaults (`ammCtx.paused == 1`), and pins `ammCtx.percolatorProg == percProg`.
    * Deposits and withdrawals can NEVER be paused (no pause field exists).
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
      (`payout = floor(burnSh * totCap / totSh)`), succeeding whenever remaining equity satisfies
      core `WithdrawCollateral` (`freeCap >= payout ∧ totCap - payout >= totalIm`) — i.e., up to
      free excess equity while positions are open (`≥ 80%` on Liq Vaults) and 100% once positions unwind.
  - **Uniswap-V2 Permanent Dead Shares (`DEAD_PV_SHARES = 1_000`) & Anti-Donation-Capture**:
    * First deposit requires `amount ≥ minDeposit ≥ 1_000_000`, mints `amount - 1_000` user shares,
      and sets `totalShares := navDep + amount` — permanently locking `navDep + 1_000` dead shares!
    * `WithdrawVault` enforces `totSh - burnSh ≥ 1_000`, making post-partial-withdraw share-inflation
      attacks strictly unprofitable (~99.9% of any donation burned to dead shares, `pv_donation_attack_unprofitable`)!
  - **Zero Rent Leak**: Full `WithdrawVault` (`receipt.shares == 0`) auto-closes `VaultReceipt`
    (`zeroWords` + `MAGIC_CLOSED` + full rent lamport refund to `owner`).
-/
import LeanSVM
import Percolator.Layout
import Percolator.OracleAdapter
import Percolator.OracleAmmMatcher

namespace Percolator.PercolatorVault

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_PVAULT         : UInt32 := 0x544C5650 -- "PVLT"
def MAGIC_PVREC          : UInt32 := 0x524C5650 -- "PVLR"
def TAG_PV_AUTH          : UInt32 := 0x746C7670 -- "pvlt"
def MIN_FIRST_PV_DEPOSIT : UInt64 := 1_000_000  -- 1.0 quote unit (anti-inflation floor)
def DEAD_PV_SHARES       : UInt64 := 1_000      -- 0.1% permanent Uniswap-V2 dead shares (Issue #13 fix!)
def MAX_PV_LOCKUP        : UInt64 := 216_000    -- ~24h at 400ms/slot

namespace VErr
  def lockupActive      : UInt64 := 501
  def capExceeded       : UInt64 := 502
  def progMismatch      : UInt64 := 503
  def pflMismatch       : UInt64 := 504
  def feeTokBad         : UInt64 := 505
  def vaultMismatch     : UInt64 := 506
  def matcherNotAllowed : UInt64 := 507
  def marketNotAllowed  : UInt64 := 508
  def spotDiverged      : UInt64 := 509
  def imCapExceeded     : UInt64 := 510
end VErr

/-! ### Exact Byte Offsets: `PercolatorVault` (264B, zero strategist/pause fields!), `VaultReceipt` (88B) -/

namespace PvOff
  def size               : UInt64 := 264
  def magic              : UInt64 := 0   -- u32 ("PVLT")
  def pdaBump            : UInt64 := 4   -- u8
  def allowedCount       : UInt64 := 5   -- u8 (1..8, IMMUTABLE pinned market allowlist count!)
  -- bytes 6..7: pad
  def percProg           : UInt64 := 8   -- Pubkey (32)
  def dex                : UInt64 := 40  -- Pubkey (32)
  def vaultPortfolio     : UInt64 := 72  -- Pubkey (32)
  def vaultFeeTok        : UInt64 := 104 -- Pubkey (32)
  def lockupSlots        : UInt64 := 136 -- u64
  def depositCap         : UInt64 := 144 -- u64 (0 = unlimited)
  def totalShares        : UInt64 := 152 -- u64
  def minDeposit         : UInt64 := 160 -- u64
  def allowedMatcherProg : UInt64 := 168 -- Pubkey (32B IMMUTABLE verified matcher program; blocks evil_matcher rug!)
  def allowedMarkets     : UInt64 := 200 -- 8 × u64 (IMMUTABLE market allowlist for both matcher & takeover!)
end PvOff

namespace PvRecOff
  def size            : UInt64 := 88
  def magic           : UInt64 := 0  -- u32 ("PVLR")
  def vault           : UInt64 := 8  -- Pubkey (32)
  def owner           : UInt64 := 40 -- Pubkey (32)
  def shares          : UInt64 := 72 -- u64
  def lastDepositSlot : UInt64 := 80 -- u64
end PvRecOff

theorem pv_layout_sizes_valid :
    PvOff.allowedMarkets + MAX_LEGS * 8 ≤ PvOff.size ∧ PvOff.size % 8 == 0 ∧
    PvRecOff.lastDepositSlot + 8 ≤ PvRecOff.size ∧ PvRecOff.size % 8 == 0 := by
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

/-- Check that a 32-byte Pubkey at `p` is all zero bytes (e.g., burned `OracleAmmMatcher` owner). -/
def pvPubkeyIsZero (p : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 p 0
  let w1 ← loadU64 p 8
  let w2 ← loadU64 p 16
  let w3 ← loadU64 p 24
  return (w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0)

/-- Verify that NONE of the `mcCount` slots in a `1,712 B` `OracleAmmCtx` use `FEED_CUSTOM (0)`!
    Blocks a compromised strategist from binding a fake strategist-controlled custom price feed
    to a whitelisted market (`AmmOff.slotsBase = 304`, `slotStride = 176`, `feedType @ +0`). -/
def checkAmmNoCustomFeedLoop (mcData : Ptr) (i mcCount : UInt64) : SolanaM Unit := do
  if h : i < mcCount then
    let sPtr := mcData + OracleAmmMatcher.AmmOff.slotsBase + i * OracleAmmMatcher.AmmOff.slotStride
    let ft ← loadU8 sPtr OracleAmmMatcher.AmmSlotOff.feedType
    let mcConf ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxConfBps
    SolanaM.require (ft != OracleAdapter.FEED_CUSTOM && mcConf <= 500) VErr.matcherNotAllowed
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

def checkSplTokenProg (tokProg : AccountView) : SolanaM Unit := do
  let kp := AccountView.keyPtr tokProg
  let w0 ← loadU64 kp 0
  let w1 ← loadU64 kp 8
  let w2 ← loadU64 kp 16
  let w3 ← loadU64 kp 24
  SolanaM.require (w0 == SPL_TOK_W0 && w1 == SPL_TOK_W1 && w2 == SPL_TOK_W2 && w3 == SPL_TOK_W3) PErr.invalidTokenProg

def checkSplTokenOwnerPtr (ownerPtr : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 ownerPtr 0
  let w1 ← loadU64 ownerPtr 8
  let w2 ← loadU64 ownerPtr 16
  let w3 ← loadU64 ownerPtr 24
  SolanaM.require (w0 == SPL_TOK_W0 && w1 == SPL_TOK_W1 && w2 == SPL_TOK_W2 && w3 == SPL_TOK_W3) VErr.feeTokBad

def requireNonDup (acc : AccountView) : SolanaM Unit := do
  SolanaM.require ((← rawLoadU8 acc) == ABI.nonDupMarker) PErr.aliasedAccounts

def checkPvVault (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == PvOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr vault) PvOff.magic) == MAGIC_PVAULT) PErr.invalidMagic

/-- Exact margin requirement helper matching core `computeMarginWithFloor` (for live ADL/margin verification). -/
def pvComputeMarginWithFloor (effQty markPrice bps floor : UInt64) : SolanaM UInt64 := do
  if effQty == 0 then return 0
  let r ← mulDiv64Ceil (← mulDiv64Ceil effQty markPrice POS_SCALE) bps BPS_DEN
  return if r < floor then floor else r

/-- Verify an active open leg's `entryK == mkt.kSide`, post-oracle freshness, AND live ADL/margin
    coherence (`cachedMm == expectedMm`) against the trailing readonly `Market` accounts —
    making same-slot `RefreshLeg → UpdateOracle/ADL → DepositVault / WithdrawVault` NAV sandwiches
    (even under exact `diff == fundE6` cancellation or same-slot ADL!) impossible! -/
def verifyLegMarketEntryKLoop (mktCur lp percProgKeyPtr curSlot rem : UInt64) : SolanaM Unit := do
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
      SolanaM.require (lastOrac != curSlot || (← loadU8 lp LegOff.postOracle) == 1) PErr.stalePortfolioLeg
      let rawB    ← loadU64 lp LegOff.rawBasis
      let adlSide ← loadU64 mData (if side == SIDE_LONG then MktOff.adlLong else MktOff.adlShort)
      let markP   ← loadU64 mData MktOff.markPrice
      let mmBps   ← loadU64 mData MktOff.mmBps
      let minMm   ← loadU64 mData MktOff.minMm
      let effRaw  ← mulDiv64 rawB adlSide ADL_ONE
      let expMm   ← pvComputeMarginWithFloor effRaw markP mmBps minMm
      SolanaM.require ((← loadU64 lp LegOff.cachedMm) == expMm) PErr.stalePortfolioLeg
      return ()
    else
      let nxt ← AccountView.nextCursor mktCur
      verifyLegMarketEntryKLoop nxt lp percProgKeyPtr curSlot (rem - 1)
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
    `mCtx` holds `[mktStart, percProgKeyPtr, nMkts]`. -/
def scanPvPflPosPnlLoop (fData mCtx : Ptr) (curSlot idx acc : UInt64) : SolanaM UInt64 := do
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
        verifyLegMarketEntryKLoop mktStart lp percKey curSlot nMkts
      let p ← loadU64 lp LegOff.posPnl
      let acc' ← checkedAdd64 acc p
      scanPvPflPosPnlLoop fData mCtx curSlot (idx + 1) acc'
    else
      scanPvPflPosPnlLoop fData mCtx curSlot (idx + 1) acc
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

/-- Validate `vaultPfl` matches `vault` and return `(totalCap = freeCap + totalLockedMm, navDeposit = totalCap + Σ posPnl)`. -/
def loadFreshPvNav (vData : Ptr) (vaultPfl percProg : AccountView) (mCtx : Ptr) (curSlot : UInt64) :
    SolanaM (UInt64 × UInt64) := do
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl) (vData + PvOff.vaultPortfolio)) VErr.pflMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr vaultPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  let posPnlSum ← scanPvPflPosPnlLoop fData mCtx curSlot 0 0
  let freeCap   ← loadU64 fData PflOff.capital
  let lockedMm  ← loadU64 fData PflOff.totalLockedMm
  let totCap    ← checkedAdd64 freeCap lockedMm
  let navDep    ← checkedAdd64 totCap posPnlSum
  return (totCap, navDep)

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

/-- Cryptographically verify that `vaultAuthPda` is the exact off-curve Solana PDA
    `SHA-256("pvlt"(4B) || vault.key(32B) || pdaBump(1B) || progId(32B) || "ProgramDerivedAddress"(21B))`
    AND is NOT a top-level transaction signer (`!(isSigner vaultAuthPda)`).
    Closes Issue #13 Bug 1: prevents passing an attacker's EOA signer to bypass `invoke_signed`
    PDA seed derivation in `percolator::InitPortfolio`! -/
@[noinline] def verifyPvAuthPda (vault vaultAuthPda : AccountView) (pdaBump : UInt8) (progId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner vaultAuthPda)) PErr.unauthorized
  let buf ← stackAlloc 144
  storeU32 buf 0  TAG_PV_AUTH
  storeU8  buf 4  pdaBump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;                       storeU64 vec 8  4
  storeU64 vec 16 (AccountView.keyPtr vault); storeU64 vec 24 32
  storeU64 vec 32 (buf + 4);                 storeU64 vec 40 1
  storeU64 vec 48 progId;                    storeU64 vec 56 32
  storeU64 vec 64 (buf + 8);                 storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr (AccountView.keyPtr vaultAuthPda)) PErr.unauthorized

/-- Op 0 (`InitVault`): Initialize a 100% ownerless, strategist-free (`264 B`)
    `PercolatorVault` with IMMUTABLE `(allowedMatcherProg, allowedMarkets)`
    and CPI `percolator::InitPortfolio` owned by cryptographically verified `vaultAuthPda`.
    Requires `isSigner vault` (closes 2-tx mempool front-running hijack on `vault`!) AND
    `verifyPvAuthPda` (`!(isSigner vaultAuthPda)` + `sysSha256` PDA check — closes Issue #13!).
    Accounts (8): `0. vault (W, S)`, `1. payer (unused)`, `2. dex (W)`, `3. vaultPfl (W)`,
    `4. vaultAuthPda`, `5. vaultFeeTok`, `6. percProg`, `7. allowedMatcherProg`. -/
def handleInitVault (input : Ptr) : SolanaM Unit := do
  let (vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId) ← parseStrict8 input PErr.aliasedAccounts
  SolanaM.require (ix.len >= 36) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner vault) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == PvOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr vault) 0) == 0) Err.accountAlreadyInitialized

  let pdaBump     ← loadU8  ix.ptr 1
  let nAllowed8   ← loadU8  ix.ptr 2
  let nAllowed    := nAllowed8.toUInt64
  let lockupSlots ← loadU64 ix.ptr 4
  let depositCap  ← loadU64 ix.ptr 12
  let minDeposit  ← loadU64 ix.ptr 20
  SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS && ix.len >= 28 + nAllowed * 8) PErr.invalidParams
  SolanaM.require (lockupSlots <= MAX_PV_LOCKUP && minDeposit >= MIN_FIRST_PV_DEPOSIT) PErr.invalidParams

  -- Issue #13 Bug 1 fix: verify `vaultAuthPda` is NOT a top-level signer and matches exact SHA-256 PDA!
  verifyPvAuthPda vault vaultAuthPda pdaBump progId

  -- Validate genuine `dex` owned by `percProg`, executable `allowedMatcherProg != percProg`,
  -- and canonical SPL Token `vaultFeeTok` (165B initialized, amount == 0, mint == dex.quoteMint, owner == vaultAuthPda, != dexVault)!
  SolanaM.require (← AccountView.isExecutable allowedMatcherProg) VErr.matcherNotAllowed
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr allowedMatcherProg) (AccountView.keyPtr percProg))) VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  let dData := AccountView.dataPtr dex
  SolanaM.require ((← loadU32 dData DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  checkSplTokenOwnerPtr (AccountView.ownerPtr vaultFeeTok)
  SolanaM.require ((← AccountView.dataLen vaultFeeTok) == 165) VErr.feeTokBad
  let ftData := AccountView.dataPtr vaultFeeTok
  SolanaM.require ((← loadU8 ftData 108) == 1 && (← loadU64 ftData 64) == 0) VErr.feeTokBad
  SolanaM.require (← pubkeyEq ftData (dData + DexOff.quoteMint)) PErr.mintMismatch
  SolanaM.require (← pubkeyEq (ftData + 32) (AccountView.keyPtr vaultAuthPda)) VErr.feeTokBad
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr vaultFeeTok) (dData + DexOff.vaultPda))) PErr.aliasedAccounts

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
  copyPvMarketsLoop (vData + PvOff.allowedMarkets) (ix.ptr + 28) 0 nAllowed

  cpiInitPvPortfolio percProg dex vaultPfl vaultAuthPda (AccountView.keyPtr vault) pdaBump

/-- Op 1 (`SetVaultMatcher`): Strictly ONE-SHOT immutable binding (`vaultPfl.matcherCtx == 0`)
    of a verified `1,712 B` `OracleAmmMatcher` context onto `vaultPfl`, authorized by `isSigner vault`!
    - NEVER allows swapping (`vaultPfl.matcherCtx != 0` unconditionally fails `PErr.unauthorized`!).
    - NEVER allows revoking (`n < 6` fails!).
    - NEVER pauses deposits or withdrawals.
    - Rejects `272 B` mutable `PropAMM`, rejects `FEED_CUSTOM`, enforces safe spread/conf/util bounds!
    Accounts (6): `0. vault (W, S)`, `1. payer (unused)`, `2. vaultPfl (W)`, `3. vaultAuthPda`,
    `4. percProg`, `5. matcherCtx`. -/
def handleSetVaultMatcher (input : Ptr) : SolanaM Unit := do
  let (n, vault, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let payer        ← AccountView.nextCursor vault
  let vaultPfl     ← AccountView.nextCursor payer
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let percProg     ← AccountView.nextCursor vaultAuthPda
  let mc           ← AccountView.nextCursor percProg

  requireNonDup vault; requireNonDup payer; requireNonDup vaultPfl
  requireNonDup vaultAuthPda; requireNonDup percProg; requireNonDup mc
  SolanaM.require (← AccountView.isSigner vault) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg))       VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl) (vData + PvOff.vaultPortfolio)) VErr.pflMismatch

  -- Strictly ONE-SHOT immutable bind: require `vaultPfl.matcherCtx == 0`!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr vaultPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (← pvPubkeyIsZero (fData + PflOff.matcherCtx)) PErr.unauthorized

  -- Require `1,712 B` immutable `OracleAmmCtx` ONLY (disallows `272 B` `PropAMM` on vaults!),
  -- owned by `allowedMatcherProg`, `MAGIC_MRET`, `mc.allowedMarkets ⊆ vault.allowedMarkets`,
  -- no `FEED_CUSTOM`, `maxConfBps <= 500`, and safe immutable quoting bounds!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mc) (vData + PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
  SolanaM.require ((← AccountView.dataLen mc) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
  let mcData := AccountView.dataPtr mc
  SolanaM.require ((← loadU32 mcData 0) == MAGIC_MRET) VErr.matcherNotAllowed
  -- Audit Fix #2: Pin `ammCtx.percolatorProg == vault.percProg` so a matcher initialized against
  -- a spoofed `percProg` can NEVER bypass `OracleAdapter` PDA pinning!
  SolanaM.require (← pubkeyEq (mcData + OracleAmmMatcher.AmmOff.percolatorProg) (vData + PvOff.percProg)) VErr.progMismatch
  let mcCount := (← loadU8 mcData OracleAmmMatcher.AmmOff.allowedCount).toUInt64
  let vCount  := (← loadU8 vData PvOff.allowedCount).toUInt64
  SolanaM.require (mcCount >= 1 && mcCount <= MAX_LEGS && vCount >= 1 && vCount <= MAX_LEGS) VErr.marketNotAllowed
  checkSubsetMarketsLoop vData (mcData + OracleAmmMatcher.AmmOff.allowedMarkets) vCount 0 mcCount
  checkAmmNoCustomFeedLoop mcData 0 mcCount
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
    Accounts (10+): `0. vault (W)`, `1. receipt (W)`, `2. depositor (S)`, `3. depositorTok (W)`,
    `4. dex (W)`, `5. vaultPfl (W)`, `6. mint`, `7. dexVault (W)`, `8. tokProg`, `9. percProg`,
    followed by trailing readonly `Market` accounts for open legs.
    Ix data (9B): `[2, amount:u64]`. -/
def handleDepositVault (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 9) Err.invalidInstructionData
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
  SolanaM.require (← AccountView.isSigner depositor) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (vData + PvOff.dex))      PErr.dexMismatch
  checkSplTokenProg tokProg

  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams

  let curSlot ← getClockSlot
  let nMkts := n - 10
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let (totCap, navDep) ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot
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

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  let rMagic ← loadU32 rData PvRecOff.magic
  if rMagic == 0 then
    zeroWords rData 0 (PvRecOff.size >>> 3)
    storeU32 rData PvRecOff.magic MAGIC_PVREC
    pubkeyCopy (rData + PvRecOff.vault) (AccountView.keyPtr vault)
    pubkeyCopy (rData + PvRecOff.owner) (AccountView.keyPtr depositor)
  else
    SolanaM.require (rMagic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr depositor)) PErr.ownerMismatch

  let newRecSh ← checkedAdd64 (← loadU64 rData PvRecOff.shares) mintSh
  storeU64 vData PvOff.totalShares newTotSh
  storeU64 rData PvRecOff.shares newRecSh
  storeU64 rData PvRecOff.lastDepositSlot curSlot

  let accs7 ← stackAlloc 56
  storeU64 accs7 0  dex
  storeU64 accs7 8  vaultPfl
  storeU64 accs7 16 depositor
  storeU64 accs7 24 depositorTok
  storeU64 accs7 32 mint
  storeU64 accs7 40 dexVault
  storeU64 accs7 48 tokProg
  cpiVaultTransfer7 percProg accs7 IxOp.depositCollateral amount 0 0 0

/-- Op 3 (`WithdrawVault`): 100% permissionless (NEVER pausable!) pro-rata withdrawal against
    conservative realized `vaultPfl.capital`. Auto-closes `VaultReceipt` (`MAGIC_CLOSED` + rent
    refund to `owner`) when `receipt.shares` reaches 0!
    Accounts (11+): `0. vault (W)`, `1. receipt (W)`, `2. owner (W, S)`, `3. destTok (W)`,
    `4. dex (W)`, `5. vaultPfl (W)`, `6. vaultAuthPda`, `7. mint`, `8. dexVault (W)`,
    `9. tokProg`, `10. percProg`, followed by trailing readonly `Market` accounts for open legs.
    Ix data (9B): `[3, burnShares:u64]`. -/
def handleWithdrawVault (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 9) Err.invalidInstructionData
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

  requireNonDup vault; requireNonDup receipt; requireNonDup owner; requireNonDup destTok
  requireNonDup dex; requireNonDup vaultPfl; requireNonDup vaultAuthPda
  requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg; requireNonDup percProg
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr receipt) (AccountView.keyPtr owner))) PErr.aliasedAccounts
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (vData + PvOff.dex))      PErr.dexMismatch
  checkSplTokenProg tokProg

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

  let curSlot ← getClockSlot
  let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot) (← loadU64 vData PvOff.lockupSlots)
  SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive

  let nMkts := n - 11
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let (cap, _) ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot
  let burnSh ← loadU64 ix.ptr 1
  let curSh  ← loadU64 rData PvRecOff.shares
  let totSh  ← loadU64 vData PvOff.totalShares
  SolanaM.require (burnSh > 0 && burnSh <= curSh && curSh <= totSh &&
                   totSh - burnSh >= DEAD_PV_SHARES) PErr.insufficientFunds

  let payout ← if cap == 0 then pure 0 else mulDiv64 burnSh cap totSh

  -- Checks-Effects-Interactions: burn shares & auto-close empty receipt BEFORE CPI!
  let remSh := curSh - burnSh
  storeU64 vData PvOff.totalShares (totSh - burnSh)
  if remSh == 0 then
    zeroWords rData 0 (PvRecOff.size >>> 3)
    storeU32 rData PvRecOff.magic MAGIC_CLOSED
    let recLam ← AccountView.lamports receipt
    let ownLam ← AccountView.lamports owner
    AccountView.setLamports owner (← checkedAdd64 ownLam recLam)
    AccountView.setLamports receipt 0
  else
    storeU64 rData PvRecOff.shares remSh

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

/-- Op 4 (`VaultTakeoverLiquidate`): 100% permissionless, live-spot EV+-gated, `≤ 20%` IM-capped
    zero-ADL liquidation takeover (`percolator::Liquidate(mode=1)`) exclusively for reduce-only
    Liquidation Vaults (`ammCtx.paused == 1`)!
    - On AMM vaults (`ammCtx.paused == 0`), unconditionally FAILS (`amm_and_liq_vault_disjoint_risk` ON-CHAIN!).
    - Requires `mkt.lastOracleSlot == curSlot` AND `|feedP - markP| <= markP * (liqFeeBps / 2) / 10_000`
      using `ammCtx`'s cryptographically-pinned `OracleAdapter` feed metadata (zero lagging-mark dump!).
    - Routes 100% of keeper liquidation fees to `vaultFeeTok` and immediately auto-deposits them into `vaultPfl.capital`.
    - Enforces post-takeover `totalIm * 5 <= capital + totalLockedMm` (`≤ 2×` leverage, `≥ 80%` always-free equity!).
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
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg)    (vData + PvOff.percProg))       VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)         (vData + PvOff.dex))            PErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl)    (vData + PvOff.vaultPortfolio)) VErr.pflMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultFeeTok) (vData + PvOff.vaultFeeTok))    VErr.feeTokBad
  checkSplTokenProg tokProg

  -- Validate `vaultPfl` & enforce ON-CHAIN AMM vs Liquidation vault disjointness (`ammCtx.paused == 1` ONLY!):
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr vaultPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr ammCtx) (fData + PflOff.matcherCtx)) VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ammCtx) (vData + PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
  SolanaM.require ((← AccountView.dataLen ammCtx) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
  let ammData := AccountView.dataPtr ammCtx
  SolanaM.require ((← loadU32 ammData 0) == MAGIC_MRET) VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (ammData + OracleAmmMatcher.AmmOff.percolatorProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require ((← loadU8 ammData OracleAmmMatcher.AmmOff.paused) == 1) VErr.matcherNotAllowed

  -- Validate genuine `percolator` market in `vault.allowedMarkets` + live same-slot mark!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let mid ← loadU64 mData MktOff.marketId
  let vCount := (← loadU8 vData PvOff.allowedCount).toUInt64
  checkPvMarketAllowedLoop vData mid 0 vCount

  let (curSlot, curTs) ← OracleAdapter.getClockSlotAndTs
  SolanaM.require ((← loadU64 mData MktOff.lastOracleSlot) == curSlot) PErr.oracleStale

  -- Live-spot EV+ guard via `ammCtx`'s cryptographically-pinned `OracleAdapter` feed slot:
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
  SolanaM.require (gap <= maxGap) VErr.spotDiverged

  let reqQty ← loadU64 ix.ptr 1
  let bump   ← loadU8 vData PvOff.pdaBump
  let preFee ← loadU64 (AccountView.dataPtr vaultFeeTok) 64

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
  let postFee ← loadU64 (AccountView.dataPtr vaultFeeTok) 64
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

  -- Post-takeover `≤ 20%` IM cap (`totalIm * 5 <= capital + totalLockedMm` <-> `totalIm <= equity / 5`, overflow-free!):
  let postCap  ← loadU64 fData PflOff.capital
  let postLock ← loadU64 fData PflOff.totalLockedMm
  let postIm   ← loadU64 fData PflOff.totalIm
  let postEq   ← checkedAdd64 postCap postLock
  SolanaM.require (postIm <= postEq / 5) VErr.imCapExceeded

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitVault input
  else if op == 1 then handleSetVaultMatcher input
  else if op == 2 then handleDepositVault input
  else if op == 3 then handleWithdrawVault input
  else if op == 4 then handleVaultTakeoverLiquidate input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.PercolatorVault
