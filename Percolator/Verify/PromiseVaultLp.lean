import LeanSVM.Verify.SharePool
import LeanSVM.Verify.SharePoolAuto
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.PromiseLpExitGame

/-!
# PercolatorVault LP user promises

What a vault LP can rely on. Share arithmetic is stated over the pure functions the program itself
exports (`pvMintSharesNat`, `pvWithdrawPayoutNat`), gate facts over the compiled handlers.

1. `vault_deposit_withdraw_no_dilution`: along any trace of deposits, withdrawals, queue operations
   and fee sweeps, `NAV / S` never falls (`NAV₀ * S ≤ NAV * S₀`) and equity is conserved to the unit.
   Genesis (`S = 0`) is `vault_genesis_bootstrap`: one share per unit of NAV and an immediate
   redemption bound (not an accounting of who owns the dead shares later).
2. `vault_hysteresis_headroom`: from the `10%` entry cap, a withdrawal of up to half of equity passes
   the compiled `20%` exit gate. `vault_dust_burn_always_exits`: a zero payout passes for every IM,
   given the non-overflow premise `equityOf f s < 2 ^ 64`.
3. `vault_sovereign_exit_game`: a queued LP exits in at most `delay + 3` attempts within the no-dilution
   rely `Env`, for at least the starting claim. `..._bounded_under_losses`: the bound alone, with losses.
4. `vault_takeover_authorization`: what a successful `VaultTakeoverLiquidate` establishes.

**Scope of promise 4.** In this program the VAULT is the liquidator: the handler takes over a victim
portfolio. Whether the victim is liquidatable is checked by Core `Liquidate(mode = 1)` behind the CPI
and is not restated here. What is proven is the vault-side authorization: only a reduce-only
(`paused = 1`) liquidation vault can take over, with its own pinned portfolio and matcher context, and
the post-takeover state is at or below the `10%` IM entry cap (`20%` exit-gate headroom, no withdrawal tx).
-/

namespace Percolator.Verify.PromiseVaultLp

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathAuto LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.CPI
open Percolator.PercolatorVault Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCompanionSuite
open Percolator.Verify.AbstractExitGame Percolator.Verify.PromiseLpExitGame

/-! ## 1. Share / NAV fairness and equity conservation -/

/-- Vault ledger: redeemable `nav`, total `shares`, cumulative value paid in and paid out. -/
structure Pool where
  nav : Nat
  shares : Nat
  inflow : Nat
  outflow : Nat

/-- Ledger steps of an initialized vault, priced by the program's own share functions. A withdrawal pays
    at most the pro-rata floor (a queued exit may be capped lower). `queue` is request / cancel of a queued
    exit (no NAV or share change). `fees` is a keeper-fee sweep into capital. -/
inductive VaultStep : Pool → Pool → Prop where
  | deposit (p : Pool) (amt : Nat) (hS : 0 < p.shares) (hNav : 0 < p.nav) :
      VaultStep p ⟨p.nav + amt, (pvMintSharesNat amt p.shares p.nav).2, p.inflow + amt, p.outflow⟩
  | withdraw (p : Pool) (burn pay : Nat) (hLt : burn < p.shares)
      (hPay : pay ≤ pvWithdrawPayoutNat burn p.shares p.nav) :
      VaultStep p ⟨p.nav - pay, p.shares - burn, p.inflow, p.outflow + pay⟩
  | queue (p : Pool) : VaultStep p p
  | fees (p : Pool) (fee : Nat) : VaultStep p ⟨p.nav + fee, p.shares, p.inflow + fee, p.outflow⟩

/-- One step: shares stay positive, `NAV / S` does not fall, and no value appears or disappears. -/
theorem vault_step_no_dilution {p q : Pool} (h : VaultStep p q) (hS : 0 < p.shares) :
    0 < q.shares ∧ p.nav * q.shares ≤ q.nav * p.shares ∧
    q.nav + q.outflow + p.inflow = p.nav + q.inflow + p.outflow := by
  cases h
  all_goals try dsimp only
  case deposit amt _ hNav =>
    have e : pvMintSharesNat amt p.shares p.nav = (amt * p.shares / p.nav, p.shares + amt * p.shares / p.nav) := by
      simp [pvMintSharesNat, Nat.ne_of_gt hS, Nat.ne_of_gt hNav]
    simp only [e]
    exact ⟨Nat.lt_of_lt_of_le hS (Nat.le_add_right _ _),
      (SharePoolAuto.deposit_floor_nonDilutive (Nat.le_refl p.nav) rfl).1, by omega⟩
  case withdraw burn pay hLt hPay =>
    have hCap := pv_withdraw_le_capital burn p.shares p.nav (Nat.le_of_lt hLt)
    have e : pvWithdrawPayoutNat burn p.shares p.nav = SharePool.redemptionOf burn p.shares p.nav := by
      simp [pvWithdrawPayoutNat, SharePool.redemptionOf, Nat.ne_of_gt hS]
    refine ⟨by omega, Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hPay _)), by omega⟩
    simpa only [e] using SharePool.burn_nav_monotone burn p.shares p.nav (Nat.le_of_lt hLt) hS
  case queue => exact ⟨hS, Nat.le_refl _, by omega⟩
  case fees fee => exact ⟨hS, Nat.mul_le_mul_right _ (Nat.le_add_right _ _), by omega⟩

/-- **Share/NAV fairness, no dilution, equity conservation.** Across ANY trace of deposits,
    withdrawals, queue operations and fee sweeps on an initialized vault (`0 < S₀`): the vault never
    empties, existing LPs are never diluted (`NAV₀ / S₀ ≤ NAV / S`, cross-multiplied), and total equity
    is conserved exactly: `NAV + paid out = NAV₀ + paid in`. -/
theorem vault_deposit_withdraw_no_dilution {p q : Pool} (hTr : AbstractTrace VaultStep p q)
    (hS : 0 < p.shares) :
    0 < q.shares ∧ p.nav * q.shares ≤ q.nav * p.shares ∧
    q.nav + q.outflow + p.inflow = p.nav + q.inflow + p.outflow :=
  hTr.preserves_inv (I := fun q => 0 < q.shares ∧ p.nav * q.shares ≤ q.nav * p.shares ∧
      q.nav + q.outflow + p.inflow = p.nav + q.inflow + p.outflow)
    (fun _ _ hI hStep =>
      let ⟨hPos, hLe, hEq⟩ := vault_step_no_dilution hStep hI.1
      ⟨hPos, ratio_trans hI.1 hI.2.1 hLe, by omega⟩)
    ⟨hS, Nat.le_refl _, by omega⟩

/-- **Genesis bootstrap (`S = 0`): an immediate redemption bound.** The first deposit creates exactly one
    share per unit of NAV (donated `nav` included), the depositor is minted `amt - DEAD_PV_SHARES` of
    them, and redeeming those at once pays at most `amt`. Share arithmetic at the mint instant only, NOT
    permanent dead-share ownership accounting: nothing proves the other shares stay unowned or locked. -/
theorem vault_genesis_bootstrap (amt nav : Nat) (hAmt : DEAD_PV_SHARES.toNat < amt) :
    (pvMintSharesNat amt 0 nav).2 = nav + amt ∧
    (pvMintSharesNat amt 0 nav).1 + DEAD_PV_SHARES.toNat + nav = (pvMintSharesNat amt 0 nav).2 ∧
    pvWithdrawPayoutNat (pvMintSharesNat amt 0 nav).1 (pvMintSharesNat amt 0 nav).2 (nav + amt) ≤ amt := by
  have e : pvMintSharesNat amt 0 nav = (amt - DEAD_PV_SHARES.toNat, nav + amt) := by simp [pvMintSharesNat]
  have hPos : nav + amt ≠ 0 := by omega
  simp only [e, pvWithdrawPayoutNat, hPos, ↓reduceIte]
  refine ⟨trivial, by omega, ?_⟩
  rw [Nat.mul_div_cancel _ (by omega)]
  omega

/-! ## 2. The `20%` exit gate and the `10%` entry cap -/

/-- IM and equity (`capital + totalLockedMm`) of the vault portfolio at `f`, as the gate reads them. -/
def imOf (f : Ptr) (s : SvmState) : Nat := (s.readU64 (f + PflOff.totalIm)).toNat
def equityOf (f : Ptr) (s : SvmState) : Nat :=
  (s.readU64 (f + PflOff.capital)).toNat + (s.readU64 (f + PflOff.totalLockedMm)).toNat

/-- **Hysteresis headroom.** Let `preEq` be vault equity before a withdrawal and `post` the state the
    compiled exit gate runs in (equity reduced by `payout`). If IM is inside the `10%` ENTRY cap and
    `payout` is at most half of equity, `pvRequireExitGate` succeeds. This is the gate check alone, on
    a `post` state supplied by hypothesis: it does not execute or prove a whole withdrawal transaction. -/
theorem vault_hysteresis_headroom (f : Ptr) (payout preEq : UInt64) (post : SvmState)
    (hEntry : post.readU64 (f + PflOff.totalIm) ≤ preEq / 10) (hPay : payout ≤ preEq / 2)
    (hPost : equityOf f post = preEq.toNat - payout.toNat) :
    pvRequireExitGate f payout post = .ok () post := by
  have hFit : equityOf f post < 2 ^ 64 := by
    have := preEq.toNat_lt
    omega
  have hc := pv_hysteresis_exit_gate_passes payout _ preEq
    (post.readU64 (f + PflOff.capital) + post.readU64 (f + PflOff.totalLockedMm))
    ((MathAuto.toNat_add_eq hFit).trans hPost) hEntry hPay
  unfold pvRequireExitGate
  (iterate 3 refine (bind_ok_iff ..).mpr ⟨_, post, rfl, ?_⟩)
  refine (bind_ok_iff ..).mpr ⟨_, post, (checkedAdd64_ok_iff ..).mpr ⟨hFit, rfl, MathAuto.toNat_add_eq hFit, rfl⟩, ?_⟩
  rw [hc]
  rfl

/-- **Dust burns pass the exit gate.** PREMISE: no overflow, `hFit : equityOf f s < 2 ^ 64` (the gate's
    checked add of capital and locked margin fails otherwise). Under it a zero payout passes the gate for
    EVERY `totalIm` (Issue #59), and a successful compiled `WithdrawVault` satisfies `WithdrawChecks`:
    payout is the pro-rata floor, at most capital, and a PAYING withdrawal ends inside `PvExitGate`. -/
theorem vault_dust_burn_always_exits (f : Ptr) (s : SvmState) (hFit : equityOf f s < 2 ^ 64) :
    pvRequireExitGate f 0 s = .ok () s ∧
    ∀ {input : Ptr} {t : SvmState}, handleWithdrawVault input s = .ok () t → WithdrawChecks input s t :=
  ⟨pv_dust_burn_exit_gate_passes f s hFit, fun h => percolatorVault_deposit_withdraw_nav_bounds.2 h⟩

/-! ## 3. Takeover authorization (vault side) -/

/-- Facts a successful `VaultTakeoverLiquidate` establishes. `pfl` and `ammCtx` are the handler's own
    accounts (cursor chain from `vault`), pinned to the vault record and to each other. -/
def TakeoverChecks (input : Ptr) (s t : SvmState) : Prop :=
  ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr)
      (ammCtx dex mkt victim feeTok mint dexVault tokProg pfl : AccountView),
    parseIxOnly input s = .ok (n, vault, ix, prog) s ∧
    vault.nextCursor s = .ok ammCtx s ∧ ammCtx.nextCursor s = .ok dex s ∧ dex.nextCursor s = .ok mkt s ∧
    mkt.nextCursor s = .ok victim s ∧ victim.nextCursor s = .ok feeTok s ∧ feeTok.nextCursor s = .ok mint s ∧
    mint.nextCursor s = .ok dexVault s ∧ dexVault.nextCursor s = .ok tokProg s ∧
    tokProg.nextCursor s = .ok pfl s ∧
    readPubkey s pfl.keyPtr = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) ∧
    readPubkey s ammCtx.keyPtr = readPubkey s (pfl.dataPtr + PflOff.matcherCtx) ∧
    s.readU8 (ammCtx.dataPtr + OracleAmmMatcher.AmmOff.paused) = 1 ∧
    imOf pfl.dataPtr t ≤ equityOf pfl.dataPtr t / 10 ∧
    ∀ payout, payout ≤ equityOf pfl.dataPtr t / 2 → imOf pfl.dataPtr t ≤ (equityOf pfl.dataPtr t - payout) / 5

private theorem entryCapTail {f : Ptr} {s t : SvmState}
    (h : (do
      let postCap ← loadU64 f PflOff.capital
      let postLock ← loadU64 f PflOff.totalLockedMm
      let postIm ← loadU64 f PflOff.totalIm
      let postEq ← checkedAdd64 postCap postLock
      SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s = .ok () t) :
    imOf f t ≤ equityOf f t / 10 := by
  svm_symexec h
  subst hpost
  simpa [imOf, equityOf, MathAuto.toNat_add_eq hadd] using UInt64.le_iff_toNat_le.mp hreq

local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)
local macro "branch " h:ident : tactic => `(tactic| rcases (do_ite_ok_iff ..).mp $h with ⟨_, $h⟩ | ⟨_, $h⟩)

/-- The optional takeover-counter update (four steps) rejoins the same continuation `tail`. -/
private theorem countersJoin {c : Prop} [Decidable c] {α β : Type} {a : SolanaM α} {b : α → SolanaM Unit}
    {a' : SolanaM β} {b' : β → SolanaM Unit} {tail : SolanaM Unit} {s t : SvmState}
    (h : (if c then a >>= fun x => b x >>= fun _ => a' >>= fun y => b' y >>= fun _ => tail else tail) s =
      .ok () t) : ∃ u, tail u = .ok () t := by
  branch h
  · (iterate 4 skipStep h)
    exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- **Takeover authorization.** A `VaultTakeoverLiquidate` that succeeds was run by a reduce-only
    liquidation vault (`ammCtx.paused = 1`, so an AMM vault can never take over) on its own pinned
    portfolio, and its POST-takeover state `t` is at or below the `10%` IM entry cap, hence inside the `20%`
    exit-gate inequality for payouts up to half of equity. Headroom only: no executable withdrawal tx. -/
theorem vault_takeover_authorization {input : Ptr} {s t : SvmState}
    (h : handleVaultTakeoverLiquidate input s = .ok () t) : TakeoverChecks input s t := by
  unfold handleVaultTakeoverLiquidate at h
  obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨ammCtx, c₁, h⟩ := bind_pureM_ok h
  obtain ⟨dex, c₂, h⟩ := bind_pureM_ok h
  obtain ⟨mkt, c₃, h⟩ := bind_pureM_ok h
  obtain ⟨victim, c₄, h⟩ := bind_pureM_ok h
  obtain ⟨feeTok, c₅, h⟩ := bind_pureM_ok h
  obtain ⟨mint, c₆, h⟩ := bind_pureM_ok h
  obtain ⟨dexVault, c₇, h⟩ := bind_pureM_ok h
  obtain ⟨tokProg, c₈, h⟩ := bind_pureM_ok h
  obtain ⟨pfl, c₉, h⟩ := bind_pureM_ok h
  svm_peel_ext_all h
  have pinned : readPubkey s (AccountView.keyPtr pfl) = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) ∧
      readPubkey s (AccountView.keyPtr ammCtx) = readPubkey s (AccountView.dataPtr pfl + PflOff.matcherCtx) ∧
      s.readU8 (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.paused) = 1 := by
    clear h
    exact ⟨by with_reducible assumption, by with_reducible assumption, by with_reducible assumption⟩
  refine ⟨n, vault, ix, prog, ammCtx, dex, mkt, victim, feeTok, mint, dexVault, tokProg, pfl, hp, c₁, c₂, c₃, c₄,
    c₅, c₆, c₇, c₈, c₉, pinned.1, pinned.2.1, pinned.2.2, ?_⟩
  suffices hCap : imOf (AccountView.dataPtr pfl) t ≤ equityOf (AccountView.dataPtr pfl) t / 10 from
    ⟨hCap, fun payout hPay => pv_hysteresis_half_equity_withdrawal_headroom _ _ payout hCap hPay⟩
  repeat skipStep h
  branch h
  all_goals (iterate 3 skipStep h)
  all_goals branch h
  all_goals repeat skipStep h
  all_goals obtain ⟨_, h⟩ := countersJoin h
  all_goals exact entryCapTail h

/-! ## 4. Queued exit as a sovereign exit game, with inventory -/

/-- A vault LP holding `mine` of `S` shares against realized capital `cash`, open IM `im`, not yet queued. -/
def vaultLp (cash S mine im : Nat) : Lp := ⟨.idle, 0, cash, 0, S, mine, 0, im, 0⟩

/-- Other LPs' ledger steps are admissible environment moves: they satisfy the no-dilution rely. -/
theorem vault_step_admissible {s : Lp} {q : Pool} (h : VaultStep ⟨s.cash, s.shares, 0, 0⟩ q)
    (hS : 0 < s.shares) (hLock : s.mine < q.shares) : Env s { s with cash := q.nav, shares := q.shares } :=
  ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ => hLock⟩,
    fun _ => (vault_step_no_dilution h hS).2.1⟩

/-- **Queued exit fairness, sovereign exit with inventory.** For an LP with `mine < S` shares on a vault
    with exit delay `delay` and ANY open inventory `im`: the request locks `floor(mine * cash / S)` as
    cap, an exit play exists, and EVERY play of `delay + 3` or more turns (request, one attempt per
    delay slot, at most one reducing fill to clear IM below the `20%` gate, withdraw) ends withdrawn
    after at most that many charged attempts, paying at least the starting pro-rata NAV floor
    `floor(mine * cash / S)` and at most the cap, under the value rely `PromiseLpExitGame.Env`. -/
theorem vault_sovereign_exit_game (delay cash S mine im : Nat) (hMine : mine < S) :
    (attempt delay (vaultLp cash S mine im)).cap = mine * cash / S ∧
    (∃ z cost, Play (game delay) (vaultLp cash S mine im) (delay + 3) z cost) ∧
    ∀ {z : Lp} {n cost : Nat}, Play (game delay) (vaultLp cash S mine im) n z cost → delay + 3 ≤ n →
      z.phase = .done ∧ cost ≤ n ∧ mine * cash / S ≤ z.paid ∧ z.paid ≤ z.cap :=
  ⟨rfl, queued_exit_bounded_and_fair delay (s := vaultLp cash S mine im) ⟨fun _ => hMine, nofun⟩ rfl⟩

/-- **Sovereign exit is bounded even under realized losses.** Against `ProgressEnv` alone (any `loss` of
    realized capital between attempts is admissible, first conjunct) an exit play exists and EVERY play
    of `delay + 3` or more turns ends withdrawn within that many attempts, paying at most the cap. No floor. -/
theorem vault_sovereign_exit_bounded_under_losses (delay cash S mine im : Nat) (hMine : mine < S) :
    (∀ loss, ProgressEnv (vaultLp cash S mine im) (vaultLp (cash - loss) S mine im)) ∧
    (∃ z cost, Play (progressGame delay) (vaultLp cash S mine im) (delay + 3) z cost) ∧
    ∀ {z : Lp} {n cost : Nat}, Play (progressGame delay) (vaultLp cash S mine im) n z cost → delay + 3 ≤ n →
      z.phase = .done ∧ cost ≤ n ∧ z.paid ≤ z.cap :=
  ⟨fun loss => progressEnv_of_loss (s := vaultLp cash S mine im) ⟨fun _ => hMine, nofun⟩ (cash - loss) 0,
    queued_exit_bounded_under_losses delay (s := vaultLp cash S mine im) ⟨fun _ => hMine, nofun⟩ rfl⟩

/-! ## 5. Non-vacuous witnesses -/

/-- A concrete ledger trace: deposit `500`, queue, withdraw `600` shares for `300`. -/
theorem vault_ledger_witness : AbstractTrace VaultStep ⟨1_000, 2_000, 0, 0⟩ ⟨1_200, 2_400, 500, 300⟩ :=
  .step (.step (.step (.refl _) (.deposit ⟨1_000, 2_000, 0, 0⟩ 500 (by decide) (by decide)))
    (.queue ⟨1_500, 3_000, 500, 0⟩)) (.withdraw ⟨1_500, 3_000, 500, 0⟩ 600 300 (by decide) (by decide))

/-- A concrete sovereign exit (`delay = 1`) with inventory: open IM `300` fails the gate
    (`300 > (1000 - 250) / 5`), one reducing fill clears it, and the LP is paid `250` after exactly
    `delay + 3 = 4` attempts, so the attempt bound is tight. -/
theorem vault_exit_witness :
    Play (game 1) (vaultLp 1_000 2_000 500 300) 4 ⟨.done, 0, 750, 0, 1_500, 0, 250, 0, 250⟩ 4 :=
  play_quiet (by decide) ⟨by decide, by decide⟩ <| play_quiet (by decide) ⟨by decide, by decide⟩ <|
    play_quiet (by decide) ⟨by decide, by decide⟩ <| play_quiet (by decide) ⟨by decide, by decide⟩ (.stop _ 0 rfl)

end Percolator.Verify.PromiseVaultLp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultLp."
