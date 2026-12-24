/-
  Companions.EarnTranche (v12, v10: on a vault without a withdraw delay, the only kind that takes deposits, every ticket is
  paid by itself with its owner's signature, `directExit`: request, wait `withdrawDelay` slots, collect. No batch, and nobody
  else can start, price or delay an exit. All that is said below about launches, batches and settled queues is for the
  tranches that already sit on a vault with a delay, which can only pay out; v7: no PV queue, `requireNoQueue`; v5: council lean-earn-r4, a change of approach; v4 = lean-earn-r3, v3 = r2, v2 = r1)
  Senior/junior Earn tranches with fungible SPL share mints over Toly's UNMODIFIED
  `Percolator.PercolatorVault` (percolator-lean d8dee78 + lean-svm 4adb202), written in the style of
  his companions (zero admin after init, client pre-created program-owned accounts that sign their own
  initialisation, PDA authority `["etrn", cfg, bump]`, raw CPIs, pure `Nat` model + theorems in the file).

  What this program is: the TRANCHE PDA is the depositor and receipt owner of ONE PercolatorVault receipt
  (PV owner = depositor signer, PV:1262, 1283-1287; the receipt account signs its first deposit, PV:1279).
  Users hold SPL tranche shares; the PV receipt is owned by the tranche PDA (row D1.pv-receipt-owner).

  Waterfall (the RC rule, `vault_lp_v18.rs:80` `tranche_split`): with `C` the senior claim and `NAV` the value of the
  tranche's PV shares that are NOT owned by open exit tickets (`navNat`),
      senior value = min(NAV, C),   junior value = NAV - senior value.
  In the model `C` changes at these events (rows D2.claim-equals-deposit, E1.gain-bumps-senior-claim-prorata, G1.recovery-no-bump): a senior deposit or cancel (+ the NAV it adds), a senior request (- its pro-rata
  claim `floor(s*C/S)`), and a GAIN crystallisation at `Sync`: `C += floor(floor(gain * C_live / hw) * seniorTargetBps / 10^4)`
  with `C_live = floor(C * (S - dead) / S)` (dead shares earn no bump).

  Share classes: the class share count is `S = SPL supply + dead`, re-read from the live mints by the instructions that
  prices a class. An external SPL Burn is a donation to the class; it does not freeze it (rows F1.cancel-after-burn, F1.ledger-after-cancel).

  Exits (v5, council lean-earn-r4; one rule replaces v3/v4's five):
  `RequestExit` IS the exit. The user's shares leave the class at the fresh synced class price (the moment the owner
  picks), and their value `v` is converted at PV's live price into `b = floor(v*T/cap)` PV shares that belong to the
  ticket (`tktPv += b`; the tranche NAV no longer counts them). From then on a ticket is exactly a PercolatorVault
  position held through the tranche's receipt: `LaunchBatch` asks PV for exactly the open tickets' PV shares (only in
  the deterministic launch windows `slot % launchEvery < launchWindow`, so the snapshot moment is confined to the window (the slot inside it is the launcher's choice: r4 #4, DISCLOSED)), and
  `CompleteExit` burns the ticket's own shares and pays the owner exactly what PV pays for them (`min(live, snapshot)`,
  PV:894-905), checked to the atom; the tranche NAV cannot fall (`complete_nav_mono`). Anyone may complete a ticket in
  full only when PV pays its snapshot cap (the most it will ever pay); below it (a dip), with PV delay 0, or in part, the
  owner signs, as PV lets a receipt's owner time a withdrawal. `CancelExit` (not while the ticket's shares are in
  PV's queue) is a re-deposit of the ticket's PV shares at the class price, under the deposit rules (whole tranche,
  junior cover). `CloseBatch` cancels the PV request once every eligible ticket is done, or once `U + exitWindow` has passed unless the open queue forfeits (1115)
  (an unpaid ticket rides the next batch). v10: deposits only in the first `launchWindow` slots of a cycle (`deposit_never_blocks`).
  Per holder (model: `run5_mono`, `holder_value_mono`): no holder's value per unit falls when another holder deposits, requests, cancels or is paid.
  Handler: rows R4.no-transfer-all-steps, V6.X1b, V6.EX3 (within a few atoms of rounding).

  Instructions (1-byte opcode):
  0 InitTranche  1 Deposit  2 Sync  3 RequestExit  4 CompleteExit  5 CancelExit  6 LaunchBatch  7 CloseBatch  8 InitPins

  Errors 1000-1019 and 1100-1119, events 171-179 (specs/README.md; 1090-1099 is the launcher's, 141-149 BufferTranche's).
-/
import LeanSVM
import LeanSVM.Token2022
import Percolator.Layout
import Percolator.PercolatorVault

namespace Companions.EarnTranche

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Pure tranche model and proofs (0 `sorry`, 0 custom axioms)

All amounts are `Nat` quote atoms / shares. The runtime code below mirrors these functions step for step. The money
arithmetic is linked to `UInt64` (`bumpU`, `navU`, `strangerMayPayU` return exactly `bumpFreeNat`, `navNat`,
`strangerMayPay`: `*_spec`, via lean-svm's `mulDiv64_ok_spec`); the handlers apply them in the order of the `step5`
model (loads, stores, checked adds and CPIs are linked by structure and by the e2e, like Toly's `PercolatorVault`
model, PV:128-443; there is no whole-handler refinement theorem). -/

def BPS : Nat := 10_000

/-- Senior value: `min(NAV, C)` (RC `tranche_split`). -/
def seniorVal (nav claim : Nat) : Nat := min nav claim
/-- Junior value: the residual. -/
def juniorVal (nav claim : Nat) : Nat := nav - min nav claim

/-- **E1 (conservation)**: the two tranche values always add up to the NAV, for every `(NAV, C)`. -/
theorem tranche_conserves (nav claim : Nat) :
    seniorVal nav claim + juniorVal nav claim = nav := by
  unfold seniorVal juniorVal; omega

/-- **E2a (losses hit junior first)**: when NAV falls (same claim), senior value changes only after the junior
    value is 0, and a positive junior value implies the senior is whole. -/
theorem loss_senior_after_junior (nav0 nav1 claim : Nat) (h : nav1 ≤ nav0) :
    (seniorVal nav1 claim < seniorVal nav0 claim → juniorVal nav1 claim = 0) ∧
    (0 < juniorVal nav1 claim → seniorVal nav1 claim = claim ∧ seniorVal nav0 claim = claim) := by
  unfold seniorVal juniorVal; omega

/-- **E2a'**: the junior absorbs exactly `min(loss, junior)`, the senior only the excess. -/
theorem loss_split (nav loss claim : Nat) (h : loss ≤ nav) :
    juniorVal nav claim - juniorVal (nav - loss) claim ≤ loss ∧
    seniorVal nav claim - seniorVal (nav - loss) claim ≤ loss - (juniorVal nav claim - juniorVal (nav - loss) claim) := by
  unfold seniorVal juniorVal; omega

/-- Gain above the high-water mark (0 when NAV is at or below it). -/
def gainAbove (nav hw : Nat) : Nat := nav - hw

/-- v2 senior claim bump of one crystallisation: the senior's `bps` share of ITS pro-rata part `C / hw` of the gain
    above the high-water mark (two floors; the dust goes to the junior). `hw = 0` gives 0. -/
def claimBump (nav hw claim bps : Nat) : Nat := (gainAbove nav hw) * claim / hw * bps / BPS

/-- One `Sync` step on the stored state `(claim, hw)`: bump the claim only if a LIVE senior share exists
    (`live = seniorShares - seniorDead`, council r1 #4), and raise the high-water mark. -/
def syncSt (nav hw claim bps live : Nat) : Nat × Nat :=
  ((if live = 0 then claim else claim + claimBump nav hw claim bps), max hw nav)

/-- **E2b (pro-rata gains, council r1 #4)**: the senior's bump is at most its pro-rata part of the gain:
    `bump * hw ≤ gain * C`. A small senior gets a small bump. -/
theorem sync_bump_le_prorata (nav hw claim bps : Nat) (hb : bps ≤ BPS) :
    claimBump nav hw claim bps * hw ≤ gainAbove nav hw * claim := by
  unfold claimBump
  have h1 : gainAbove nav hw * claim / hw * bps / BPS ≤ gainAbove nav hw * claim / hw := by
    have hm : gainAbove nav hw * claim / hw * bps ≤ gainAbove nav hw * claim / hw * BPS := Nat.mul_le_mul_left _ hb
    have := Nat.div_le_div_right (c := BPS) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  have h2 : gainAbove nav hw * claim / hw * hw ≤ gainAbove nav hw * claim := Nat.div_mul_le_self _ _
  exact Nat.le_trans (Nat.mul_le_mul_right hw h1) h2

/-- The bump never exceeds the gain (given the invariant `C ≤ hw`). -/
theorem sync_bump_le_gain (nav hw claim bps : Nat) (hb : bps ≤ BPS) (hc : claim ≤ hw) :
    claimBump nav hw claim bps ≤ gainAbove nav hw := by
  have h := sync_bump_le_prorata nav hw claim bps hb
  rcases Nat.eq_zero_or_pos hw with h0 | hpos
  · subst h0; unfold claimBump; simp
  · have h3 : gainAbove nav hw * claim ≤ gainAbove nav hw * hw := Nat.mul_le_mul_left _ hc
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h h3) hpos

/-- **Junior gets at least its pro-rata share of every gain**: `(gain - bump) * hw ≥ gain * (hw - C)`. -/
theorem junior_gain_ge_prorata (nav hw claim bps : Nat) (hb : bps ≤ BPS) (hc : claim ≤ hw) :
    gainAbove nav hw * (hw - claim) ≤ (gainAbove nav hw - claimBump nav hw claim bps) * hw := by
  have h := sync_bump_le_prorata nav hw claim bps hb
  rw [Nat.mul_sub, Nat.sub_mul]
  have h4 : gainAbove nav hw * claim ≤ gainAbove nav hw * hw := Nat.mul_le_mul_left _ hc
  omega

/-- **Dead shares take no gain (council r1 #4)**: with no live senior share the claim is not bumped. -/
theorem sync_no_bump_dead_only (nav hw claim bps : Nat) :
    (syncSt nav hw claim bps 0).1 = claim := by
  unfold syncSt; simp

/-- **Sync invariants**: after a step the high-water mark is at least the NAV, and `claim ≤ hw` is preserved
    (so the senior claim stays at or below the high-water mark). -/
theorem sync_invariants (nav hw claim bps live : Nat) (hb : bps ≤ BPS) (hc : claim ≤ hw) :
    nav ≤ (syncSt nav hw claim bps live).2 ∧ (syncSt nav hw claim bps live).1 ≤ (syncSt nav hw claim bps live).2 := by
  have hbump := sync_bump_le_gain nav hw claim bps hb hc
  unfold syncSt gainAbove at *
  by_cases hs : live = 0
  · simp only [hs, ite_true]; omega
  · simp only [hs, ite_false]; omega

/-- **Crank-timing independence**: a second `Sync` at the same NAV changes nothing. -/
theorem sync_idempotent (nav hw claim bps live : Nat) :
    syncSt nav (syncSt nav hw claim bps live).2 (syncSt nav hw claim bps live).1 bps live =
      syncSt nav hw claim bps live := by
  unfold syncSt claimBump gainAbove
  have h1 : nav - max hw nav = 0 := by omega
  have h2 : max (max hw nav) nav = max hw nav := by omega
  by_cases hs : live = 0
  · simp [hs, h2]
  · simp [hs, h1, h2]

/-- **No double counting of a recovery**: while NAV is at or below the high-water mark the claim is unchanged. -/
theorem sync_no_bump_below_hw (nav hw claim bps live : Nat) (h : nav ≤ hw) :
    (syncSt nav hw claim bps live).1 = claim := by
  unfold syncSt claimBump gainAbove
  have : nav - hw = 0 := by omega
  by_cases hs : live = 0 <;> simp [hs, this]

/-! #### Multi-step: any sequence of syncs, deposits and exits (council r1 #7) -/

/-- One tranche event at the synced state. `sexit d` / `jexit d` = a ticket of that class paid out `d` (the measured
    pool NAV drop of `CompleteExit`). -/
inductive Ev where
  | sync (nav : Nat)
  | sdep (a : Nat)
  | jdep (a : Nat)
  | sexit (d : Nat)
  | jexit (d : Nat)

structure St where
  nav : Nat
  claim : Nat
  hw : Nat

/-- The program's state update of each event (runtime: `syncCfg`, `applyDeposit`, `handleCompleteExit`). -/
def step (bps live : Nat) (s : St) : Ev → St
  | .sync n  => ⟨n, (syncSt n s.hw s.claim bps live).1, (syncSt n s.hw s.claim bps live).2⟩
  | .sdep a  => ⟨s.nav + a, s.claim + a, s.hw + a⟩
  | .jdep a  => ⟨s.nav + a, s.claim, s.hw + a⟩
  | .sexit d => ⟨s.nav - d, s.claim - d, s.hw - d⟩
  | .jexit d => ⟨s.nav - d, s.claim, s.hw - d⟩

/-- The model's guard of each event: a deposit needs a whole tranche; an exit is capped at its class value (handler guards are covered by rows, not by this definition). -/
def guard (s : St) : Ev → Prop
  | .sync _  => True
  | .sdep _  => s.claim ≤ s.nav
  | .jdep _  => s.claim ≤ s.nav
  | .sexit d => d ≤ seniorVal s.nav s.claim
  | .jexit d => d ≤ juniorVal s.nav s.claim

def run (bps live : Nat) : St → List Ev → St
  | s, [] => s
  | s, e :: es => run bps live (step bps live s e) es

/-- Guards hold along a run. -/
def guarded (bps live : Nat) : St → List Ev → Prop
  | _, [] => True
  | s, e :: es => guard s e ∧ guarded bps live (step bps live s e) es

def Inv (s : St) : Prop := s.claim ≤ s.hw ∧ s.nav ≤ s.hw

theorem step_inv (bps live : Nat) (hb : bps ≤ BPS) (s : St) (e : Ev) (hi : Inv s) (hg : guard s e) :
    Inv (step bps live s e) := by
  unfold Inv at *
  cases e with
  | sync n =>
    have := sync_invariants n s.hw s.claim bps live hb hi.1
    exact ⟨this.2, this.1⟩
  | sdep a => simp only [step]; omega
  | jdep a => simp only [step]; omega
  | sexit d => simp only [step, guard, seniorVal] at *; omega
  | jexit d => simp only [step, guard, juniorVal] at *; omega

/-- **Invariants over ANY guarded sequence** of syncs, deposits and exits: `C ≤ hw` and `NAV ≤ hw` (so E1 and the
    bump bound apply at every step). -/
theorem run_inv (bps live : Nat) (hb : bps ≤ BPS) : ∀ (es : List Ev) (s : St), Inv s → guarded bps live s es →
    Inv (run bps live s es)
  | [], _, hi, _ => hi
  | e :: es, s, hi, hg => run_inv bps live hb es (step bps live s e) (step_inv bps live hb s e hi hg.1) hg.2

/-- No senior flow in a list of events. -/
def noSeniorFlow : List Ev → Prop
  | [] => True
  | .sdep _ :: es => False ∧ noSeniorFlow es
  | .sexit _ :: es => False ∧ noSeniorFlow es
  | _ :: es => noSeniorFlow es

/-- **Seniors protected across exit windows (council r1 #3)**: over ANY guarded sequence of syncs, junior deposits and
    junior exits (completed junior tickets included), the senior claim never falls, so the senior value at the end is at
    least `min(NAV_end, C_start)`: seniors lose only what NAV falls below their own claim, i.e. after the junior is gone. -/
theorem seniors_protected_run (bps live : Nat) : ∀ (es : List Ev) (s : St), noSeniorFlow es →
    s.claim ≤ (run bps live s es).claim ∧
    min (run bps live s es).nav s.claim ≤ seniorVal (run bps live s es).nav (run bps live s es).claim
  | [], s, _ => by simp [run, seniorVal]
  | e :: es, s, h => by
    cases e with
    | sync n =>
      have ih := seniors_protected_run bps live es (step bps live s (.sync n)) (by simpa [noSeniorFlow] using h)
      have hc : s.claim ≤ (step bps live s (.sync n)).claim := by
        simp only [step, syncSt]; split <;> omega
      simp only [run, seniorVal] at ih ⊢; omega
    | jdep a =>
      have ih := seniors_protected_run bps live es (step bps live s (.jdep a)) (by simpa [noSeniorFlow] using h)
      simp only [run, step, seniorVal] at ih ⊢; omega
    | jexit d =>
      have ih := seniors_protected_run bps live es (step bps live s (.jexit d)) (by simpa [noSeniorFlow] using h)
      simp only [run, step, seniorVal] at ih ⊢; omega
    | sdep a => exact absurd h (by simp [noSeniorFlow])
    | sexit d => exact absurd h (by simp [noSeniorFlow])

/-! #### Share pricing (E3, no dilution) — class level, floor rounding in favour of existing holders -/

/-- Shares minted for `a` into a class of `S` shares and value `V` (`V > 0`, `S > 0`): `floor(a*S/V)`. -/
def mintNat (a S V : Nat) : Nat := a * S / V

/-- Class claim of `s` of `S` shares at class value `V`: `floor(s*V/S)`. -/
def exitNat (s S V : Nat) : Nat := s * V / S

/-- **E3 (deposit, no dilution)**: after adding `a` of value and minting `mintNat a S V` shares, value per share
    does not fall: `V * (S + m) ≤ (V + a) * S`. -/
theorem mint_no_dilution (a S V : Nat) (_hV : 0 < V) :
    V * (S + mintNat a S V) ≤ (V + a) * S := by
  unfold mintNat
  have h : V * (a * S / V) ≤ a * S := Nat.mul_div_le (a * S) V
  calc V * (S + a * S / V) = V * S + V * (a * S / V) := Nat.mul_add _ _ _
    _ ≤ V * S + a * S := Nat.add_le_add_left h _
    _ = (V + a) * S := by rw [Nat.add_mul]

/-- A class never pays out more than it holds. -/
theorem exit_le_value (s S V : Nat) (hs : s ≤ S) (hS : 0 < S) : exitNat s S V ≤ V := by
  unfold exitNat
  have hm : s * V ≤ S * V := Nat.mul_le_mul_right V hs
  have := Nat.div_le_div_right (c := S) hm
  rwa [Nat.mul_div_cancel_left _ hS] at this

/-- **E3 (exit, no dilution)**: removing `s ≤ S` shares and at most `d ≤ exitNat s S V` of value leaves the remaining
    holders' value per share non-decreasing: `V * (S - s) ≤ (V - d) * S`. -/
theorem exit_no_dilution (s S V d : Nat) (hs : s ≤ S) (_hS : 0 < S) (hd : d ≤ exitNat s S V) :
    V * (S - s) ≤ (V - d) * S := by
  unfold exitNat at hd
  have hq : s * V / S * S ≤ s * V := Nat.div_mul_le_self _ _
  have hdS : d * S ≤ s * V := Nat.le_trans (Nat.mul_le_mul_right S hd) hq
  rw [Nat.mul_sub, Nat.sub_mul]
  have h2 : s * V = V * s := Nat.mul_comm _ _
  have h4 : S * V = V * S := Nat.mul_comm _ _
  have h5 : V * s ≤ V * S := Nat.mul_le_mul_left V hs
  omega

/-- **E3 (cross-class)**: a senior deposit of `a` (NAV and claim both rise by `a`) leaves the junior value
    unchanged, for every `(NAV, C)`. -/
theorem senior_deposit_junior_unchanged (nav claim a : Nat) :
    juniorVal (nav + a) (claim + a) = juniorVal nav claim := by
  unfold juniorVal; omega

/-- A junior deposit of `a` (NAV rises, claim fixed) leaves the senior value unchanged when the tranche is whole
    (`claim ≤ NAV`, the model's guard for deposits). -/
theorem junior_deposit_senior_unchanged (nav claim a : Nat) (h : claim ≤ nav) :
    seniorVal (nav + a) claim = seniorVal nav claim := by
  unfold seniorVal; omega

/-- **Senior ticket completion (council r1 #3)**: paying a senior ticket `d ≤ senior value` lowers NAV and the claim by
    `d`; the junior value is exactly unchanged (healthy or impaired). -/
theorem senior_complete_junior_unchanged (nav claim d : Nat) (h : d ≤ seniorVal nav claim) :
    juniorVal (nav - d) (claim - d) = juniorVal nav claim := by
  unfold juniorVal; unfold seniorVal at h; omega

/-- ... and the senior value falls by exactly `d`, so with `d ≤ exitNat s S Vs` the remaining seniors' value per share
    does not fall (`exit_no_dilution`). -/
theorem senior_complete_value (nav claim d : Nat) (h : d ≤ seniorVal nav claim) :
    seniorVal (nav - d) (claim - d) = seniorVal nav claim - d := by
  unfold seniorVal at *; omega

/-- **Junior ticket completion**: paying a junior ticket `d ≤ junior value` leaves the senior value unchanged and lowers
    the junior value by exactly `d`. -/
theorem junior_complete_senior_unchanged (nav claim d : Nat) (h : d ≤ juniorVal nav claim) :
    seniorVal (nav - d) claim = seniorVal nav claim ∧ juniorVal (nav - d) claim = juniorVal nav claim - d := by
  unfold seniorVal juniorVal at *; omega

/-- **E4 (solvency)**: for ANY set of holders of one class with `Σ shares ≤ S`, the sum of all exit claims is at
    most the class value. This is Toly's `pv_sum_withdrawals_solvent` (PV:419) instantiated at the class. -/
theorem exit_sum_solvent (S V : Nat) (xs : List Nat) (hsum : xs.sum ≤ S) :
    (xs.map (fun b => PercolatorVault.pvWithdrawPayoutNat b S V)).sum ≤ V :=
  PercolatorVault.pv_sum_withdrawals_solvent S V xs hsum

theorem exitNat_eq_pv (s S V : Nat) (hS : S ≠ 0) :
    exitNat s S V = PercolatorVault.pvWithdrawPayoutNat s S V := by
  unfold exitNat PercolatorVault.pvWithdrawPayoutNat; simp [hS]

/-- PV shares burned for a payout target `t`: `b = floor(t * T / cap)` (T = PV totalShares, cap = PV realized capital). -/
def pvSharesFor (q T cap : Nat) : Nat := q * T / cap

/-- **E4 (ticket)**: the PV value of the burned shares never exceeds the target: `floor(b*cap/T) ≤ t`. -/
theorem ticket_value_le_claim (q T cap : Nat) (hT : 0 < T) (_hcap : 0 < cap) :
    pvSharesFor q T cap * cap / T ≤ q := by
  unfold pvSharesFor
  have h1 : q * T / cap * cap ≤ q * T := Nat.div_mul_le_self _ _
  have := Nat.div_le_div_right (c := T) h1
  rwa [Nat.mul_div_cancel _ hT] at this

/-- **E3 (ticket)**: burning the `b` PV shares lowers the pool NAV `floor(R*cap/T)` by at most the target `t`. -/
theorem ticket_pool_charge_le_claim (R q T cap : Nat) (hT : 0 < T) (_hcap : 0 < cap)
    (hp : pvSharesFor q T cap ≤ R) :
    R * cap / T ≤ (R - pvSharesFor q T cap) * cap / T + q := by
  have h1 : pvSharesFor q T cap * cap ≤ q * T := Nat.div_mul_le_self _ _
  have h2 : R * cap = (R - pvSharesFor q T cap) * cap + pvSharesFor q T cap * cap := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hp]
  have h3 : R * cap ≤ (R - pvSharesFor q T cap) * cap + q * T := by omega
  have h4 := Nat.div_le_div_right (c := T) h3
  rwa [Nat.add_mul_div_right _ _ hT] at h4

/-- **External burns are donations (council r1 #1)**: pricing from the live supply `S - b` after `b` units were burned
    never lowers the value of anyone else's `x` shares. -/
theorem burn_is_donation (x S b V : Nat) (hb : b ≤ S) (hx : x ≤ S - b) :
    exitNat x S V ≤ exitNat x (S - b) V := by
  unfold exitNat
  rcases Nat.eq_zero_or_pos (S - b) with h0 | hpos
  · have : x = 0 := by omega
    subst this; simp
  · exact Nat.div_le_div_left (by omega) hpos

/-! #### Exit batches and the PV lockup (E5, council r1 #2 / #5) -/

/-- Batch unlock: `U = max(launch + max(pvDelay, wd), max(lastDep + lockup, lastDep + 1))`. -/
def batchUnlock (launch pvDelay wd lastDep lockup : Nat) : Nat :=
  max (launch + max pvDelay wd) (max (lastDep + lockup) (lastDep + 1))

/-- **E5**: a batch unlocks only after both delays, after PV's lockup of the last deposit before the launch, and
    strictly after that deposit's slot (PV:1392-1396). -/
theorem batch_unlock_ge (launch pvDelay wd lastDep lockup : Nat) :
    launch + pvDelay ≤ batchUnlock launch pvDelay wd lastDep lockup ∧
    launch + wd ≤ batchUnlock launch pvDelay wd lastDep lockup ∧
    lastDep + lockup ≤ batchUnlock launch pvDelay wd lastDep lockup ∧
    lastDep < batchUnlock launch pvDelay wd lastDep lockup := by
  unfold batchUnlock; omega

/-- The unlock is bounded by the launch: `U ≤ launch + max(max(pvDelay, wd), max(lockup, 1))` (no third party can
    move it: it is fixed at launch from on-chain parameters). -/
theorem batch_unlock_bound (launch pvDelay wd lastDep lockup : Nat) (h : lastDep ≤ launch) :
    batchUnlock launch pvDelay wd lastDep lockup ≤ launch + max (max pvDelay wd) (max lockup 1) := by
  unfold batchUnlock; omega

/-- **Exit-time arithmetic (model only)**: if a ticket is requested at slot `r` while an earlier batch (launched at `l0 ≤ r`) is open,
    and the next batch launches by `U0 + W + 1`, then its unlock is `U1 ≤ r + 2*M + W + 1` with
    `M = max(max(pvDelay, wd), max(lockup, 1))`. The hypotheses are not guaranteed by the handlers: `CloseBatch` is refused at
    expiry while the queue forfeits (1115), a launch needs its window, a spot Sync and symmetric NAV (1105, 1114),
    and PV's IM exit gate can refuse a payment. No completion time bound is claimed. -/
theorem exit_time_bounded (r l0 U0 W M l1 U1 : Nat) (hl0 : l0 ≤ r) (hU0 : U0 ≤ l0 + M) (hl1 : l1 ≤ U0 + W + 1)
    (hU1 : U1 ≤ l1 + M) : U1 ≤ r + 2 * M + W + 1 := by
  omega

/-! #### Junior cover (`juniorMinBps`) -/

/-- `ceil(x * bps / 10^4)`. -/
def ceilBps (x bps : Nat) : Nat := (x * bps + (BPS - 1)) / BPS

/-- The cover check: the junior value must be at least `ceil(C * minBps / 10^4)`. -/
def coverOk (vj claim minBps : Nat) : Bool := decide (ceilBps claim minBps ≤ vj)

/-- The cover check is sound: it implies `vj * 10^4 ≥ claim * minBps`. -/
theorem cover_ok_sound (vj claim minBps : Nat) (h : coverOk vj claim minBps = true) :
    claim * minBps ≤ vj * BPS := by
  unfold coverOk ceilBps at h
  have h' : (claim * minBps + (BPS - 1)) / BPS ≤ vj := of_decide_eq_true h
  have h2 : claim * minBps + (BPS - 1) < (vj + 1) * BPS := by
    have := (Nat.div_lt_iff_lt_mul (by decide : 0 < BPS)).mp (Nat.lt_succ_of_le h')
    exact this
  unfold BPS at *
  omega

/-! #### PercolatorVault's queued-withdrawal rule (PV:894-905), which a v5 ticket gets exactly

PV snapshots `exitCap = floor(req * cap / T)` at `RequestWithdrawVault` (PV:1610-1619) and pays a burn of `b` queued
shares `min(floor(b*cap/T), floor(b*exitCap/pending))` (PV:894-902, 1423-1427): upside frozen at the request, downside
live; a partial burn keeps the snapshot per share for the rest (PV:937-940). -/
/-- PV's payout for burning `b` of the `P` queued shares with snapshot `E` (`snap`: PV delay > 0; with delay 0 PV pays
    the live value only, PV:924-925). -/
def pvPayNat (snap : Bool) (b T cap P E : Nat) : Nat :=
  if snap then min (b * cap / T) (b * E / P) else b * cap / T

/-- **PV partial withdraws keep the snapshot price** (PV:937-940): after burning `b ≤ P` queued shares the rest keeps at
    least the snapshot value per share, so the order in which tickets complete does not matter. -/
theorem pv_partial_snapshot_monotone (b P E : Nat) (hb : b ≤ P) :
    E * (P - b) ≤ (E - b * E / P) * P := by
  rcases Nat.eq_zero_or_pos P with h0 | hP
  · subst h0; simp
  · have h1 : b * E / P * P ≤ b * E := Nat.div_mul_le_self _ _
    have h2 : b * E ≤ P * E := Nat.mul_le_mul_right _ hb
    have h3 : b * E / P ≤ E := by
      have := Nat.div_le_div_right (c := P) h2
      rwa [Nat.mul_div_cancel_left _ hP] at this
    rw [Nat.mul_sub, Nat.sub_mul]
    have h4 : E * b = b * E := Nat.mul_comm _ _
    have h5 : E * P = P * E := Nat.mul_comm _ _
    omega

/-- The bump base: the claim of the live senior shares `S - dead - pend` (v5: `pend = 0`; dead shares take no bump, council r1 #4). -/
def freeLive (ss sd pend : Nat) : Nat := ss - sd - pend

def bumpFreeNat (gain hw claim bps ss sd pend : Nat) : Nat :=
  if freeLive ss sd pend = 0 then 0 else gain * (claim * freeLive ss sd pend / ss) / hw * bps / BPS

def syncSt3 (nav hw claim bps ss sd pend : Nat) : Nat × Nat :=
  (claim + bumpFreeNat (gainAbove nav hw) hw claim bps ss sd pend, max hw nav)

/-- With no live senior share (only dead ones) a gain does not bump the claim. -/
theorem sync3_no_bump_all_ticketed (nav hw claim bps ss sd pend : Nat) (h : ss ≤ sd + pend) :
    (syncSt3 nav hw claim bps ss sd pend).1 = claim := by
  unfold syncSt3 bumpFreeNat freeLive
  have : ss - sd - pend = 0 := by omega
  simp [this]

theorem claim_free_le (claim ss sd pend : Nat) : claim * freeLive ss sd pend / ss ≤ claim := by
  unfold freeLive
  rcases Nat.eq_zero_or_pos ss with h0 | hpos
  · subst h0; simp
  · have : claim * (ss - sd - pend) ≤ claim * ss := Nat.mul_le_mul_left _ (by omega)
    have := Nat.div_le_div_right (c := ss) this
    rwa [Nat.mul_div_cancel _ hpos] at this

/-- **r2 #2**: the bump is at most the free seniors' pro-rata part of the gain: `bump * hw ≤ gain * C_free`. -/
theorem bump3_le_free_prorata (gain hw claim bps ss sd pend : Nat) (hb : bps ≤ BPS) :
    bumpFreeNat gain hw claim bps ss sd pend * hw ≤ gain * (claim * freeLive ss sd pend / ss) := by
  unfold bumpFreeNat
  split
  · simp
  · have := sync_bump_le_prorata (gain + hw) hw (claim * freeLive ss sd pend / ss) bps hb
    unfold claimBump gainAbove at this
    have e : gain + hw - hw = gain := by omega
    rwa [e] at this

theorem bump3_le_gain (gain hw claim bps ss sd pend : Nat) (hb : bps ≤ BPS) (hc : claim ≤ hw) :
    bumpFreeNat gain hw claim bps ss sd pend ≤ gain := by
  have h := bump3_le_free_prorata gain hw claim bps ss sd pend hb
  have hf := claim_free_le claim ss sd pend
  rcases Nat.eq_zero_or_pos hw with h0 | hpos
  · subst h0; unfold bumpFreeNat; split <;> simp
  · have h3 : gain * (claim * freeLive ss sd pend / ss) ≤ gain * hw :=
      Nat.mul_le_mul_left _ (Nat.le_trans hf hc)
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h h3) hpos

/-! #### v5 (council lean-earn-r4): an exit ticket leaves its class at the request and holds its own PV shares

v3/v4 kept a ticket's shares in its class and capped its payout at the request claim `q`. The r3/r4 findings centred on
that split: the gain bump was sized on the free shares but priced into all shares (so a cancel or a deposit could move
it between holders), and PV's snapshot forfeit landed on whoever was in the pool. v5 removes the split. `RequestExit`
IS the exit: the shares' class value at the request (`sExitVal` / `jExitVal`, at the fresh synced price, at the moment
the owner picks) is converted at PV's live price into `b = pvSharesFor v T cap` PV shares that belong to the ticket
(`cfg.tktPv += b`), and the shares leave the class (senior: the claim falls by `sExitClaim`). The tranche NAV is
`navNat R B cap T = floor((R - B) * cap / T)` with `B` = the PV shares of all open tickets: from the request on no class
holds any part of a ticket and the ticket holds nothing of the classes. A ticket is then exactly a PercolatorVault
position: it is paid what PV pays for burning its `b` shares (PV:894-905, `min(live, snapshot)`), and no one else's
value moves when it is paid (`complete_nav_mono`). `CancelExit` is a re-deposit of the ticket's PV shares at the class
price (the deposit rules). The per-holder statement over any sequence is `run5_mono` / `holder_value_mono`. -/

/-- Tranche NAV: the PV value of the receipt's shares that are NOT owned by open tickets. -/
def navNat (R B cap T : Nat) : Nat := (R - B) * cap / T

/-- Senior request: value of `s` of the `S` senior shares at `min(NAV, C)`, and the claim they take out of `C`. -/
def sExitVal (s S nav C : Nat) : Nat := s * seniorVal nav C / S
def sExitClaim (s S C : Nat) : Nat := s * C / S
/-- Junior request: value of `s` of the `Sj` junior shares. -/
def jExitVal (s Sj nav C : Nat) : Nat := s * juniorVal nav C / Sj

/-- Converting a request value `v` into `pvSharesFor v T cap` PV shares takes at most `v` out of the tranche NAV. -/
theorem request_nav_drop_le (R B v cap T : Nat) (hT : 0 < T) (hcap : 0 < cap) (hb : B + pvSharesFor v T cap ≤ R) :
    navNat R B cap T ≤ navNat R (B + pvSharesFor v T cap) cap T + v := by
  unfold navNat
  have h := ticket_pool_charge_le_claim (R - B) v T cap hT hcap (by omega)
  have e : R - (B + pvSharesFor v T cap) = R - B - pvSharesFor v T cap := by omega
  rw [e]; exact h

/-- Floors are monotone in the ratio: `x / T ≤ y / T'` whenever `x * T' ≤ y * T`. -/
theorem div_le_div_of_cross (x y T T' : Nat) (hT : 0 < T) (hT' : 0 < T') (h : x * T' ≤ y * T) : x / T ≤ y / T' := by
  apply (Nat.le_div_iff_mul_le hT').mpr
  have h1 : x / T * T ≤ x := Nat.div_mul_le_self _ _
  have h2 : x / T * T * T' ≤ x * T' := Nat.mul_le_mul_right _ h1
  have h3 : x / T * T' * T ≤ y * T := by
    calc x / T * T' * T = x / T * T * T' := Nat.mul_right_comm _ _ _
      _ ≤ x * T' := h2
      _ ≤ y * T := h
  exact Nat.le_of_mul_le_mul_right h3 hT

/-- **Completion, PV side**: PV pays at most the live value of the `x` burned shares (`paid * T ≤ x * cap`, true of
    `min(live, snapshot)`), so PV's price per share does not fall: `cap * (T - x) ≤ (cap - paid) * T`. -/
theorem pv_price_mono (cap T x paid : Nat) (hx : x ≤ T) (hp : paid * T ≤ x * cap) :
    cap * (T - x) ≤ (cap - paid) * T := by
  rw [Nat.mul_sub, Nat.sub_mul]
  have h1 : cap * x ≤ cap * T := Nat.mul_le_mul_left _ hx
  have h2 : x * cap = cap * x := Nat.mul_comm _ _
  omega

/-- ... so any holding of `y` PV shares (another ticket, or the tranche's own `R - B`) is worth at least as much after. -/
theorem pv_value_mono (y cap T x paid : Nat) (hT : 0 < T) (hxT : x < T) (hp : paid * T ≤ x * cap) :
    y * cap / T ≤ y * (cap - paid) / (T - x) := by
  apply div_le_div_of_cross _ _ _ _ hT (by omega)
  have := pv_price_mono cap T x paid (by omega) hp
  calc y * cap * (T - x) = y * (cap * (T - x)) := Nat.mul_assoc _ _ _
    _ ≤ y * ((cap - paid) * T) := Nat.mul_le_mul_left _ this
    _ = y * (cap - paid) * T := (Nat.mul_assoc _ _ _).symm

/-- **r4 #3 (completion leaves the tranche whole)**: burning `x` of the tickets' PV shares for `paid ≤ live` leaves the
    tranche NAV at least where it was (the receipt and the ticket total both lose `x`; PV's price does not fall). No class
    pays any part of a ticket's PV forfeit: there is none to pay. -/
theorem complete_nav_mono (R B cap T x paid : Nat) (hT : 0 < T) (hxT : x < T) (hxB : x ≤ B) (hBR : B ≤ R)
    (hp : paid * T ≤ x * cap) :
    navNat R B cap T ≤ navNat (R - x) (B - x) (cap - paid) (T - x) := by
  unfold navNat
  have e : R - x - (B - x) = R - B := by omega
  rw [e]; exact pv_value_mono (R - B) cap T x paid hT hxT hp

/-- **r4 #1/#2, senior request**: taking `d ≤ sExitVal` out of the NAV and `sExitClaim` out of the claim leaves every
    other senior's value per share and the junior class value at least where they were, healthy (`C ≤ NAV`) or
    impaired. Nothing to reverse later: the requester's shares have left the class, at the class price. -/
theorem sreq_others (s S nav C d : Nat) (hs : s < S) (hd : d ≤ sExitVal s S nav C) :
    seniorVal nav C * (S - s) ≤ seniorVal (nav - d) (C - sExitClaim s S C) * S ∧
    juniorVal nav C ≤ juniorVal (nav - d) (C - sExitClaim s S C) := by
  have hS : 0 < S := by omega
  have hc := exit_no_dilution s S C (s * C / S) (Nat.le_of_lt hs) hS (by unfold exitNat; exact Nat.le_refl _)
  have hcC : s * C / S ≤ C := exit_le_value s S C (Nat.le_of_lt hs) hS
  unfold sExitClaim
  unfold sExitVal at hd
  by_cases h : C ≤ nav
  · have e1 : seniorVal nav C = C := by unfold seniorVal; omega
    rw [e1] at hd
    have e2 : seniorVal (nav - d) (C - s * C / S) = C - s * C / S := by unfold seniorVal; omega
    rw [e1, e2]
    exact ⟨hc, by unfold juniorVal; omega⟩
  · have e1 : seniorVal nav C = nav := by unfold seniorVal; omega
    rw [e1] at hd
    have hn := exit_no_dilution s S nav d (Nat.le_of_lt hs) hS (by unfold exitNat; exact hd)
    have hv : s * nav / S ≤ nav := exit_le_value s S nav (Nat.le_of_lt hs) hS
    rw [e1]
    refine ⟨?_, by unfold juniorVal; omega⟩
    have hm : nav * (S - s) ≤ C * (S - s) := Nat.mul_le_mul_right _ (by omega)
    unfold seniorVal
    rcases Nat.le_total (nav - d) (C - s * C / S) with hh | hh
    · rw [Nat.min_eq_left hh]; exact hn
    · rw [Nat.min_eq_right hh]; omega

/-- **Junior request**: the senior value is unchanged and every other junior's value per share does not fall. -/
theorem jreq_others (s Sj nav C d : Nat) (hs : s < Sj) (hd : d ≤ jExitVal s Sj nav C) :
    seniorVal (nav - d) C = seniorVal nav C ∧
    juniorVal nav C * (Sj - s) ≤ juniorVal (nav - d) C * Sj := by
  have hS : 0 < Sj := by omega
  unfold jExitVal at hd
  have hv : s * juniorVal nav C / Sj ≤ juniorVal nav C := exit_le_value s Sj _ (Nat.le_of_lt hs) hS
  have hn := exit_no_dilution s Sj (juniorVal nav C) d (Nat.le_of_lt hs) hS (by unfold exitNat; exact hd)
  have hdj : d ≤ juniorVal nav C := Nat.le_trans hd hv
  have e : juniorVal (nav - d) C = juniorVal nav C - d := by unfold juniorVal at *; omega
  refine ⟨by unfold seniorVal; unfold juniorVal at hdj; omega, by rw [e]; exact hn⟩

/-- **Who may pay a ticket (r4 #4 / r3 #2; v6: council r5 + PORT-B expiry observation)**: anyone, exactly when PV pays
    the burn its snapshot cap (`capLim ≤ live`), in full or in part: that cap is the most PV will EVER pay for these
    shares (`min live' capLim ≤ capLim` for every later `live'`), so a stranger's timing cannot cost the owner anything
    (upstream Op 9, 14c4c52, lets anyone settle a matured queue the same way). Below the cap (a dip; PV delay 0 = live
    value only) only the owner may settle: no outsider picks a dip for the owner (r3 #2). With a launch at the class
    price of the launch slot there is no separate request value to protect (v6). -/
def strangerMayPay (snap : Bool) (live capLim : Nat) : Bool :=
  snap && decide (capLim ≤ live)

theorem stranger_pays_cap (snap : Bool) (live capLim live' : Nat) (h : strangerMayPay snap live capLim = true) :
    min live capLim = capLim ∧ min live' capLim ≤ min live capLim := by
  unfold strangerMayPay at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, h1⟩ := h
  exact ⟨by omega, by omega⟩

/- **The posPnl launch rule (v6f, PROD-023 after council r7)**: `Sync(spot)` AND `LaunchBatch` each need symmetric NAV
    (`navDep == totCap`: no unrealised posPnl; PV's deposit rule PV:1299-1305) in every slot, at every PV delay (1114).
    v6e let the window's last slot launch with posPnl unrealised; council r7 showed two value moves from that (the
    juniors' posPnl to outside PV LPs; a senior paid above its launch claim after an expiry close and a relaunch), so it
    was reverted to v6d's Sync rule. v6f adds the same check in LaunchBatch: posPnl that appears after a separate
    symmetric Sync(spot) in the same slot (r7 #7, A4) is refused too. Cost: no launch while posPnl is unrealised, with
    no time bound. Handler evidence only (e2e rows); no theorem covers this rule. -/

/-- **CompleteExit's payout gate (v6d; PORT-B + self-attack 2 dust freeze)**: a burn must pay at least 1 atom, EXCEPT a
    whole dust ticket under PV's snapshot cap (`capLim = 0`): PV pays it 0 at any later price (PV:894-905), and PV
    burns zero-payout dust (Issue #59, PV:1342-1345), so anyone may burn it for 0. Without this a 1-share ticket
    (`capLim = 0`) after a gain (`live > exitCap`) could neither be completed (1016) nor closed (1115): the batch stayed open (rows DF1-DF4, RED on v6c).
    v8 (council track-programs-r3, Risk): the same without a PV delay, where the cap is the live value: after a loss a whole ticket worth
    0 atoms can be closed for 0. Only by its owner (`strangerMayPay` is false there): the value may come back. -/
def completeGate (_snap : Bool) (live capLim : Nat) (full : Bool) : Bool :=
  decide (0 < min live capLim) || (decide (capLim = 0) && full)

/-- **No frozen batch (v6d)**: with PV's snapshot cap on (`snap`), for an open queue `pend` with payout cap `exitCap`,
    EITHER CloseBatch's forfeit guard passes (`floor(pend*cap/T) ≤ exitCap`, no 1115), OR every ticket (`0 < x ≤ pend`)
    may be paid by anyone (`strangerMayPay`) and passes the payout gate as a whole burn (`completeGate`, no 1016). So
    neither the forfeit guard (1115) nor the payout gate (1016) pins a ticket, however small (model-level, assuming PV honours the payment;
    PV's IM exit gate, PV:1342-1345, can still refuse one and is not covered; CloseBatch before expiry is refused regardless, 1104). -/
theorem batch_resolvable (pend exitCap cap T x : Nat) (hT : 0 < T) (hp : 0 < pend) :
    pend * cap / T ≤ exitCap ∨
    (strangerMayPay true (x * cap / T) (x * exitCap / pend) = true ∧
     completeGate true (x * cap / T) (x * exitCap / pend) true = true) := by
  by_cases h : pend * cap / T ≤ exitCap
  · exact Or.inl h
  · right
    have h1 : (exitCap + 1) * T ≤ pend * cap := (Nat.le_div_iff_mul_le hT).mp (by omega)
    have h2 : x * exitCap / pend ≤ x * cap / T := by
      apply (Nat.le_div_iff_mul_le hT).mpr
      have hq : x * exitCap / pend * pend ≤ x * exitCap := Nat.div_mul_le_self _ _
      have h3 : x * exitCap / pend * pend * T ≤ x * cap * pend := by
        calc x * exitCap / pend * pend * T ≤ x * exitCap * T := Nat.mul_le_mul_right _ hq
          _ = x * (exitCap * T) := by rw [Nat.mul_assoc]
          _ ≤ x * (pend * cap) :=
              Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) h1)
          _ = x * cap * pend := by rw [Nat.mul_comm pend cap, Nat.mul_assoc]
      have h4 : x * exitCap / pend * T * pend ≤ x * cap * pend := by
        rw [Nat.mul_right_comm]; exact h3
      exact Nat.le_of_mul_le_mul_right h4 hp
    refine ⟨?_, ?_⟩
    · unfold strangerMayPay; simp [h2]
    · unfold completeGate
      by_cases hc : x * exitCap / pend = 0
      · simp [hc]
      · have : 0 < min (x * cap / T) (x * exitCap / pend) := by
          rw [Nat.min_eq_right h2]; exact Nat.pos_of_ne_zero hc
        simp [this]

/-! #### v5 multi-holder model (council r3 #5 / r4 #5: no free parameters, impairment, both classes, PV price) -/

/-- PV: total shares `T`, total capital `cap`. Tranche: receipt shares `R`, of which `B` belong to open tickets; senior
    claim `C`, class counts `S` (senior) and `Sj` (junior), dead shares included. -/
structure St5 where
  R : Nat
  B : Nat
  cap : Nat
  T : Nat
  C : Nat
  S : Nat
  Sj : Nat

def St5.nav (s : St5) : Nat := navNat s.R s.B s.cap s.T

/-- The holder-initiated events (market moves and `Sync` bumps are the pro-rata gain/loss rule itself; `LaunchBatch`
    and `CloseBatch` are not events of this v5 model; the v6 launch is `launch_projects` below). -/
inductive Ev5 where
  | sreq (x : Nat)           -- senior RequestExit of `x` shares
  | jreq (x : Nat)           -- junior RequestExit
  | done (x paid : Nat)      -- CompleteExit: `x` ticket PV shares burned, PV paid `paid`
  | sdep (k a m : Nat)       -- senior Deposit: PV mints `k` shares for `a`; the class mints `m` for the NAV rise
  | jdep (k a m : Nat)       -- junior Deposit
  | sback (x m : Nat)        -- senior CancelExit: the ticket's `x` PV shares come back, the class mints `m`
  | jback (x m : Nat)        -- junior CancelExit

def step5 (st : St5) : Ev5 → St5
  | .sreq x => { st with B := st.B + pvSharesFor (sExitVal x st.S st.nav st.C) st.T st.cap,
                         C := st.C - sExitClaim x st.S st.C, S := st.S - x }
  | .jreq x => { st with B := st.B + pvSharesFor (jExitVal x st.Sj st.nav st.C) st.T st.cap, Sj := st.Sj - x }
  | .done x paid => { st with R := st.R - x, B := st.B - x, T := st.T - x, cap := st.cap - paid }
  | .sdep k a m => { st with R := st.R + k, T := st.T + k, cap := st.cap + a,
                             C := st.C + (navNat (st.R + k) st.B (st.cap + a) (st.T + k) - st.nav), S := st.S + m }
  | .jdep k a m => { st with R := st.R + k, T := st.T + k, cap := st.cap + a, Sj := st.Sj + m }
  | .sback x m => { st with B := st.B - x, C := st.C + (navNat st.R (st.B - x) st.cap st.T - st.nav), S := st.S + m }
  | .jback x m => { st with B := st.B - x, Sj := st.Sj + m }

/-- The program's guards (runtime: `handleRequestExit` / `handleCompleteExit` / `applyDeposit` / `handleCancelExit`):
    a request takes live shares (`x < S`) and fits the receipt; a completion burns ticket shares for which the model ASSUMES PV pays at most live
    value (PV:894-905); a deposit or cancel needs a whole tranche, a non-diluting PV mint, a NAV rise and a floor mint. -/
def guard5 (st : St5) : Ev5 → Prop
  | .sreq x => 0 < st.cap ∧ x < st.S ∧ st.B + pvSharesFor (sExitVal x st.S st.nav st.C) st.T st.cap ≤ st.R
  | .jreq x => 0 < st.cap ∧ x < st.Sj ∧ st.B + pvSharesFor (jExitVal x st.Sj st.nav st.C) st.T st.cap ≤ st.R
  | .done x paid => x ≤ st.B ∧ x < st.T ∧ paid * st.T ≤ x * st.cap
  | .sdep k a m => st.C ≤ st.nav ∧ k * st.cap ≤ a * st.T ∧ st.nav ≤ navNat (st.R + k) st.B (st.cap + a) (st.T + k) ∧
      m * st.C ≤ (navNat (st.R + k) st.B (st.cap + a) (st.T + k) - st.nav) * st.S
  | .jdep k a m => st.C ≤ st.nav ∧ k * st.cap ≤ a * st.T ∧ st.nav ≤ navNat (st.R + k) st.B (st.cap + a) (st.T + k) ∧
      m * juniorVal st.nav st.C ≤ (navNat (st.R + k) st.B (st.cap + a) (st.T + k) - st.nav) * st.Sj
  | .sback x m => st.C ≤ st.nav ∧ x ≤ st.B ∧ st.nav ≤ navNat st.R (st.B - x) st.cap st.T ∧
      m * st.C ≤ (navNat st.R (st.B - x) st.cap st.T - st.nav) * st.S
  | .jback x m => st.C ≤ st.nav ∧ x ≤ st.B ∧ st.nav ≤ navNat st.R (st.B - x) st.cap st.T ∧
      m * juniorVal st.nav st.C ≤ (navNat st.R (st.B - x) st.cap st.T - st.nav) * st.Sj

def Inv5 (st : St5) : Prop := st.B ≤ st.R ∧ 0 < st.T ∧ 0 < st.S ∧ 0 < st.Sj

/-- The three per-unit prices a holder's value is made of in this model: PV's price (tickets, and the tranche NAV), the senior
    value per senior share, the junior value per junior share. `Mono5 a b`: none of them fell from `a` to `b`. -/
def Mono5 (a b : St5) : Prop :=
  a.cap * b.T ≤ b.cap * a.T ∧
  seniorVal a.nav a.C * b.S ≤ seniorVal b.nav b.C * a.S ∧
  juniorVal a.nav a.C * b.Sj ≤ juniorVal b.nav b.C * a.Sj

theorem step5_inv (st : St5) (e : Ev5) (hi : Inv5 st) (hg : guard5 st e) : Inv5 (step5 st e) := by
  unfold Inv5 at *
  obtain ⟨h1, h2, h3, h4⟩ := hi
  cases e with
  | sreq x => simp only [step5, guard5] at *; omega
  | jreq x => simp only [step5, guard5] at *; omega
  | done x paid => simp only [step5, guard5] at *; omega
  | sdep k a m => simp only [step5] at *; omega
  | jdep k a m => simp only [step5] at *; omega
  | sback x m => simp only [step5, guard5] at *; omega
  | jback x m => simp only [step5, guard5] at *; omega

/-- A flow in of `f` (deposit or cancel) into the senior class at a whole tranche, minting `m` with `m * C ≤ f * S`:
    seniors keep their value per share, the junior value is unchanged. -/
theorem sin_mono (nav nav' C S m : Nat) (hw : C ≤ nav) (hn : nav ≤ nav') (hm : m * C ≤ (nav' - nav) * S) :
    seniorVal nav C * (S + m) ≤ seniorVal nav' (C + (nav' - nav)) * S ∧
    juniorVal nav C ≤ juniorVal nav' (C + (nav' - nav)) := by
  have e1 : seniorVal nav C = C := by unfold seniorVal; omega
  have e2 : seniorVal nav' (C + (nav' - nav)) = C + (nav' - nav) := by unfold seniorVal; omega
  rw [e1, e2]
  refine ⟨?_, by unfold juniorVal; omega⟩
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm C m]
  omega

/-- ... into the junior class: the senior value is unchanged, juniors keep their value per share. -/
theorem jin_mono (nav nav' C Sj m : Nat) (hw : C ≤ nav) (hn : nav ≤ nav') (hm : m * juniorVal nav C ≤ (nav' - nav) * Sj) :
    seniorVal nav C = seniorVal nav' C ∧ juniorVal nav C * (Sj + m) ≤ juniorVal nav' C * Sj := by
  have e2 : juniorVal nav' C = juniorVal nav C + (nav' - nav) := by unfold juniorVal; omega
  refine ⟨by unfold seniorVal; omega, ?_⟩
  rw [e2, Nat.mul_add, Nat.add_mul, Nat.mul_comm (juniorVal nav C) m]
  omega

theorem sv_mono (nav nav' C : Nat) (h : nav ≤ nav') : seniorVal nav C ≤ seniorVal nav' C := by unfold seniorVal; omega
theorem jv_mono (nav nav' C : Nat) (h : nav ≤ nav') : juniorVal nav C ≤ juniorVal nav' C := by unfold juniorVal; omega

/-- **No transfers between holders, one step**: every holder-initiated event leaves PV's price, the senior value per
    share and the junior value per share at least where they were. So, in the model, a holder who does not act does not lose value per share to
    one who does (deposit, request, cancel, completion; launch is `slaunch_no_transfer` / `jlaunch_no_transfer`), in either class, healthy or impaired.
    Handler: rows R4.no-transfer-all-steps, V6.X1b, V6.EX3 (within a few atoms of rounding). -/
theorem step5_mono (st : St5) (e : Ev5) (hi : Inv5 st) (hg : guard5 st e) : Mono5 st (step5 st e) := by
  obtain ⟨hBR, hT, hS, hSj⟩ := hi
  unfold Mono5
  cases e with
  | sreq x =>
    obtain ⟨hcap, hx, hb⟩ := hg
    have hd := request_nav_drop_le st.R st.B (sExitVal x st.S st.nav st.C) st.cap st.T hT hcap hb
    simp only [step5, St5.nav] at hd hb ⊢
    generalize hN : navNat st.R st.B st.cap st.T = N at *
    generalize hn' : navNat st.R (st.B + pvSharesFor (sExitVal x st.S N st.C) st.T st.cap) st.cap st.T = n' at *
    have hle : n' ≤ N := by
      rw [← hn', ← hN]; unfold navNat
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have ho := sreq_others x st.S N st.C (N - n') hx (by omega)
    have e : N - (N - n') = n' := by omega
    rw [e] at ho
    exact ⟨Nat.le_refl _, ho.1, Nat.mul_le_mul_right _ ho.2⟩
  | jreq x =>
    obtain ⟨hcap, hx, hb⟩ := hg
    have hd := request_nav_drop_le st.R st.B (jExitVal x st.Sj st.nav st.C) st.cap st.T hT hcap hb
    simp only [step5, St5.nav] at hd hb ⊢
    generalize hN : navNat st.R st.B st.cap st.T = N at *
    generalize hn' : navNat st.R (st.B + pvSharesFor (jExitVal x st.Sj N st.C) st.T st.cap) st.cap st.T = n' at *
    have hle : n' ≤ N := by
      rw [← hn', ← hN]; unfold navNat
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have ho := jreq_others x st.Sj N st.C (N - n') hx (by omega)
    have e : N - (N - n') = n' := by omega
    rw [e] at ho
    exact ⟨Nat.le_refl _, Nat.le_of_eq (by rw [ho.1]), ho.2⟩
  | done x paid =>
    obtain ⟨hxB, hxT, hp⟩ := hg
    have hn := complete_nav_mono st.R st.B st.cap st.T x paid hT hxT hxB hBR hp
    simp only [step5, St5.nav] at hn ⊢
    exact ⟨pv_price_mono st.cap st.T x paid (by omega) hp, Nat.mul_le_mul_right _ (sv_mono _ _ _ hn),
      Nat.mul_le_mul_right _ (jv_mono _ _ _ hn)⟩
  | sdep k a m =>
    obtain ⟨hw, hk, hn, hm⟩ := hg
    have h := sin_mono st.nav (navNat (st.R + k) st.B (st.cap + a) (st.T + k)) st.C st.S m hw hn hm
    simp only [step5, St5.nav] at h ⊢
    refine ⟨?_, h.1, Nat.mul_le_mul_right _ h.2⟩
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm st.cap k]; omega
  | jdep k a m =>
    obtain ⟨hw, hk, hn, hm⟩ := hg
    have h := jin_mono st.nav (navNat (st.R + k) st.B (st.cap + a) (st.T + k)) st.C st.Sj m hw hn hm
    simp only [step5, St5.nav] at h ⊢
    refine ⟨?_, Nat.le_of_eq (by rw [← h.1]), h.2⟩
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm st.cap k]; omega
  | sback x m =>
    obtain ⟨hw, hx, hn, hm⟩ := hg
    have h := sin_mono st.nav (navNat st.R (st.B - x) st.cap st.T) st.C st.S m hw hn hm
    simp only [step5, St5.nav] at h ⊢
    exact ⟨Nat.le_refl _, h.1, Nat.mul_le_mul_right _ h.2⟩
  | jback x m =>
    obtain ⟨hw, hx, hn, hm⟩ := hg
    have h := jin_mono st.nav (navNat st.R (st.B - x) st.cap st.T) st.C st.Sj m hw hn hm
    simp only [step5, St5.nav] at h ⊢
    exact ⟨Nat.le_refl _, Nat.le_of_eq (by rw [← h.1]), h.2⟩

def run5 : St5 → List Ev5 → St5
  | st, [] => st
  | st, e :: es => run5 (step5 st e) es

def guarded5 : St5 → List Ev5 → Prop
  | _, [] => True
  | st, e :: es => guard5 st e ∧ guarded5 (step5 st e) es

/-- Cross-multiplied ratios chain: `a/A ≤ b/B ≤ c/C` (with `B > 0`) gives `a/A ≤ c/C`. -/
theorem ratio_trans (a A b B c C : Nat) (hB : 0 < B) (h1 : a * B ≤ b * A) (h2 : b * C ≤ c * B) : a * C ≤ c * A := by
  refine Nat.le_of_mul_le_mul_left ?_ hB
  calc B * (a * C) = (a * B) * C := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (b * A) * C := Nat.mul_le_mul_right _ h1
    _ = (b * C) * A := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (c * B) * A := Nat.mul_le_mul_right _ h2
    _ = B * (c * A) := by simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem mono5_refl (st : St5) : Mono5 st st := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- **No transfers between holders, any sequence (the r4 property)**: over ANY guarded sequence of deposits, requests,
    cancels and completions (in any order, by anyone, healthy or impaired), PV's price, the senior value per share and
    the junior value per share never fall. -/
theorem run5_mono : ∀ (es : List Ev5) (st : St5), Inv5 st → guarded5 st es → Mono5 st (run5 st es)
  | [], st, _, _ => mono5_refl st
  | e :: es, st, hi, hg => by
    have h1 := step5_mono st e hi hg.1
    have hi' := step5_inv st e hi hg.1
    have h2 := run5_mono es (step5 st e) hi' hg.2
    obtain ⟨_, hT', hS', hSj'⟩ := hi'
    obtain ⟨a1, a2, a3⟩ := h1
    obtain ⟨b1, b2, b3⟩ := h2
    simp only [run5]
    exact ⟨ratio_trans _ _ _ _ _ _ hT' a1 b1, ratio_trans _ _ _ _ _ _ hS' a2 b2, ratio_trans _ _ _ _ _ _ hSj' a3 b3⟩

/-- **Per holder**: a holder of `y` senior shares, `y` junior shares, or a ticket of `y` PV shares who takes no action
    across a guarded sequence of other holders' actions ends with at least the value it started with. -/
theorem holder_value_mono (es : List Ev5) (st : St5) (hi : Inv5 st) (hg : guarded5 st es) (y : Nat) :
    y * st.cap / st.T ≤ y * (run5 st es).cap / (run5 st es).T ∧
    y * seniorVal st.nav st.C / st.S ≤ y * seniorVal (run5 st es).nav (run5 st es).C / (run5 st es).S ∧
    y * juniorVal st.nav st.C / st.Sj ≤ y * juniorVal (run5 st es).nav (run5 st es).C / (run5 st es).Sj := by
  have hm := run5_mono es st hi hg
  have hi' : Inv5 (run5 st es) := by
    clear hm
    induction es generalizing st with
    | nil => exact hi
    | cons e es ih => exact ih (step5 st e) (step5_inv st e hi hg.1) hg.2
  obtain ⟨_, hT, hS, hSj⟩ := hi
  obtain ⟨_, hT', hS', hSj'⟩ := hi'
  obtain ⟨m1, m2, m3⟩ := hm
  have k : ∀ (u U v V : Nat), u * V ≤ v * U → y * u * V ≤ y * v * U := fun u U v V h => by
    calc y * u * V = y * (u * V) := Nat.mul_assoc _ _ _
      _ ≤ y * (v * U) := Nat.mul_le_mul_left _ h
      _ = y * v * U := (Nat.mul_assoc _ _ _).symm
  exact ⟨div_le_div_of_cross _ _ _ _ hT hT' (k _ _ _ _ m1), div_le_div_of_cross _ _ _ _ hS hS' (k _ _ _ _ m2),
    div_le_div_of_cross _ _ _ _ hSj hSj' (k _ _ _ _ m3)⟩

/-! #### v6 (council lean-earn-r5): forward-priced exits

v5 priced an exit at the request (a moment the holder picks) and let `CancelExit` undo it at the class price, so a holder
could switch between class exposure and plain PV exposure around a price move (r5 veto: request -> move -> cancel).
v6: `RequestExit` only ESCROWS the shares (`pS` / `pJ`, still counted in the class `S` / `Sj`); `CancelExit` returns them,
and only before the launch; `LaunchBatch` (a scheduled window; the slot inside it is the launcher's choice) prices each class's whole pending group at
the class price of that slot (the v5 request conversion, `sExitVal` / `jExitVal`, applied to the group), and from then on
the group is PV shares (`B`) and cannot be cancelled. The model has market moves and `Sync` (the r5 attacker's point:
`Ev5` had none). Theorems: `toggle_noop_S` / `toggle_noop_J` (a request and a later cancel, with ANY market moves, syncs,
deposits, completions and other holders' requests / cancels / launches of the other class in between, leave every field
of the model state, hence every model price and holder value, exactly as without them; model-level, handler: rows TL1/TG1/TA1), `launch_projects` (a launch is the
v5 request of the whole group, so `step5_mono` / `run5_mono` apply: no holder pays for another's launch). -/

structure St6 where
  R : Nat
  B : Nat
  cap : Nat
  T : Nat
  C : Nat
  S : Nat
  Sj : Nat
  pS : Nat   -- escrowed senior ticket shares (inside S)
  pJ : Nat   -- escrowed junior ticket shares (inside Sj)
  hw : Nat

def St6.nav (s : St6) : Nat := navNat s.R s.B s.cap s.T

/-- v6 bump: with a live senior share, the senior's `bps` share of its pro-rata part `C / hw` of the gain, sized on the
    WHOLE claim (each live senior share then gets exactly its pro-rata target; r5 LOW: v5 removed the dead shares twice);
    no bump with only dead senior shares (council r1 #4). -/
def bump6Nat (gain hw claim bps ss sd : Nat) : Nat :=
  if ss ≤ sd then 0 else gain * claim / hw * bps / BPS

theorem bump6_le_prorata (gain hw claim bps ss sd : Nat) (hb : bps ≤ BPS) :
    bump6Nat gain hw claim bps ss sd * hw ≤ gain * claim := by
  unfold bump6Nat
  split
  · simp
  · have := sync_bump_le_prorata (gain + hw) hw claim bps hb
    unfold claimBump gainAbove at this
    have e : gain + hw - hw = gain := by omega
    rwa [e] at this

/-- The events: market moves, Sync, the holder ops and the scheduled launch of each class's pending group. -/
inductive Ev6 where
  | mkt (cap : Nat)            -- PV's capital moves to `cap` (a gain or a loss of the vault)
  | sync (bps dead : Nat)      -- Sync: crystallise the senior bump, raise the high-water mark
  | sreq (x : Nat)             -- senior RequestExit: escrow x shares
  | jreq (x : Nat)
  | scan (x : Nat)             -- senior CancelExit of an unlaunched ticket of x shares
  | jcan (x : Nat)
  | slaunch                    -- LaunchBatch, senior group: the pending shares leave at the class price
  | jlaunch
  | done (x paid : Nat)        -- CompleteExit: x ticket PV shares burned, PV paid `paid`
  | sdep (k a m : Nat)         -- senior Deposit (PV mints k for a, the class mints m)
  | jdep (k a m : Nat)

def step6 (st : St6) : Ev6 → St6
  | .mkt c => { st with cap := c }
  | .sync bps dead => { st with C := st.C + bump6Nat (gainAbove st.nav st.hw) st.hw st.C bps st.S dead,
                                hw := max st.hw st.nav }
  | .sreq x => { st with pS := st.pS + x }
  | .jreq x => { st with pJ := st.pJ + x }
  | .scan x => { st with pS := st.pS - x }
  | .jcan x => { st with pJ := st.pJ - x }
  | .slaunch => { st with B := st.B + pvSharesFor (sExitVal st.pS st.S st.nav st.C) st.T st.cap,
                          C := st.C - sExitClaim st.pS st.S st.C, S := st.S - st.pS, pS := 0,
                          hw := st.hw - (st.nav - navNat st.R (st.B + pvSharesFor (sExitVal st.pS st.S st.nav st.C) st.T st.cap) st.cap st.T) }
  | .jlaunch => { st with B := st.B + pvSharesFor (jExitVal st.pJ st.Sj st.nav st.C) st.T st.cap,
                          Sj := st.Sj - st.pJ, pJ := 0,
                          hw := st.hw - (st.nav - navNat st.R (st.B + pvSharesFor (jExitVal st.pJ st.Sj st.nav st.C) st.T st.cap) st.cap st.T) }
  | .done x paid => { st with R := st.R - x, B := st.B - x, T := st.T - x, cap := st.cap - paid }
  | .sdep k a m => { st with R := st.R + k, T := st.T + k, cap := st.cap + a,
                             C := st.C + (navNat (st.R + k) st.B (st.cap + a) (st.T + k) - st.nav), S := st.S + m,
                             hw := st.hw + (navNat (st.R + k) st.B (st.cap + a) (st.T + k) - st.nav) }
  | .jdep k a m => { st with R := st.R + k, T := st.T + k, cap := st.cap + a, Sj := st.Sj + m,
                             hw := st.hw + (navNat (st.R + k) st.B (st.cap + a) (st.T + k) - st.nav) }

def run6 : St6 → List Ev6 → St6
  | st, [] => st
  | st, e :: es => run6 (step6 st e) es

/-- The same state with `x` more escrowed senior / junior shares. -/
def shiftS (x : Nat) (st : St6) : St6 := { st with pS := st.pS + x }
def shiftJ (x : Nat) (st : St6) : St6 := { st with pJ := st.pJ + x }

/-- A path with no senior launch and no senior cancel larger than the escrow at that point. -/
def okS : St6 → List Ev6 → Prop
  | _, [] => True
  | _, .slaunch :: _ => False
  | st, .scan y :: es => y ≤ st.pS ∧ okS (step6 st (.scan y)) es
  | st, e :: es => okS (step6 st e) es

def okJ : St6 → List Ev6 → Prop
  | _, [] => True
  | _, .jlaunch :: _ => False
  | st, .jcan y :: es => y ≤ st.pJ ∧ okJ (step6 st (.jcan y)) es
  | st, e :: es => okJ (step6 st e) es

theorem step6_shiftS (x : Nat) (st : St6) (e : Ev6) (hl : e ≠ .slaunch) (hc : ∀ y, e = .scan y → y ≤ st.pS) :
    step6 (shiftS x st) e = shiftS x (step6 st e) := by
  cases e with
  | scan y =>
    have := hc y rfl
    simp only [step6, shiftS, St6.mk.injEq, true_and, and_true]; omega
  | slaunch => exact absurd rfl hl
  | _ => simp [step6, shiftS, St6.nav] <;> omega

theorem step6_shiftJ (x : Nat) (st : St6) (e : Ev6) (hl : e ≠ .jlaunch) (hc : ∀ y, e = .jcan y → y ≤ st.pJ) :
    step6 (shiftJ x st) e = shiftJ x (step6 st e) := by
  cases e with
  | jcan y =>
    have := hc y rfl
    simp only [step6, shiftJ, St6.mk.injEq, true_and, and_true]; omega
  | jlaunch => exact absurd rfl hl
  | _ => simp [step6, shiftJ, St6.nav] <;> omega

/-- **The toggle path, at every point (r5 veto)**: after a senior request of `x` shares, along ANY path with no senior
    launch (market moves, syncs, deposits, completions, junior launches, other holders' requests and cancels), the state
    is the state of the same path without the request, with `x` more shares in escrow, and nothing else different. Every
    price (`navNat`, `C`, `S`, `Sj`, `cap`, `T`, `hw`) and so every holder's value (escrowed shares count as the
    requester's own) is identical at every point. -/
theorem toggle_path_S (x : Nat) : ∀ (es : List Ev6) (st : St6), okS st es →
    run6 (shiftS x st) es = shiftS x (run6 st es)
  | [], _, _ => rfl
  | e :: es, st, h => by
    have hl : e ≠ .slaunch := by intro he; subst he; simp [okS] at h
    have hc : ∀ y, e = .scan y → y ≤ st.pS := by intro y he; subst he; exact h.1
    have h' : okS (step6 st e) es := by
      cases e <;> simp_all [okS]
    simp only [run6]
    rw [step6_shiftS x st e hl hc]
    exact toggle_path_S x es (step6 st e) h'

theorem toggle_path_J (x : Nat) : ∀ (es : List Ev6) (st : St6), okJ st es →
    run6 (shiftJ x st) es = shiftJ x (run6 st es)
  | [], _, _ => rfl
  | e :: es, st, h => by
    have hl : e ≠ .jlaunch := by intro he; subst he; simp [okJ] at h
    have hc : ∀ y, e = .jcan y → y ≤ st.pJ := by intro y he; subst he; exact h.1
    have h' : okJ (step6 st e) es := by
      cases e <;> simp_all [okJ]
    simp only [run6]
    rw [step6_shiftJ x st e hl hc]
    exact toggle_path_J x es (step6 st e) h'

theorem run6_append (st : St6) (es fs : List Ev6) : run6 st (es ++ fs) = run6 (run6 st es) fs := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih => exact ih (step6 st e)

/-- **No toggle (r5 veto), senior**: `request x; es; cancel x` ends in exactly the state of `es` alone, for every path
    `es` with no senior launch in between. So a holder who requests, watches any price move (or a pending gain realise),
    and cancels ends in the same model state as without the request (model-level only; the handler attack is covered by rows TL1/TG1/TA1). -/
theorem toggle_noop_S (x : Nat) (es : List Ev6) (st : St6) (h : okS st es) :
    run6 st (.sreq x :: es ++ [.scan x]) = run6 st es := by
  have e1 : run6 st (.sreq x :: es ++ [.scan x]) = step6 (run6 (step6 st (.sreq x)) es) (.scan x) := by
    show run6 (step6 st (.sreq x)) (es ++ [.scan x]) = _
    rw [run6_append]; rfl
  have e2 : step6 st (.sreq x) = shiftS x st := rfl
  rw [e1, e2, toggle_path_S x es st h]
  simp [step6, shiftS]

theorem toggle_noop_J (x : Nat) (es : List Ev6) (st : St6) (h : okJ st es) :
    run6 st (.jreq x :: es ++ [.jcan x]) = run6 st es := by
  have e1 : run6 st (.jreq x :: es ++ [.jcan x]) = step6 (run6 (step6 st (.jreq x)) es) (.jcan x) := by
    show run6 (step6 st (.jreq x)) (es ++ [.jcan x]) = _
    rw [run6_append]; rfl
  have e2 : step6 st (.jreq x) = shiftJ x st := rfl
  rw [e1, e2, toggle_path_J x es st h]
  simp [step6, shiftJ]

/-- In the model the class prices do not depend on the escrow: a request or a cancel changes no price at the moment it happens either (model-level; handler: rows TL1/TG1/TA1). -/
theorem request_cancel_price_neutral (st : St6) (x : Nat) :
    (step6 st (.sreq x)).nav = st.nav ∧ (step6 st (.sreq x)).C = st.C ∧ (step6 st (.sreq x)).S = st.S ∧
    (step6 st (.jreq x)).nav = st.nav ∧ (step6 st (.jreq x)).Sj = st.Sj ∧
    (step6 st (.scan x)).nav = st.nav ∧ (step6 st (.scan x)).C = st.C ∧ (step6 st (.scan x)).S = st.S ∧
    (step6 st (.jcan x)).nav = st.nav ∧ (step6 st (.jcan x)).Sj = st.Sj := by
  simp [step6, St6.nav]

/-- The pool-level projection to the v5 model. -/
def toSt5 (st : St6) : St5 := ⟨st.R, st.B, st.cap, st.T, st.C, st.S, st.Sj⟩

/-- **A launch is the v5 request of the whole pending group, at the class price of the launch slot** (so the v5
    no-transfer theorems `step5_mono` / `run5_mono` / `holder_value_mono` cover it: no holder outside the group pays or
    receives anything at the launch); completions and deposits are the v5 events unchanged. -/
theorem launch_projects (st : St6) :
    toSt5 (step6 st .slaunch) = step5 (toSt5 st) (.sreq st.pS) ∧
    toSt5 (step6 st .jlaunch) = step5 (toSt5 st) (.jreq st.pJ) := by
  constructor <;> rfl

theorem flows_project (st : St6) (x paid k a m : Nat) :
    toSt5 (step6 st (.done x paid)) = step5 (toSt5 st) (.done x paid) ∧
    toSt5 (step6 st (.sdep k a m)) = step5 (toSt5 st) (.sdep k a m) ∧
    toSt5 (step6 st (.jdep k a m)) = step5 (toSt5 st) (.jdep k a m) := by
  refine ⟨rfl, rfl, rfl⟩

/-- **No transfer at a launch**: with the program's launch guards (`0 < cap`, the group is not the whole class, the PV
    shares fit the receipt), every remaining senior's value per share, every junior's value per share and PV's price
    are at least what they were. -/
theorem slaunch_no_transfer (st : St6) (hi : Inv5 (toSt5 st)) (hg : guard5 (toSt5 st) (.sreq st.pS)) :
    Mono5 (toSt5 st) (toSt5 (step6 st .slaunch)) := by
  rw [(launch_projects st).1]; exact step5_mono _ _ hi hg

theorem jlaunch_no_transfer (st : St6) (hi : Inv5 (toSt5 st)) (hg : guard5 (toSt5 st) (.jreq st.pJ)) :
    Mono5 (toSt5 st) (toSt5 (step6 st .jlaunch)) := by
  rw [(launch_projects st).2]; exact step5_mono _ _ hi hg

/-- **Partial junior launch (self-attack J1)**: when the whole junior group would break the cover, LaunchBatch launches
    only `l` of its `pJ` escrowed shares, pro rata over the group's tickets, and every ticket's rest goes back to its
    holder. That is exactly `jcan (pJ - l)` (the identity in the model: `toggle_noop_J`; handler: rows TL1/TG1/TA1, JP.partial-launch-exact) followed by the full launch
    of the remaining `l`, so it is the v5 junior request of `l` (and `jlaunch_no_transfer` applies to it). -/
theorem jpartial_projects (st : St6) (l : Nat) (hl : l ≤ st.pJ) :
    toSt5 (step6 (step6 st (.jcan (st.pJ - l))) .jlaunch) = step5 (toSt5 st) (.jreq l) := by
  have e : st.pJ - (st.pJ - l) = l := by omega
  simp only [step6, toSt5, step5, e, St6.nav, St5.nav]

/-- The junior room: launching at most `floor((vj - need) * Sj / vj)` junior shares takes at most `vj - need` of junior
    value at the junior price, so (the NAV falling by at most the launched value, `request_nav_drop_le`) the cover holds. -/
theorem jroom_le (vj need sj l : Nat) (hn : need ≤ vj) (hl : l ≤ (vj - need) * sj / vj) :
    l * vj / sj ≤ vj - need := by
  rcases Nat.eq_zero_or_pos vj with h0 | hv
  · subst h0; simp
  rcases Nat.eq_zero_or_pos sj with hs0 | hs
  · subst hs0; simp
  have h1 : l * vj ≤ (vj - need) * sj := by
    have := Nat.mul_le_mul_right vj hl
    exact Nat.le_trans this (Nat.div_mul_le_self _ _)
  exact (Nat.div_le_iff_le_mul_add_pred hs).2 (by
    have : (vj - need) * sj ≤ (vj - need) * sj + (sj - 1) := Nat.le_add_right _ _
    calc l * vj ≤ (vj - need) * sj := h1
      _ ≤ _ := by rw [Nat.mul_comm (vj - need) sj]; omega)

/-! #### v6 D3 (council r5 #3): the class prices include the open batch's forfeit (rows D3a, D3b)

While a batch is queued, the model takes PV to pay for its `pend` queued shares at most `payNow = min(floor(pend*cap/T), exitCap)` (an assumption read from PV:894-940) (delay
> 0; live value at delay 0), and the rest of their live value stays in PV, pro rata to every other PV share, the classes'
`R - B` included. v6 prices the classes as if the queue were settled now: `ancNavNat`. A depositor in the middle of a
batch pays for its part of that forfeit, so it takes none of the incumbents' (r5 #3: E took 9.98 of D's 30 USDC).
`anc_complete_mono`: paying any queued ticket (any part, PV's own payout and queue update, PV:894-940) never lowers it;
`anc_settle_le`: an external settle of the whole queue (upstream Op 9, PV pays at most `payNow`) never lowers it. -/

def payNowNat (snap : Bool) (pend cap T E : Nat) : Nat :=
  if snap then min (pend * cap / T) E else pend * cap / T

def ancNavNat (snap : Bool) (R B cap T pend E : Nat) : Nat :=
  (R - B) * (cap - payNowNat snap pend cap T E) / (T - pend)

theorem anc_no_queue (snap : Bool) (R B cap T E : Nat) : ancNavNat snap R B cap T 0 E = navNat R B cap T := by
  unfold ancNavNat payNowNat navNat; cases snap <;> simp

/-- PV's queue after burning `x` of `pend` queued shares (PV:928-941 `pvCommitExitQueue`): `(pend', exitCap')`. -/
def pvQueueAfter (x pend E : Nat) : Nat × Nat :=
  if pend ≤ x then (0, 0) else (pend - x, E - x * E / pend)

/-- The polynomial core of `live_rest_le` (with `pend = a + x`, `cap = c + p`, `T = pend + u`, `x*cap = p*T + e`). -/
theorem key_poly (a c p x u e : Nat) (H : x * c + x * p = p * a + p * x + p * u + e) :
    a * c * (a + x + u) ≤ (a * c + a * p + e) * (a + u) := by
  have H2 : a * (x * c + x * p) = a * (p * a + p * x + p * u + e) := by rw [H]
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] at H2 ⊢
  omega

/-- The uncapped core of `anc_complete_mono`: burning `x` of `pend` shares for their floored live value `p` leaves the
    floored live value of the rest at most `floor(pend*cap/T) - p`. -/
theorem live_rest_le (pend x cap T p : Nat) (hx : x ≤ pend) (hpT : pend ≤ T) (hxT : x < T) (hp : p * T ≤ x * cap) :
    p + (pend - x) * (cap - p) / (T - x) ≤ pend * cap / T := by
  have hTx : 0 < T - x := by omega
  have hT : 0 < T := by omega
  apply (Nat.le_div_iff_mul_le hT).mpr
  -- F := floor((pend-x)(cap-p)/(T-x)),  F*(T-x) ≤ (pend-x)(cap-p)
  generalize hF : (pend - x) * (cap - p) / (T - x) = F
  have hF1 : F * (T - x) ≤ (pend - x) * (cap - p) := by rw [← hF]; exact Nat.div_mul_le_self _ _
  -- (pend-x)(cap-p)T ≤ (pend*cap - p*T)(T-x)
  have hpc : p ≤ cap ∨ x = 0 := by
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · exact Or.inr h0
    · left
      have : p * T ≤ cap * T := by
        calc p * T ≤ x * cap := hp
          _ ≤ T * cap := Nat.mul_le_mul_right _ (by omega)
          _ = cap * T := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_right this hT
  have key : (pend - x) * (cap - p) * T ≤ (pend * cap - p * T) * (T - x) := by
    rcases hpc with hpc | hx0
    · obtain ⟨a, ha⟩ : ∃ a, pend = a + x := ⟨pend - x, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, cap = c + p := ⟨cap - p, by omega⟩
      obtain ⟨u, hu⟩ : ∃ u, T = a + x + u := ⟨T - pend, by omega⟩
      obtain ⟨e, he⟩ : ∃ e, x * cap = p * T + e := ⟨x * cap - p * T, by omega⟩
      subst ha hc hu
      have hx1 : a + x - x = a := by omega
      have hc1 : c + p - p = c := by omega
      have hT1 : a + x + u - x = a + u := by omega
      have hsub : (a + x) * (c + p) - p * (a + x + u) = a * c + a * p + e := by
        simp only [Nat.mul_add, Nat.add_mul] at he ⊢; omega
      rw [hx1, hc1, hT1, hsub]
      have H : x * c + x * p = p * a + p * x + p * u + e := by simp only [Nat.mul_add] at he; omega
      exact key_poly a c p x u e H
    · subst hx0
      have hp0 : p = 0 := by
        have : p * T ≤ 0 := by simpa using hp
        rcases Nat.eq_zero_or_pos p with h | h
        · exact h
        · exact absurd this (by have := Nat.mul_pos h hT; omega)
      subst hp0; simp
  have h7 : F * (T - x) * T ≤ (pend * cap - p * T) * (T - x) :=
    Nat.le_trans (Nat.mul_le_mul_right _ hF1) key
  have h8 : F * T * (T - x) ≤ (pend * cap - p * T) * (T - x) := by
    rwa [Nat.mul_right_comm] at h7
  have h9 : F * T ≤ pend * cap - p * T := Nat.le_of_mul_le_mul_right h8 hTx
  have h10 : p * T ≤ pend * cap := Nat.le_trans hp (Nat.mul_le_mul_right _ hx)
  rw [Nat.add_mul]; omega

/-- **D3, completion**: burning `x` queued shares (`x ≤ pend`), paid PV's own amount `pvPayNat` and followed by PV's
    queue update, never lowers the classes' anticipated NAV. -/
theorem anc_complete_mono (snap : Bool) (R B cap T pend E x : Nat) (hx : x ≤ pend) (hpB : pend ≤ B) (hBR : B ≤ R)
    (hpT : pend < T) (hpos : 0 < x) :
    ancNavNat snap R B cap T pend E ≤
      ancNavNat snap (R - x) (B - x) (cap - pvPayNat snap x T cap pend E) (T - x)
        (pvQueueAfter x pend E).1 (pvQueueAfter x pend E).2 := by
  have hT : 0 < T := by omega
  have hP : 0 < pend := by omega
  have eRB : R - x - (B - x) = R - B := by omega
  -- the denominators agree: T - x - pend' = T - pend
  generalize hp : pvPayNat snap x T cap pend E = p
  have hpl : p * T ≤ x * cap := by
    rw [← hp]; unfold pvPayNat
    split
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
    · exact Nat.div_mul_le_self _ _
  -- it suffices: p + payNow' ≤ payNow
  suffices hs : p + payNowNat snap (pvQueueAfter x pend E).1 (cap - p) (T - x) (pvQueueAfter x pend E).2 ≤
      payNowNat snap pend cap T E by
    unfold ancNavNat
    rw [eRB]
    have eT : T - x - (pvQueueAfter x pend E).1 = T - pend := by
      unfold pvQueueAfter; split <;> simp <;> omega
    rw [eT]
    apply Nat.div_le_div_right
    apply Nat.mul_le_mul_left
    omega
  unfold pvQueueAfter
  by_cases hxe : pend ≤ x
  · -- the whole queue: payNow' = 0 (no queue left), p = payNow
    have hxp : x = pend := by omega
    subst hxp
    simp only [hxe, ite_true]
    have h0 : payNowNat snap 0 (cap - p) (T - x) 0 = 0 := by unfold payNowNat; cases snap <;> simp
    rw [h0, Nat.add_zero, ← hp]
    unfold pvPayNat payNowNat
    cases snap
    · simp
    · simp only [ite_true]
      rw [Nat.mul_div_cancel_left _ hP]
      exact Nat.le_refl _
  · simp only [hxe, ite_false]
    have hlt : x < pend := by omega
    have hcore := live_rest_le pend x cap T p (by omega) (by omega) (by omega) hpl
    cases snap
    · -- delay 0: live value only, p = floor(x*cap/T)
      unfold payNowNat; simp only [Bool.false_eq_true, ite_false]
      exact hcore
    · unfold payNowNat; simp only [ite_true]
      have hpE : p ≤ x * E / pend := by rw [← hp]; unfold pvPayNat; simp only [ite_true]; exact Nat.min_le_right _ _
      by_cases hcapd : E ≤ pend * cap / T
      · -- capped: payNow = E; payNow' ≤ E - floor(x*E/pend)
        rw [Nat.min_eq_right hcapd]
        have hxE : x * E / pend ≤ E := by
          have : x * E ≤ pend * E := Nat.mul_le_mul_right _ (by omega)
          have := Nat.div_le_div_right (c := pend) this
          rwa [Nat.mul_div_cancel_left _ hP] at this
        have := Nat.min_le_right ((pend - x) * (cap - p) / (T - x)) (E - x * E / pend)
        omega
      · -- uncapped: payNow = floor(pend*cap/T) < E; then the live value binds the burn too
        have hlt2 : pend * cap / T < E := by omega
        rw [Nat.min_eq_left (Nat.le_of_lt hlt2)]
        have := Nat.min_le_left ((pend - x) * (cap - p) / (T - x)) (E - x * E / pend)
        omega

/-- **D3 / Op 9, external settle**: if anything (upstream Op 9) burns the whole queue and PV pays at most `payNow`
    for it, the classes' anticipated NAV does not fall. -/
theorem anc_settle_le (snap : Bool) (R B cap T pend E paid : Nat) (hpB : pend ≤ B) (hBR : B ≤ R)
    (hpaid : paid ≤ payNowNat snap pend cap T E) :
    ancNavNat snap R B cap T pend E ≤ navNat (R - pend) (B - pend) (cap - paid) (T - pend) := by
  unfold ancNavNat navNat
  have e : R - pend - (B - pend) = R - B := by omega
  rw [e]
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  omega

/-- With no queue the anticipated NAV is the plain NAV; with a queue it is at least the plain NAV (the difference is PV's forfeit,
    a gain to the other PV shares). -/
theorem anc_ge_nav (snap : Bool) (R B cap T pend E : Nat) (hpT : pend < T) :
    navNat R B cap T ≤ ancNavNat snap R B cap T pend E := by
  unfold navNat ancNavNat
  apply div_le_div_of_cross _ _ _ _ (by omega) (by omega)
  have hpn : payNowNat snap pend cap T E * T ≤ pend * cap := by
    unfold payNowNat
    split
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
    · exact Nat.div_mul_le_self _ _
  have := pv_price_mono cap T pend (payNowNat snap pend cap T E) (by omega) hpn
  calc (R - B) * cap * (T - pend) = (R - B) * (cap * (T - pend)) := Nat.mul_assoc _ _ _
    _ ≤ (R - B) * ((cap - payNowNat snap pend cap T E) * T) := Nat.mul_le_mul_left _ this
    _ = (R - B) * (cap - payNowNat snap pend cap T E) * T := (Nat.mul_assoc _ _ _).symm

/-! #### v10 (council track-programs-r5): exits without a batch, on a vault without a withdraw delay

`q = floor(v * T / cap)` PV shares pay for a class value `v`, as PV prices its own withdrawals: on the vault's paid capital `cap`.
Profit the vault has not been paid (`posPnl`) counts for nobody until it is paid; who leaves gives up the part that belongs to
the burned shares, to all who stay in the vault (v11, council track-programs-r6: v10 priced on `cap + posPnl` and paid a leaver
less than the class value, so a senior lost what the juniors kept). -/

def directQ (v T cap : Nat) : Nat := v * T / cap

/-- **X1**: PV pays at most `v` for the burned shares, and less than `v` by at most the price of one PV share (and one atom). -/
theorem direct_worth (v T cap : Nat) (hT : 0 < T) (hcap : 0 < cap) :
    directQ v T cap * cap / T ≤ v ∧ v ≤ directQ v T cap * cap / T + cap / T + 1 := by
  have h : directQ v T cap * cap ≤ v * T := Nat.div_mul_le_self _ _
  have h1 : v * T < (directQ v T cap + 1) * cap := by
    have := Nat.lt_div_mul_add (a := v * T) hcap
    rw [Nat.add_mul, Nat.one_mul]; exact this
  constructor
  · calc directQ v T cap * cap / T ≤ v * T / T := Nat.div_le_div_right h
      _ = v := Nat.mul_div_cancel _ hT
  · rw [Nat.add_mul, Nat.one_mul] at h1
    generalize directQ v T cap * cap = a at *
    have ha := Nat.div_add_mod a T
    have hc := Nat.div_add_mod cap T
    have ra := Nat.mod_lt a hT
    have rc := Nat.mod_lt cap hT
    have : v * T < (a / T + cap / T + 2) * T := by
      have e : (a / T + cap / T + 2) * T = T * (a / T) + T * (cap / T) + 2 * T := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (a / T), Nat.mul_comm (cap / T)]
      omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega

/-- **X6** (old tranches, `CloseBatch` at expiry while the vault has unpaid profit `P`): the queue of `pend` PV shares whose payout cap is
    `E` is given back to its tickets only when it is worth at most `E` with `P` paid too. So whatever part of `P` is paid afterwards
    (`cap' ≤ cap + P`), the tickets that ride into the next batch are worth no more than this batch could pay them. -/
theorem close_no_gain (pend E cap P cap' T : Nat) (h : pend * (cap + P) / T ≤ E) (hc : cap' ≤ cap + P) :
    pend * cap' / T ≤ E :=
  Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ hc)) h

/-- **X2**: a direct exit (burn `q`, PV pays `floor(q * cap / T)`) takes at most `v` out of the pool NAV. -/
theorem direct_nav_drop_le (R v T cap : Nat) (hR : directQ v T cap ≤ R) (hq : directQ v T cap < T) :
    navNat R 0 cap T ≤
      navNat (R - directQ v T cap) 0 (cap - directQ v T cap * cap / T) (T - directQ v T cap) + v := by
  have hT : 0 < T := by omega
  generalize hqe : directQ v T cap = q at *
  have hv : q * cap ≤ v * T := by rw [← hqe]; exact Nat.div_mul_le_self _ _
  have h1 : navNat R 0 cap T ≤ navNat R q cap T + v := by
    unfold navNat
    have e : R * cap = (R - q) * cap + q * cap := by rw [← Nat.add_mul]; congr 1; omega
    calc (R - 0) * cap / T = R * cap / T := by rw [Nat.sub_zero]
      _ ≤ ((R - q) * cap + v * T) / T := Nat.div_le_div_right (by omega)
      _ = (R - q) * cap / T + v := Nat.add_mul_div_right _ _ hT
  have h2 := complete_nav_mono R q cap T q (q * cap / T) hT hq (Nat.le_refl _) hR (Nat.div_mul_le_self _ _)
  rw [Nat.sub_self] at h2
  omega

/-- **X5**: whoever leaves with `s` of the `S` shares of a class burns at most `s / S` of the tranche's `R` PV shares. So the
    juniors who stay have at least as many PV shares behind each of theirs after a junior left, and with them at least the same
    part of what the vault is paid later. `v` is `floor(s * val / S)` with `val` at most the pool NAV. -/
theorem direct_burn_le (s S val R T cap : Nat) (hT : 0 < T) (hcap : 0 < cap) (hval : val ≤ navNat R 0 cap T) :
    directQ (s * val / S) T cap * S ≤ s * R := by
  have h1 : directQ (s * val / S) T cap * cap ≤ s * val / S * T := Nat.div_mul_le_self _ _
  have h2 : s * val / S * S ≤ s * val := Nat.div_mul_le_self _ _
  have h3 : val * T ≤ R * cap := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ hval) ?_
    unfold navNat; rw [Nat.sub_zero]; exact Nat.div_mul_le_self _ _
  have _ := hT
  apply Nat.le_of_mul_le_mul_right _ hcap
  calc directQ (s * val / S) T cap * S * cap = directQ (s * val / S) T cap * cap * S := Nat.mul_right_comm _ _ _
    _ ≤ s * val / S * T * S := Nat.mul_le_mul_right _ h1
    _ = s * val / S * S * T := Nat.mul_right_comm _ _ _
    _ ≤ s * val * T := Nat.mul_le_mul_right _ h2
    _ = s * (val * T) := Nat.mul_assoc _ _ _
    _ ≤ s * (R * cap) := Nat.mul_le_mul_left _ h3
    _ = s * R * cap := (Nat.mul_assoc _ _ _).symm

/-- **X3, senior**: when the pool NAV falls by at most the leaver's value, no other senior and no junior loses anything. -/
theorem direct_others_senior (s S nav nav' C : Nat) (hs : s < S) (h : nav ≤ nav' + sExitVal s S nav C) :
    seniorVal nav C * (S - s) ≤ seniorVal nav' (C - sExitClaim s S C) * S ∧
    juniorVal nav C ≤ juniorVal nav' (C - sExitClaim s S C) := by
  obtain ⟨a, b⟩ := sreq_others s S nav C _ hs (Nat.le_refl (sExitVal s S nav C))
  have hm : nav - sExitVal s S nav C ≤ nav' := by omega
  refine ⟨Nat.le_trans a (Nat.mul_le_mul_right _ ?_), Nat.le_trans b ?_⟩
  · unfold seniorVal; omega
  · unfold juniorVal; omega

/-- **X3, junior**: the seniors' value does not fall, and no other junior loses anything. -/
theorem direct_others_junior (s Sj nav nav' C : Nat) (hs : s < Sj) (h : nav ≤ nav' + jExitVal s Sj nav C) :
    seniorVal nav C ≤ seniorVal nav' C ∧ juniorVal nav C * (Sj - s) ≤ juniorVal nav' C * Sj := by
  obtain ⟨a, b⟩ := jreq_others s Sj nav C _ hs (Nat.le_refl (jExitVal s Sj nav C))
  have hm : nav - jExitVal s Sj nav C ≤ nav' := by omega
  refine ⟨?_, Nat.le_trans b (Nat.mul_le_mul_right _ ?_)⟩
  · rw [← a]; unfold seniorVal; omega
  · unfold juniorVal; omega

/-- **X4**: deposits are taken only in the first `W` slots of every `every`. A deposit restarts PV's lockup `L` for the whole
    tranche, so with `W + L < every` (checked at init) no deposit can hold an exit up in the rest of the cycle. -/
theorem deposit_never_blocks (d slot every W L : Nat) (hd : d ≤ slot) (h1 : d % every < W) (h2 : W + L ≤ slot % every) :
    d + L < slot := by
  have hq : every * (d / every) ≤ every * (slot / every) := Nat.mul_le_mul_left _ (Nat.div_le_div_right hd)
  have e1 := Nat.div_add_mod d every
  have e2 := Nat.div_add_mod slot every
  omega

/-! #### v6 group materialisation: a launched group's PV shares / value split pro rata, the last ticket takes the rest -/

def matNat (s remSh rem : Nat) : Nat := if s = remSh then rem else s * rem / remSh

theorem mat_le (s remSh rem : Nat) (hs : s ≤ remSh) : matNat s remSh rem ≤ rem := by
  unfold matNat
  split
  · exact Nat.le_refl _
  · rcases Nat.eq_zero_or_pos remSh with h0 | hpos
    · subst h0; simp
    · have : s * rem ≤ remSh * rem := Nat.mul_le_mul_right _ hs
      have := Nat.div_le_div_right (c := remSh) this
      rwa [Nat.mul_div_cancel_left _ hpos] at this

/-- **A launched ticket is paid at most its launch value**: its PV shares `x` are worth at most their launch value at
    the launch price (`x*cap/T ≤ v` when `x = floor(v*T/cap)`), and PV pays at most the live value (PV:894-905). -/
theorem ticket_paid_le_launch (v T cap P E : Nat) (snap : Bool) (hT : 0 < T) (hcap : 0 < cap) :
    pvPayNat snap (pvSharesFor v T cap) T cap P E ≤ v := by
  have h := ticket_value_le_claim v T cap hT hcap
  unfold pvPayNat
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) h
  · exact h
/-! ### Constants, offsets, errors -/

def MAGIC_ETRN : UInt32 := 0x4E525445 -- "ETRN"
def MAGIC_ETKT : UInt32 := 0x544B5445 -- "ETKT"
def MAGIC_ETPN : UInt32 := 0x4E505445 -- "ETPN": the program-id pins singleton
def TAG_ETRN   : UInt32 := 0x6e727465 -- "etrn"
def TAG_ETPN   : UInt32 := 0x6e707465 -- "etpn"
def EVT_INIT     : UInt64 := 171
def EVT_DEPOSIT  : UInt64 := 172
def EVT_SYNC     : UInt64 := 173
def EVT_REQUEST  : UInt64 := 174
def EVT_COMPLETE : UInt64 := 175
def EVT_CANCEL   : UInt64 := 176
def EVT_LAUNCH   : UInt64 := 177
def EVT_CLOSE    : UInt64 := 178
def EVT_PINS     : UInt64 := 179
def EVT_MATERIALIZE : UInt64 := 180
def EVT_SETTLED  : UInt64 := 181
def EVT_CLAIM    : UInt64 := 182
def EVT_SWEEP    : UInt64 := 183
def DEAD : UInt64 := 1_000 -- permanent dead shares per class (PV:DEAD_PV_SHARES)
/-- Rent-exempt minimum for the 72 B pins account: (128 + 72) * 3480 * 2. -/
def PINS_RENT : UInt64 := 1_392_000
/-- `BPFLoaderUpgradeab1e11111111111111111111111` as 4 LE `UInt64` words (copy of PositionCustody / BufferTranche). -/
def LOADER_UP_W0 : UInt64 := 0xb0a1884e91f6a802
def LOADER_UP_W1 : UInt64 := 0x2bae63f73e1510e2
def LOADER_UP_W2 : UInt64 := 0xd224c1163db9c200
def LOADER_UP_W3 : UInt64 := 0x00008004107a53c0

namespace TErr
  def progMismatch   : UInt64 := 1000
  def dexMismatch    : UInt64 := 1001
  def mintMismatch   : UInt64 := 1002
  def pvMismatch     : UInt64 := 1003
  def badPda         : UInt64 := 1004
  def badParams      : UInt64 := 1005
  def impaired       : UInt64 := 1006
  def coverViolated  : UInt64 := 1007
  def sharesZero     : UInt64 := 1008
  def slippage       : UInt64 := 1009
  def batchBusy      : UInt64 := 1010 -- v2: LaunchBatch while a batch is open (v1: ticketBusy)
  def ticketMismatch : UInt64 := 1011
  def delayActive    : UInt64 := 1012
  def badDestination : UInt64 := 1013
  def supplyMismatch : UInt64 := 1014 -- v2: the live supply EXCEEDS the ledger
  def navMismatch    : UInt64 := 1015
  def exitTooSmall   : UInt64 := 1016
  def lastPvShare    : UInt64 := 1017
  def badTail        : UInt64 := 1018
  def notPending     : UInt64 := 1019 -- v2: no batch open
  def depositWindow  : UInt64 := 1100 -- v10: deposit outside the first launchWindow slots of a launchEvery cycle
  def notEligible    : UInt64 := 1101 -- v2: the ticket was requested after the open batch was launched
  def notUpgradeAuth : UInt64 := 1102
  def badPins        : UInt64 := 1103
  def batchOpen      : UInt64 := 1104 -- v2: CloseBatch before every eligible ticket is done and before U + exitWindow
  def noTickets      : UInt64 := 1105 -- v2: LaunchBatch with no open ticket
  def queueShort     : UInt64 := 1106 -- v3: the batch's PV queue is too short for this ticket (it rides the next batch)
  def launchWindow   : UInt64 := 1107 -- v5: LaunchBatch outside the deterministic launch window
  def notCancelable  : UInt64 := 1108 -- v6: CancelExit of a launched ticket (or a junior ticket no launch skipped)
  def pvStateMismatch : UInt64 := 1109 -- v6: the PV receipt is not in the state this program left it in (fail closed)
  def extSettled     : UInt64 := 1110 -- v6: a settled-by-others batch is open (claims first)
  def groupOpen      : UInt64 := 1111 -- v6: LaunchBatch before every ticket of the last groups is materialised
  def extNotFinal    : UInt64 := 1112 -- v6: ClaimSettled before the settled cash is final
  def notExt         : UInt64 := 1113 -- v6: ClaimSettled with no settled batch, Sweep with no OPEN (not final) one
  def notAligned     : UInt64 := 1114 -- v6: LaunchBatch without a spot-aligned Sync in the same slot, or with unpaid vault profit (v10: for less than a day)
  def forfeitOpen    : UInt64 := 1115 -- v6: CloseBatch at expiry while the open queue forfeits to the classes
  def queuedVault    : UInt64 := 1116 -- the PV vault has a withdraw queue, which anybody can settle (upstream Op 9)
  def noBatch        : UInt64 := 1117 -- v10: LaunchBatch on a vault without a delay (its tickets are paid one by one, op 4)
end TErr

/-! #### `TrancheCfg` (768 B), `ExitTicket` (128 B), `Pins` (72 B) -/

namespace CfgOff
  def size            : UInt64 := 768
  def magic           : UInt64 := 0   -- u32 "ETRN"
  def version         : UInt64 := 4   -- u8 (6)
  def pdaBump         : UInt64 := 5   -- u8 (bump of ["etrn", cfg])
  def nVaults         : UInt64 := 6   -- u8 (1 in this version; layout reserves the multi-vault meta-vault GAP)
  def percProg        : UInt64 := 8
  def dex             : UInt64 := 40
  def quoteMint       : UInt64 := 72
  def pvProg          : UInt64 := 104
  def pvVault         : UInt64 := 136
  def pvReceipt       : UInt64 := 168
  def pvPortfolio     : UInt64 := 200
  def seniorMint      : UInt64 := 232
  def juniorMint      : UInt64 := 264
  def seniorTargetBps : UInt64 := 296 -- u64: senior keeps this share of its pro-rata part of gains above hw
  def juniorMinBps    : UInt64 := 304 -- u64: min junior cover (free junior value >= ceil(C * bps / 1e4))
  def withdrawDelay   : UInt64 := 312 -- u64: tranche delay in slots (>= PV delay, > PV lockup)
  def seniorShares    : UInt64 := 320 -- u64 class count S = supply + dead + escrowed (re-read from the live mint)
  def juniorShares    : UInt64 := 328
  def seniorDead      : UInt64 := 336 -- u64 (shares counted but never minted)
  def juniorDead      : UInt64 := 344
  def seniorClaim     : UInt64 := 352 -- u64 C
  def hwNav           : UInt64 := 360 -- u64 high-water mark
  def navLast         : UInt64 := 368 -- u64 pool NAV at the last state change (informational)
  def lastSyncSlot    : UInt64 := 376
  def batchActive     : UInt64 := 384 -- u64 (0 / 1): a PV request of the batch is pending
  def batchLaunchSeq  : UInt64 := 392 -- u64: tickets with ticketNo <= this ride in the open batch
  def batchUnlock     : UInt64 := 400 -- u64 U
  def batchEligible   : UInt64 := 408 -- u64: open tickets of the open batch not yet completed / cancelled
  def exitWindow      : UInt64 := 416 -- u64 W: the open batch can be closed after U + W
  def ticketSeq       : UInt64 := 424 -- u64: last ticket number issued
  def tktPv           : UInt64 := 432 -- u64 (v5) PV shares owned by open tickets (not in any class's NAV)
  def batchPv         : UInt64 := 440 -- u64 (v5) PV shares the open batch requested (informational)
  def openTickets     : UInt64 := 448 -- u64
  def batchLaunchSlot : UInt64 := 456 -- u64 (informational)
  def batchCount      : UInt64 := 464 -- u64 (informational)
  -- v5 (council lean-earn-r4), in the v2 layout's tail:
  def openValue       : UInt64 := 472 -- u64 Σ request value of open tickets (informational)
  def launchEvery     : UInt64 := 480 -- u64 launch schedule period in slots (>= 1)
  def launchWindow    : UInt64 := 488 -- u64 LaunchBatch only when slot % launchEvery < launchWindow
  -- v6 (council lean-earn-r5): escrowed requests, launched groups, expected PV state, settled-by-others batch
  def pendS           : UInt64 := 496 -- u64 escrowed senior shares (inside seniorShares)
  def pendJ           : UInt64 := 504 -- u64 escrowed junior shares (inside juniorShares)
  def pendCntS        : UInt64 := 512 -- u64 unlaunched senior tickets
  def pendCntJ        : UInt64 := 520
  def grpSeqS         : UInt64 := 528 -- u64 senior tickets with ticketNo <= this are launched
  def grpSeqJ         : UInt64 := 536
  def grpSRemSh       : UInt64 := 544 -- u64 the last senior group: escrowed shares not yet materialised
  def grpSRemPv       : UInt64 := 552 -- u64   its PV shares not yet materialised
  def grpSRemVal      : UInt64 := 560 -- u64   its launch value not yet materialised
  def grpJRemSh       : UInt64 := 568
  def grpJRemPv       : UInt64 := 576
  def grpJRemVal      : UInt64 := 584
  def launchedOpen    : UInt64 := 592 -- u64 open launched tickets (all of them ride in the open batch)
  def recExp          : UInt64 := 600 -- u64 the receipt's shares as this program left them
  def pvQueued        : UInt64 := 608 -- u64 the receipt's queued shares as this program left them
  def exitCapExp      : UInt64 := 616 -- u64 the receipt's exitCapPayout as this program left it
  def extActive       : UInt64 := 624 -- u64 0 none / 1 settled by others, collecting / 2 final, claiming
  def extOpen         : UInt64 := 632 -- u64 tickets of the settled batch not yet claimed
  def extSharesRem    : UInt64 := 640 -- u64 their PV shares
  def extCash         : UInt64 := 648 -- u64 cash credited to the settled batch
  def extCashRem      : UInt64 := 656 -- u64 credited cash not yet claimed (<= extCap, <= the cashTok balance)
  def extCap          : UInt64 := 664 -- u64 what the settled batch still owes: PV's snapshot, less the parts of the closed tickets
  def extSlot         : UInt64 := 672 -- u64 slot the settle was seen
  def jSkipSeq        : UInt64 := 680 -- u64 junior tickets with ticketNo <= this were skipped by a launch (cover)
  def cashTok         : UInt64 := 688 -- Pubkey: the PDA's pinned quote account
  def spotSlot        : UInt64 := 720 -- u64 last slot a Sync saw every open leg's mark equal its live feed
  def grpJFill        : UInt64 := 728 -- u64 v6b: launched junior shares of the junior group not yet materialised
  def jBack           : UInt64 := 736 -- u64 v6b: escrowed junior shares of a partially launched group owed back
  def stuckSlot       : UInt64 := 744 -- u64 v10: 0, or the slot since which every Sync(spot) saw unpaid profit in the vault
  def reserved0       : UInt64 := 752
end CfgOff

namespace TktOff
  def size        : UInt64 := 128
  def magic       : UInt64 := 0   -- u32 "ETKT"
  def class_      : UInt64 := 4   -- u8 (0 senior, 1 junior)
  def state       : UInt64 := 5   -- u8 v6: 0 escrowed (unlaunched, or launched and not yet materialised), 1 materialised
  def cfg         : UInt64 := 8
  def owner       : UInt64 := 40  -- Pubkey (owner of the destination token account)
  def shares      : UInt64 := 72  -- u64 v6: the escrowed class shares
  def claim       : UInt64 := 80  -- u64 v6: the launch value (set at materialisation)
  def paid        : UInt64 := 88  -- u64 (0 while open)
  def requestSlot : UInt64 := 96
  def pvShares    : UInt64 := 104 -- u64 the ticket's own PV shares (set at materialisation; what PV pays it for)
  def ticketNo    : UInt64 := 112
  def back        : UInt64 := 120 -- u64 v6b: escrowed shares owed back after a partial junior launch (op 11 mints them)
end TktOff

namespace PinsOff
  def size     : UInt64 := 72
  def magic    : UInt64 := 0   -- u32 "ETPN"
  def bump     : UInt64 := 4   -- u8
  def percProg : UInt64 := 8   -- Toly's Core on this cluster
  def pvProg   : UInt64 := 40  -- Toly's PercolatorVault on this cluster
end PinsOff

theorem tranche_layout_sizes_valid :
    CfgOff.cashTok + 32 ≤ CfgOff.spotSlot ∧ CfgOff.reserved0 + 16 ≤ CfgOff.size ∧ CfgOff.jBack + 8 ≤ CfgOff.stuckSlot ∧ CfgOff.stuckSlot + 8 ≤ CfgOff.reserved0 ∧ CfgOff.size % 8 == 0 ∧
    TktOff.back + 8 ≤ TktOff.size ∧ TktOff.size % 8 == 0 ∧
    PinsOff.pvProg + 32 ≤ PinsOff.size ∧ PinsOff.size % 8 == 0 := by
  decide

/-! ### Runtime helpers (the same shapes as `Companions.Launcher` / Toly's companions) -/

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Seeds `["etrn", cfgKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array. -/
def writeTrSeeds (sbuf : Ptr) (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_ETRN
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 cfgKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr` (copy of the 3-seed PDA check of
    `Companions.Launcher.verifyPda3` / Toly's `RewardModule.verifyRewAuthPda`, RM:524-544). -/
@[noinline] def verifyPda3 (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr)
    (err : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) err

def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_ETRN) PErr.invalidMagic

/-- The tranche PDA `["etrn", cfg, bump]` (bump from the cfg), not a signer in the outer transaction. -/
def checkTranchePda (cfg pda : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner pda)) TErr.badPda
  verifyPda3 TAG_ETRN (AccountView.keyPtr cfg) (← loadU8 (AccountView.dataPtr cfg) CfgOff.pdaBump)
    progId (AccountView.keyPtr pda) TErr.badPda

/-- SPL token account `tok` (classic program) of mint `mintKey` whose token owner is `ownerKey`. -/
def checkTok (tok : AccountView) (mintKeyPtr ownerKeyPtr : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← LeanSVM.Token2022.keyIsSplToken (AccountView.ownerPtr tok)) err
  SolanaM.require ((← AccountView.dataLen tok) >= 165) err
  let t := AccountView.dataPtr tok
  SolanaM.require (← pubkeyEq t mintKeyPtr) err
  SolanaM.require (← pubkeyEq (t + 32) ownerKeyPtr) err
  SolanaM.require ((← loadU8 t 108) == 1) err

def tokAmount (tok : AccountView) : SolanaM UInt64 := loadU64 (AccountView.dataPtr tok) 64

/-! #### Money arithmetic on `UInt64`, each proven equal to its `Nat` model (council r2 #5: UInt64 ↔ Nat link)
Built from lean-svm's `mulDiv64` / `mulDiv64Ceil` (exact 128-bit, `mulDiv64_ok_spec` / `mulDiv64Ceil_ok_spec`) and
guarded `UInt64` comparisons / subtractions, so a successful run returns exactly the `Nat` formula. -/

theorem et_bind_ok {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (s : SvmState) (b : β) (s' : SvmState)
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩
  | err c s1 => rw [hm] at h; cases h

theorem et_sp_step (s s1 : SvmState) (k : Nat) (hk : 8 ≤ k) (hsp : k ≤ s.stackSp.toNat)
    (h : s1.stackSp = s.stackSp ∨ s1.stackSp = s.stackSp - 8) : k - 8 ≤ s1.stackSp.toNat := by
  rcases h with h | h
  · rw [h]; omega
  · rw [h, UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le] <;> omega

theorem et_sp_ge (s s' : SvmState) (h8 : 64 ≤ s.stackSp.toNat)
    (h : s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) : 8 ≤ s'.stackSp.toNat := by
  rcases h with h | h
  · rw [h]; omega
  · rw [h, UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le] <;> omega

/-- `bump6Nat` on UInt64 (v6, r5 LOW: sized on the whole claim): no bump with only dead senior shares, else
    `floor(floor(gain * C / hw) * bps / 10^4)`. -/
def bump6U (gain hw claim bps ss sd : UInt64) : SolanaM UInt64 := do
  if ss <= sd then return 0
  if hw == 0 || gain == 0 then return 0
  let pr ← mulDiv64 gain claim hw
  mulDiv64 pr bps BPS_DEN

theorem bump6U_spec (gain hw claim bps ss sd b : UInt64) (s s' : SvmState) (hsp : 64 ≤ s.stackSp.toNat)
    (h : bump6U gain hw claim bps ss sd s = .ok b s') :
    b.toNat = bump6Nat gain.toNat hw.toNat claim.toNat bps.toNat ss.toNat sd.toNat := by
  unfold bump6U at h
  by_cases h1 : ss ≤ sd
  · simp only [h1, ite_true] at h
    have : b = 0 := by
      simp only [Pure.pure, SolanaM.pure] at h
      cases h; rfl
    subst this
    have : ss.toNat ≤ sd.toNat := UInt64.le_iff_toNat_le.mp h1
    unfold bump6Nat; simp [this]
  simp only [h1, ite_false] at h
  have h1' : ¬ ss.toNat ≤ sd.toNat := fun hh => h1 (UInt64.le_iff_toNat_le.mpr hh)
  by_cases h3 : (hw == 0 || gain == 0) = true
  · simp only [h3, ite_true] at h
    have : b = 0 := by
      simp only [Pure.pure, SolanaM.pure] at h
      cases h; rfl
    subst this
    unfold bump6Nat
    simp only [Bool.or_eq_true, beq_iff_eq] at h3
    rcases h3 with h3 | h3 <;> simp [h3, h1']
  simp only [h3] at h
  obtain ⟨pr, s1, e1, h⟩ := et_bind_ok _ _ _ _ _ h
  obtain ⟨-, hq1, hs1, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) e1
  have hsp1 := et_sp_step s s1 64 (by omega) hsp hs1
  obtain ⟨-, hq2, -, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) h
  rw [hq2, hq1]
  have : BPS_DEN.toNat = 10000 := by decide
  rw [this]
  unfold bump6Nat BPS
  simp [h1']

/-- A successful `require` passes its condition and leaves the state alone. -/
theorem et_require_ok (c : Bool) (e : UInt64) (s s' : SvmState) (u : Unit)
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  simp only [SolanaM.require] at h
  split at h
  · rename_i hc
    simp [SolanaM.pure] at h
    exact ⟨hc, h.symm⟩
  · simp [SolanaM.fail] at h

/-- PV's payout cap for the whole open queue now (`payNowNat`): the live value, capped at the snapshot when PV has a
    withdraw delay (PV:894-905). -/
-- repin: the pure Bool/UInt64 helpers payU, strangerMayPayU, completeGateU are @[inline] (attribute only) so lean-svm's strict replay certifies their call sites
@[inline] def payU (snap : Bool) (live E : UInt64) : UInt64 := if snap then (if live < E then live else E) else live

theorem payU_toNat (snap : Bool) (live E : UInt64) :
    (payU snap live E).toNat = if snap then min live.toNat E.toNat else live.toNat := by
  cases snap
  · rfl
  · simp only [payU, ite_true]
    by_cases h : live < E
    · simp only [h, ite_true]; have := UInt64.lt_iff_toNat_lt.mp h; omega
    · simp only [h, ite_false]
      have : ¬ live.toNat < E.toNat := fun hh => h (UInt64.lt_iff_toNat_lt.mpr hh)
      omega

/-- `ancNavNat` on UInt64 (D3): the classes' NAV with the open queue settled at what PV will pay for it. -/
-- repin: @[noinline] (attribute only): strict replay rejects ancNavU inlined at poolNav's two call sites
@[noinline] def ancNavU (snap : Bool) (R B cap T pend E : UInt64) : SolanaM UInt64 := do
  SolanaM.require (B <= R) TErr.supplyMismatch
  if T == 0 then pure 0 else do
    SolanaM.require (pend < T) TErr.pvMismatch
    let live ← mulDiv64 pend cap T
    SolanaM.require (payU snap live E <= cap) TErr.pvMismatch
    mulDiv64 (R - B) (cap - payU snap live E) (T - pend)

theorem ancNavU_spec (snap : Bool) (R B cap T pend E n : UInt64) (st st' : SvmState) (hsp : 16 ≤ st.stackSp.toNat)
    (h : ancNavU snap R B cap T pend E st = .ok n st') :
    n.toNat = ancNavNat snap R.toNat B.toNat cap.toNat T.toNat pend.toNat E.toNat := by
  unfold ancNavU at h
  obtain ⟨u, s1, e0, hr⟩ := et_bind_ok _ _ _ _ _ h
  obtain ⟨hle0, hs1⟩ := et_require_ok _ _ _ _ _ e0
  subst hs1
  have hle : B ≤ R := by simpa using hle0
  have hsub : (R - B).toNat = R.toNat - B.toNat := UInt64.toNat_sub_of_le _ _ hle
  by_cases hT : T == 0
  · simp only [hT, ite_true, Pure.pure, SolanaM.pure] at hr
    cases hr
    have : T = 0 := by simpa using hT
    subst this; simp [ancNavNat]
  · simp only [hT, Bool.false_eq_true, ite_false] at hr
    obtain ⟨u2, s2, e2, hr2⟩ := et_bind_ok _ _ _ _ _ hr
    obtain ⟨hlt0, hs2⟩ := et_require_ok _ _ _ _ _ e2
    rw [hs2] at hr2
    have hlt : pend < T := by simpa using hlt0
    obtain ⟨live, s3, e3, hr3⟩ := et_bind_ok _ _ _ _ _ hr2
    obtain ⟨-, hq1, hs3, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) e3
    have hsp3 := et_sp_step _ s3 16 (by omega) hsp hs3
    obtain ⟨u4, s4, e4, hr4⟩ := et_bind_ok _ _ _ _ _ hr3
    obtain ⟨hpc0, hs4⟩ := et_require_ok _ _ _ _ _ e4
    rw [hs4] at hr4
    have hpc : payU snap live E ≤ cap := by simpa using hpc0
    obtain ⟨-, hq2, -, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hr4
    rw [hq2, hsub, UInt64.toNat_sub_of_le _ _ hpc, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt), payU_toNat, hq1]
    unfold ancNavNat payNowNat
    rfl

/-- `matNat` on UInt64 (a launched group's pro-rata split; the last ticket takes the rest). -/
def matU (s remSh rem : UInt64) : SolanaM UInt64 :=
  if s == remSh then pure rem else mulDiv64 s rem remSh

theorem matU_spec (s remSh rem q : UInt64) (st st' : SvmState) (hsp : 8 ≤ st.stackSp.toNat)
    (h : matU s remSh rem st = .ok q st') : q.toNat = matNat s.toNat remSh.toNat rem.toNat := by
  unfold matU at h
  unfold matNat
  by_cases hs : s = remSh
  · subst hs
    simp only [beq_self_eq_true, ite_true, Pure.pure, SolanaM.pure] at h
    cases h; simp
  · have hb : (s == remSh) = false := by simpa using hs
    simp only [hb] at h
    have hn : s.toNat ≠ remSh.toNat := fun hh => hs (UInt64.toNat_inj.mp hh)
    obtain ⟨-, hq, -, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ hsp h
    simp [hn, hq]

/-- `navNat` on UInt64: `floor((R - B) * cap / T)` (`B ≤ R` checked, 0 for an empty PV). -/
def navU (R B cap T : UInt64) : SolanaM UInt64 := do
  SolanaM.require (B <= R) TErr.supplyMismatch
  if T == 0 then pure 0 else mulDiv64 (R - B) cap T

theorem navU_spec (R B cap T n : UInt64) (st st' : SvmState) (hsp : 8 ≤ st.stackSp.toNat)
    (h : navU R B cap T st = .ok n st') : n.toNat = navNat R.toNat B.toNat cap.toNat T.toNat := by
  unfold navU at h
  obtain ⟨u, s1, e0, hr⟩ := et_bind_ok _ _ _ _ _ h
  have hle : B ≤ R := by
    simp only [SolanaM.require] at e0
    split at e0
    · rename_i hc; simpa using hc
    · simp [SolanaM.fail] at e0
  have hs1 : s1 = st := by
    simp only [SolanaM.require] at e0
    split at e0
    · simp [SolanaM.pure] at e0; exact e0.symm
    · simp [SolanaM.fail] at e0
  subst hs1
  have hsub : (R - B).toNat = R.toNat - B.toNat := UInt64.toNat_sub_of_le _ _ hle
  by_cases hT : T == 0
  · simp only [hT, ite_true, Pure.pure, SolanaM.pure] at hr
    cases hr
    have : T = 0 := by simpa using hT
    subst this; simp [navNat]
  · simp only [hT] at hr
    obtain ⟨_, hq, -, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ hsp hr
    unfold navNat; rw [hq, hsub]

/-- `strangerMayPay` on UInt64 (the CompleteExit signer rule). -/
@[inline] def strangerMayPayU (snap : Bool) (live capLim : UInt64) : Bool :=
  snap && capLim <= live

theorem strangerMayPayU_spec (snap : Bool) (live capLim : UInt64) :
    strangerMayPayU snap live capLim = strangerMayPay snap live.toNat capLim.toNat := by
  unfold strangerMayPayU strangerMayPay
  have h1 : decide (capLim ≤ live) = decide (capLim.toNat ≤ live.toNat) := by
    simp [UInt64.le_iff_toNat_le]
  simp only [h1]

/-- `completeGate` on `UInt64` (the handler's gate, `completeGateU_spec`). -/
@[inline] def completeGateU (_snap : Bool) (live capLim : UInt64) (full : Bool) : Bool :=
  (if live < capLim then live else capLim) > 0 || (capLim == 0 && full)

theorem completeGateU_spec (snap : Bool) (live capLim : UInt64) (full : Bool) :
    completeGateU snap live capLim full = completeGate snap live.toNat capLim.toNat full := by
  unfold completeGateU completeGate
  have hm : (if live < capLim then live else capLim).toNat = min live.toNat capLim.toNat := by
    split <;> rename_i h <;> simp only [UInt64.lt_iff_toNat_lt] at h <;> omega
  have e1 : decide ((if live < capLim then live else capLim) > 0) = decide (0 < min live.toNat capLim.toNat) := by
    rw [← hm]; exact decide_eq_decide.mpr (by simp [UInt64.lt_iff_toNat_lt])
  have e2 : (capLim == 0) = decide (capLim.toNat = 0) := by
    by_cases h : capLim = 0
    · subst h; simp
    · have : capLim.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp (by simpa using h'))
      simp [h, this]
  rw [e1, e2]

/-- Tranche NAV from the raw PV state (v6, D3): `ancNavNat` of the receipt's shares minus the launched tickets'
    (`tktPv`), with the open PV queue (`pendingWithdrawShares`, `exitCapPayout`) settled at what PV will pay for it, so
    the class prices include the batch's forfeit (council r5 #3). With no queue it is `navNat`
    (`anc_no_queue`). Freshness is NOT checked here: a caller must run Toly's `loadFreshPvNav` or CPI a PV
    instruction that does (which reverts the transaction on stale legs). 0 before the first deposit. -/
@[noinline] def poolNav (cData vData rData pData : Ptr) : SolanaM UInt64 := do
  if (← loadU32 rData PercolatorVault.PvRecOff.magic) != PercolatorVault.MAGIC_PVREC then pure 0
  else do
    let totSh ← loadU64 vData PercolatorVault.PvOff.totalShares
    let recSh ← loadU64 rData PercolatorVault.PvRecOff.shares
    let cap   ← checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)
    let pend  ← loadU64 rData PercolatorVault.PvRecOff.pendingWithdrawShares
    let ecap  ← loadU64 rData PercolatorVault.PvRecOff.exitCapPayout
    let snap := (← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots) > 0
    ancNavU snap recSh (← loadU64 cData CfgOff.tktPv) cap totSh pend ecap

/-- `Sync` step on the stored state: bump the senior claim by the seniors' `bps` share of their pro-rata part of the
    gain above the high-water mark (`bump6U`; escrowed seniors are live class shares), and raise the high-water mark. -/
@[noinline] def syncCfg (cData : Ptr) (nav : UInt64) : SolanaM Unit := do
  let hw    ← loadU64 cData CfgOff.hwNav
  let claim ← loadU64 cData CfgOff.seniorClaim
  let ss    ← loadU64 cData CfgOff.seniorShares
  let sd    ← loadU64 cData CfgOff.seniorDead
  let bps   ← loadU64 cData CfgOff.seniorTargetBps
  let gain  := if nav > hw then nav - hw else 0
  let bump  ← bump6U gain hw claim bps ss sd
  storeU64 cData CfgOff.seniorClaim (← checkedAdd64 claim bump)
  storeU64 cData CfgOff.hwNav (if nav > hw then nav else hw)

/-- Re-read a class's share count from its LIVE mint: `S = supply + dead + escrowed` (v6: a requested ticket's shares
    are burned from the holder and kept in the class as escrow until the launch). The PDA is the mint authority, so a live count
    below the ledger is an external burn = a donation to the class (`burn_is_donation`; row F1.burn-is-donation). -/
@[noinline] def resyncSupply (mint : AccountView) (cData : Ptr) (sharesOff deadOff pendOff back : UInt64) : SolanaM Unit := do
  let supply ← loadU64 (AccountView.dataPtr mint) 36
  let live ← checkedAdd64 (← checkedAdd64 (← checkedAdd64 supply (← loadU64 cData deadOff)) (← loadU64 cData pendOff)) back
  SolanaM.require (live <= (← loadU64 cData sharesOff)) TErr.supplyMismatch
  storeU64 cData sharesOff live

/-- v6 (council r5 #2, upstream Op 9): the receipt must be in the state this program left it in (`recExp` shares,
    `pvQueued` queued). The one other state reachable is upstream `SettleMaturedWithdrawVault` (14c4c52, permissionless):
    it burns the WHOLE queue and pays at most `min(live, exitCap)` (TESTED on the real program: deploy/devnet-track/replay/addon_earn_e6_outside_settle.rs) to some quote account owned by the tranche PDA. That
    is reconciled: the launched tickets become claims on that cash (`extActive = 1`; `Sweep` moves stray PDA-owned
    cash into the pinned `cashTok`; `ClaimSettled` pays each ticket its pro-rata share once final), no class pays or
    receives anything (`anc_settle_le`). Any other deviation fails closed (1109). Returns `true` when it reconciled. -/
@[noinline] def checkPvState (cData rData : Ptr) (slot : UInt64) : SolanaM Bool := do
  if (← loadU32 rData PercolatorVault.PvRecOff.magic) != PercolatorVault.MAGIC_PVREC then
    SolanaM.require ((← loadU64 cData CfgOff.recExp) == 0 && (← loadU64 cData CfgOff.pvQueued) == 0)
      TErr.pvStateMismatch
    pure false
  else do
    let sh   ← loadU64 rData PercolatorVault.PvRecOff.shares
    let pend ← loadU64 rData PercolatorVault.PvRecOff.pendingWithdrawShares
    let rx   ← loadU64 cData CfgOff.recExp
    let q    ← loadU64 cData CfgOff.pvQueued
    if sh == rx && pend == q then pure false
    else do
      SolanaM.require (q > 0 && pend == 0 && rx >= q && sh == rx - q) TErr.pvStateMismatch
      SolanaM.require ((← loadU64 cData CfgOff.tktPv) == q && (← loadU64 cData CfgOff.extActive) == 0)
        TErr.pvStateMismatch
      storeU64 cData CfgOff.extActive 1
      storeU64 cData CfgOff.extOpen (← loadU64 cData CfgOff.launchedOpen)
      storeU64 cData CfgOff.extSharesRem q
      storeU64 cData CfgOff.extCash 0
      storeU64 cData CfgOff.extCap (← loadU64 cData CfgOff.exitCapExp)
      storeU64 cData CfgOff.extSlot slot
      storeU64 cData CfgOff.tktPv 0
      storeU64 cData CfgOff.recExp sh
      storeU64 cData CfgOff.pvQueued 0
      storeU64 cData CfgOff.exitCapExp 0
      storeU64 cData CfgOff.batchActive 0
      storeU64 cData CfgOff.batchEligible 0
      storeU64 cData CfgOff.batchPv 0
      storeU64 cData CfgOff.launchedOpen 0
      log64 EVT_SETTLED q (← loadU64 cData CfgOff.extOpen) (← loadU64 cData CfgOff.extCap) slot
      pure true

/-- v7 (council track-programs-r2): a tranche takes money only on a PV vault WITHOUT a withdraw delay. With a delay the
    launched batch waits in PV's queue, and upstream Op 9 lets anybody settle a matured queue at the moment they pick
    (below the leavers' value while part of it is posPnl): the leavers lose what the others keep. Without a delay nothing is ever queued in
    PV (`handleLaunchBatch`), so there is nothing to settle; the wait is this program's own `withdrawDelay`. A tranche
    that already sits on a vault with a delay can still pay its exits, with that risk, but takes no deposit. -/
@[noinline] def requireNoQueue (vData : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots) == 0) TErr.queuedVault

/-- After a CPI that changes the receipt: record its state as the expected one. -/
@[noinline] def recordPvState (cData rData : Ptr) : SolanaM Unit := do
  storeU64 cData CfgOff.recExp   (← loadU64 rData PercolatorVault.PvRecOff.shares)
  storeU64 cData CfgOff.pvQueued (← loadU64 rData PercolatorVault.PvRecOff.pendingWithdrawShares)
  storeU64 cData CfgOff.exitCapExp (← loadU64 rData PercolatorVault.PvRecOff.exitCapPayout)

/-- How long the cash of a settled batch may stay away before the claims go ahead without it: a week of 400 ms slots. -/
def EXT_LONG_SLOTS : UInt64 := 1_512_000

/-- May ANYBODY close the tickets of a settled batch? PV Op 9 pays the whole queue into one account, and the sender picks
    which one (any quote account of the tranche PDA), so a stranger may close a ticket only when
    - what the batch still owes is in the pinned `cashTok`, up to 1/10_000 (PV's rounding), or
    - a week has passed, in which anybody could `Sweep` the money in (v10, council track-programs-r5: v9 asked for a day
      when half of the money was there; a stranger paid that half, closed the tickets and took the rest with a later batch).
    The owner of a ticket may take less, earlier, with a signature (`ClaimSettled`).
    Council track-programs-r1: with a wider gap a stranger pays the gap's other side and keeps the difference. -/
@[inline] def extFinal (cash cap slot seen short : UInt64) : Bool :=
  cash >= cap - cap / 10_000 || (slot > short && slot > seen && slot - seen > EXT_LONG_SLOTS)

/-- **E12**: within a week of the settle, a stranger can close tickets only on at least 9_999/10_000 of what is owed. -/
theorem extFinal_cash (cash cap slot seen short : UInt64) (h : extFinal cash cap slot seen short = true)
    (hweek : slot.toNat ≤ seen.toNat + EXT_LONG_SLOTS.toNat) :
    cap.toNat - cap.toNat / 10_000 ≤ cash.toNat := by
  have hd : (cap / 10_000).toNat = cap.toNat / 10_000 := by simp [UInt64.toNat_div]
  have hle : cap / 10_000 ≤ cap := by rw [UInt64.le_iff_toNat_le, hd]; omega
  have hs : (cap - cap / 10_000).toNat = cap.toNat - cap.toNat / 10_000 := by rw [UInt64.toNat_sub_of_le _ _ hle, hd]
  simp only [extFinal, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt] at h
  rcases h with h | ⟨⟨_, hgt⟩, h⟩
  · rw [UInt64.le_iff_toNat_le, hs] at h; exact h
  · exfalso
    rw [UInt64.lt_iff_toNat_lt] at hgt h
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)] at h
    omega

/-- **E13**: a claim of `x` of the `S` open PV shares takes the same part of the cash `K` and of what is owed `C`. It never
    pays more than its part of what is owed, and the cash that stays never exceeds what stays owed. So money that comes in
    late, from any batch, can never give a ticket more than PV's snapshot for its own shares. -/
theorem claim_keeps_cap (x S K C : Nat) (hS : 0 < S) (hx : x ≤ S) (hK : K ≤ C) :
    x * K / S ≤ x * C / S ∧ K - x * K / S ≤ C - x * C / S := by
  have h1 : x * K / S ≤ x * C / S := Nat.div_le_div_right (Nat.mul_le_mul_left x hK)
  have h2 : x * C ≤ x * K + S * (C - K) := by
    have e : x * C = x * K + x * (C - K) := by rw [← Nat.mul_add]; congr 1; omega
    have l : x * (C - K) ≤ S * (C - K) := Nat.mul_le_mul_right _ hx
    omega
  have h3 : x * C / S ≤ x * K / S + (C - K) := by
    calc x * C / S ≤ (x * K + S * (C - K)) / S := Nat.div_le_div_right h2
      _ = x * K / S + (C - K) := Nat.add_mul_div_left _ _ hS
  have h4 : x * K / S ≤ K := Nat.div_le_of_le_mul (Nat.mul_le_mul_right K hx)
  exact ⟨h1, by omega⟩

/-- Credit what arrived in the pinned `cashTok` to the settled batch, never more than the batch still owes (`extCap`; what is
    over stays in the account), and let everybody claim when `extFinal` says so. The short window is
    `withdrawDelay + exitWindow` slots after the settle is seen. -/
@[noinline] def creditCash (cData : Ptr) (cashTok : AccountView) (slot : UInt64) : SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr cashTok) (cData + CfgOff.cashTok) TErr.badDestination
  let bal ← tokAmount cashTok
  let rem ← loadU64 cData CfgOff.extCashRem
  let cap ← loadU64 cData CfgOff.extCap
  let top := if bal > cap then cap else bal
  if top > rem then
    storeU64 cData CfgOff.extCash (← checkedAdd64 (← loadU64 cData CfgOff.extCash) (top - rem))
    storeU64 cData CfgOff.extCashRem top
  if (← loadU64 cData CfgOff.extActive) == 1 then
    let deadline ← checkedAdd64 (← checkedAdd64 (← loadU64 cData CfgOff.extSlot) (← loadU64 cData CfgOff.withdrawDelay))
      (← loadU64 cData CfgOff.exitWindow)
    if extFinal (← loadU64 cData CfgOff.extCashRem) cap slot (← loadU64 cData CfgOff.extSlot) deadline then
      storeU64 cData CfgOff.extActive 2

/-- Class pick: 0 = senior, 1 = junior (any other byte is refused). -/
def classOk (c : UInt8) : SolanaM Unit := SolanaM.require (c == 0 || c == 1) TErr.badParams

/-- `ceil(x * bps / 10^4)` on UInt64 (mirrors `ceilBps`). -/
def ceilBpsU (x bps : UInt64) : SolanaM UInt64 := mulDiv64Ceil x bps BPS_DEN

/-- Model of a deposit into class `cls`, applied to the cfg (after `syncCfg navPre`). `aEff` is the class NAV the
    deposit adds; the depositor is minted on `aPay = min(aEff, amount)` (v6, council r5 #3: a deposit in the middle of
    a batch pays the anticipated price, so it takes none of the batch's forfeit; any excess stays with the incumbents):
    - senior: genesis `(aPay - DEAD, aEff)`, else `m = floor(aPay*Ss/C)`; `C += aEff`; junior unchanged;
    - junior: genesis `(aPay - DEAD, Vj + aEff)`, else `m = floor(aPay*Sj/Vj)`;
    both require a whole tranche (`NAV >= C`) and `hw += aEff` (net-of-flow high-water mark).
    Returns the minted share count. The junior cover is enforced for senior deposits. -/
@[noinline] def applyDeposit (cData : Ptr) (cls : UInt8) (navPre navPost aEff aPay : UInt64) : SolanaM UInt64 := do
  let claim ← loadU64 cData CfgOff.seniorClaim
  SolanaM.require (navPre >= claim) TErr.impaired
  SolanaM.require (aPay <= aEff) TErr.navMismatch
  let hw ← loadU64 cData CfgOff.hwNav
  storeU64 cData CfgOff.hwNav (← checkedAdd64 hw aEff)
  if cls == 0 then
    let ss ← loadU64 cData CfgOff.seniorShares
    let (m, newTot) ← if ss == 0 then do
        SolanaM.require (claim == 0 && aPay > DEAD) TErr.sharesZero
        pure (aPay - DEAD, aEff)
      else do
        SolanaM.require (claim > 0) TErr.sharesZero
        let m ← mulDiv64 aPay ss claim
        pure (m, ← checkedAdd64 ss m)
    SolanaM.require (m > 0) TErr.sharesZero
    if ss == 0 then storeU64 cData CfgOff.seniorDead (newTot - m)
    storeU64 cData CfgOff.seniorShares newTot
    let claim' ← checkedAdd64 claim aEff
    storeU64 cData CfgOff.seniorClaim claim'
    -- junior cover after the deposit: Vj = NAV' - C', with every escrowed junior share gone at the junior price
    -- (self-attack J1: a senior deposit must not take the cover room the junior exits already asked for)
    let vj0 ← checkedSub64 navPost claim'
    let sj ← loadU64 cData CfgOff.juniorShares
    let pj ← loadU64 cData CfgOff.pendJ
    let vj ← if pj > 0 && pj < sj then pure (vj0 - (← mulDiv64 pj vj0 sj)) else pure vj0
    let need ← ceilBpsU claim' (← loadU64 cData CfgOff.juniorMinBps)
    SolanaM.require (vj >= need) TErr.coverViolated
    pure m
  else
    let sj ← loadU64 cData CfgOff.juniorShares
    let vj ← checkedSub64 navPre claim
    let (m, newTot) ← if sj == 0 then do
        SolanaM.require (aPay > DEAD) TErr.sharesZero
        pure (aPay - DEAD, ← checkedAdd64 vj aEff)
      else do
        SolanaM.require (vj > 0) TErr.sharesZero
        let m ← mulDiv64 aPay sj vj
        pure (m, ← checkedAdd64 sj m)
    SolanaM.require (m > 0) TErr.sharesZero
    if sj == 0 then storeU64 cData CfgOff.juniorDead (newTot - m)
    storeU64 cData CfgOff.juniorShares newTot
    pure m

/-- Fresh-legs scan of Toly's PV over the `nMkts` market accounts that follow `percProg` (PV:749; `mode` 2 = the
    same-slot oracle rule of `RequestWithdrawVault`, 0 = the `WithdrawVault` rule). Reverts on a stale leg. -/
@[noinline] def freshNavPair (vData : Ptr) (vaultPfl percProg : AccountView) (nMkts slot : UInt64) (mode : UInt8) :
    SolanaM (UInt64 × UInt64) := do
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  PercolatorVault.loadFreshPvNav vData vaultPfl percProg mCtx slot mode

/-- `freshNavPair`: is there no profit the vault has not been paid (`cap + posPnl == cap`)? -/
def freshNavSym (vData : Ptr) (vaultPfl percProg : AccountView) (nMkts slot : UInt64) (mode : UInt8) : SolanaM Bool := do
  let (totCap, navDep) ← freshNavPair vData vaultPfl percProg nMkts slot mode
  pure (navDep == totCap)

/-- The vault's capital and its capital plus unpaid profit (`cap`, `cap + P`), on fresh legs. The accounts after `percProg` are
    those of PV's `WithdrawVault`: the open legs' markets, and on a vault with open legs also `ammCtx` and one feed per market. -/
@[noinline] def freshCapPnl (vData : Ptr) (vaultPfl percProg : AccountView) (nTail slot : UInt64) :
    SolanaM (UInt64 × UInt64) := do
  let open_ := (← loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalIm) != 0
  SolanaM.require (!open_ || (nTail >= 3 && nTail % 2 == 1)) TErr.badTail
  let k := if open_ then (nTail - 1) >>> 1 else nTail
  let mktStart ← if k > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 k
  PercolatorVault.loadFreshPvNav vData vaultPfl percProg mCtx slot 0

/-- Toly's `loadFreshPvNav` (reverts the transaction unless the open legs are fresh). -/
@[noinline] def requireFreshNav (vData : Ptr) (vaultPfl percProg : AccountView) (nMkts slot : UInt64) (mode : UInt8) :
    SolanaM Unit := do
  let _ ← freshNavSym vData vaultPfl percProg nMkts slot mode
  pure ()

/-- The four LE words at `k` are `BPFLoaderUpgradeab1e11111111111111111111111`. -/
def keyIsUpgradeableLoader (k : Ptr) : SolanaM Bool := do
  return (← loadU64 k 0) == LOADER_UP_W0 && (← loadU64 k 8) == LOADER_UP_W1 &&
         (← loadU64 k 16) == LOADER_UP_W2 && (← loadU64 k 24) == LOADER_UP_W3

/-- The 32 bytes at `p` (4-aligned) equal the key at `q` (8 `u32` loads; copy of PositionCustody.key4Eq). -/
def key4Eq (p q : Ptr) : SolanaM Bool := do
  if (← loadU32 p 0)  != (← loadU32 q 0)  then return false
  if (← loadU32 p 4)  != (← loadU32 q 4)  then return false
  if (← loadU32 p 8)  != (← loadU32 q 8)  then return false
  if (← loadU32 p 12) != (← loadU32 q 12) then return false
  if (← loadU32 p 16) != (← loadU32 q 16) then return false
  if (← loadU32 p 20) != (← loadU32 q 20) then return false
  if (← loadU32 p 24) != (← loadU32 q 24) then return false
  return (← loadU32 p 28) == (← loadU32 q 28)

/-- The 32 bytes at an UNALIGNED `p` equal the key at `q` (copied to an aligned stack slot first). -/
-- repin: lean-svm's strict replay rejects the memcpy-to-stack + pubkeyEq form; the same 32-byte comparison as byte loads
-- (no alignment needed, no memory written; early exit as `key4Eq`).
@[noinline] def keyAtEq (p q : Ptr) : SolanaM Bool := do
  if (← loadU8 p 0) != (← loadU8 q 0) then return false
  if (← loadU8 p 1) != (← loadU8 q 1) then return false
  if (← loadU8 p 2) != (← loadU8 q 2) then return false
  if (← loadU8 p 3) != (← loadU8 q 3) then return false
  if (← loadU8 p 4) != (← loadU8 q 4) then return false
  if (← loadU8 p 5) != (← loadU8 q 5) then return false
  if (← loadU8 p 6) != (← loadU8 q 6) then return false
  if (← loadU8 p 7) != (← loadU8 q 7) then return false
  if (← loadU8 p 8) != (← loadU8 q 8) then return false
  if (← loadU8 p 9) != (← loadU8 q 9) then return false
  if (← loadU8 p 10) != (← loadU8 q 10) then return false
  if (← loadU8 p 11) != (← loadU8 q 11) then return false
  if (← loadU8 p 12) != (← loadU8 q 12) then return false
  if (← loadU8 p 13) != (← loadU8 q 13) then return false
  if (← loadU8 p 14) != (← loadU8 q 14) then return false
  if (← loadU8 p 15) != (← loadU8 q 15) then return false
  if (← loadU8 p 16) != (← loadU8 q 16) then return false
  if (← loadU8 p 17) != (← loadU8 q 17) then return false
  if (← loadU8 p 18) != (← loadU8 q 18) then return false
  if (← loadU8 p 19) != (← loadU8 q 19) then return false
  if (← loadU8 p 20) != (← loadU8 q 20) then return false
  if (← loadU8 p 21) != (← loadU8 q 21) then return false
  if (← loadU8 p 22) != (← loadU8 q 22) then return false
  if (← loadU8 p 23) != (← loadU8 q 23) then return false
  if (← loadU8 p 24) != (← loadU8 q 24) then return false
  if (← loadU8 p 25) != (← loadU8 q 25) then return false
  if (← loadU8 p 26) != (← loadU8 q 26) then return false
  if (← loadU8 p 27) != (← loadU8 q 27) then return false
  if (← loadU8 p 28) != (← loadU8 q 28) then return false
  if (← loadU8 p 29) != (← loadU8 q 29) then return false
  if (← loadU8 p 30) != (← loadU8 q 30) then return false
  return (← loadU8 p 31) == (← loadU8 q 31)

/-- The initialised pins singleton (owned by this program, 72 B, magic "ETPN"; written by `InitPins`, which the
    upgrade authority signs: rows S0.pins, P2.re-pin-refused). `percProg` and `pvProg` must be the pinned ids (council r1 #6). -/
@[noinline] def checkPins (pins percProg pvProg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) progId) TErr.badPins
  SolanaM.require ((← AccountView.dataLen pins) == PinsOff.size) TErr.badPins
  let d := AccountView.dataPtr pins
  SolanaM.require ((← loadU32 d PinsOff.magic) == MAGIC_ETPN) TErr.badPins
  requireKeyEq (d + PinsOff.percProg) (AccountView.keyPtr percProg) TErr.badPins
  requireKeyEq (d + PinsOff.pvProg) (AccountView.keyPtr pvProg) TErr.badPins

/-- Seeds `["etpn", bump]` in `sbuf` (48 B): returns the 1-entry signer array. -/
def writePinsSeeds (sbuf : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 40
  storeU32 sbuf 0 TAG_ETPN
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 (sbuf + 4); storeU64 seedsArr 24 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 2
  return signersArr

/-- System `Allocate` (opcode 8) of the pins PDA, signed by `["etpn", bump]`. -/
@[noinline] def cpiAllocPins (sysProg pins : AccountView) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 184
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  storeU32 data 0 8
  storeU64 data 4 PinsOff.size
  writeMeta metas pins 1 1
  writeAccountInfo infos pins
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let signersArr ← writePinsSeeds sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- System `Assign` (opcode 1) of the pins PDA to this program, signed by `["etpn", bump]`. -/
@[noinline] def cpiAssignPins (sysProg pins : AccountView) (progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 208
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 152
  storeU32 data 0 1
  pubkeyCopy (data + 4) progId
  writeMeta metas pins 1 1
  writeAccountInfo infos pins
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let signersArr ← writePinsSeeds sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Pins of the PV accounts a tranche instruction was given against the cfg. -/
def checkPvAccounts (cData : Ptr) (vault receipt vaultPfl percProg : AccountView) : SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr vault)    (cData + CfgOff.pvVault)     TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr receipt)  (cData + CfgOff.pvReceipt)   TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr vaultPfl) (cData + CfgOff.pvPortfolio) TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg)    TErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (cData + CfgOff.pvProg)) TErr.pvMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) (cData + CfgOff.pvProg)) TErr.pvMismatch

/-- Forward `n` accounts of the caller's list (from `cur`) into CPI `metas`/`infos` with the caller's own
    writable / signer flags; index `pdaIdx` is the tranche PDA and is marked signer (the CPI signs it by seeds). -/
def fwdLoop (cur : AccountView) (metas infos : Ptr) (i n pdaIdx : UInt64) : SolanaM Unit := do
  if _h : i < 16 then
    if i < n then
      requireNonDup cur
      let w ← AccountView.isWritable cur
      let s ← AccountView.isSigner cur
      writeMeta (metas + i * 16) cur (if w then 1 else 0) (if s || i == pdaIdx then 1 else 0)
      writeAccountInfo (infos + i * 56) cur
      if i + 1 < n then
        let next ← AccountView.nextCursor cur
        fwdLoop next metas infos (i + 1) n pdaIdx
termination_by (16 - i.toNat)
decreasing_by
  have hlt : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- ONE outlined CPI into Toly's PercolatorVault (program `pvProg`) with EXACTLY `n` accounts (a literal at each call
    site: the sBPF spill check is interprocedural and needs the `sol_invoke_signed_c` account count to be a known
    constant, lean-svm SpillSafe.lean:301-310). The accounts are the caller's `n` accounts starting at `tail` (the PV
    account order of the op; the client builds them with Toly's own builders); position 2 (`depositor` / `owner`) is the
    tranche PDA signed by `["etrn", cfg, bump]`.
    Data: `[op, a1 (u64), a2 (u64)]` (17 B; PV reads `>= 9` B for withdraw / request and `>= 17` for deposit). -/
@[noinline] def cpiPv (pvProg tail : AccountView) (n : UInt64) (op : UInt8) (a1 a2 : UInt64)
    (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (n <= 16) TErr.badTail
  let buf ← stackAlloc 1296
  let metas := buf + 40
  let infos := buf + 296
  let data  := buf + 1192
  let sbuf  := buf + 1224
  storeU8  data 0 op
  storeU64 data 1 a1
  storeU64 data 9 a2
  fwdLoop tail metas infos 0 n 2
  writeInstruction buf (AccountView.keyPtr pvProg) metas n data 17
  let signersArr ← writeTrSeeds sbuf cfgKeyPtr bump
  let rc ← sysInvokeSignedC buf infos n signersArr 1
  SolanaM.require (rc == 0) rc

/-- Dispatch the PV account count (3, or 5 .. 16, accounts from `tail`) to a literal-count `cpiPv`. -/
def cpiPvAny (pvProg tail : AccountView) (cnt : UInt64) (op : UInt8) (a1 a2 : UInt64)
    (cfgKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  if cnt == 3 then cpiPv pvProg tail 3 op a1 a2 cfgKeyPtr bump
  else if cnt == 5 then cpiPv pvProg tail 5 op a1 a2 cfgKeyPtr bump
  else if cnt == 6 then cpiPv pvProg tail 6 op a1 a2 cfgKeyPtr bump
  else if cnt == 7 then cpiPv pvProg tail 7 op a1 a2 cfgKeyPtr bump
  else if cnt == 8 then cpiPv pvProg tail 8 op a1 a2 cfgKeyPtr bump
  else if cnt == 9 then cpiPv pvProg tail 9 op a1 a2 cfgKeyPtr bump
  else if cnt == 10 then cpiPv pvProg tail 10 op a1 a2 cfgKeyPtr bump
  else if cnt == 11 then cpiPv pvProg tail 11 op a1 a2 cfgKeyPtr bump
  else if cnt == 12 then cpiPv pvProg tail 12 op a1 a2 cfgKeyPtr bump
  else if cnt == 13 then cpiPv pvProg tail 13 op a1 a2 cfgKeyPtr bump
  else if cnt == 14 then cpiPv pvProg tail 14 op a1 a2 cfgKeyPtr bump
  else if cnt == 15 then cpiPv pvProg tail 15 op a1 a2 cfgKeyPtr bump
  else if cnt == 16 then cpiPv pvProg tail 16 op a1 a2 cfgKeyPtr bump
  else SolanaM.fail TErr.badTail

/-- Class mint of `cls` (pinned in the cfg) and its live share count (`resyncSupply`). -/
@[noinline] def classMint (cData : Ptr) (cls : UInt8) (shareMint : AccountView) : SolanaM Unit := do
  if cls == 0 then do
    requireKeyEq (AccountView.keyPtr shareMint) (cData + CfgOff.seniorMint) TErr.mintMismatch
    resyncSupply shareMint cData CfgOff.seniorShares CfgOff.seniorDead CfgOff.pendS 0
  else do
    requireKeyEq (AccountView.keyPtr shareMint) (cData + CfgOff.juniorMint) TErr.mintMismatch
    resyncSupply shareMint cData CfgOff.juniorShares CfgOff.juniorDead CfgOff.pendJ (← loadU64 cData CfgOff.jBack)
/-! ### Instructions -/

/-- Op 0 (`InitTranche`): one-shot immutable configuration. Accounts (13):
    `0. cfg (W,S)` fresh 768 B owned by this program, `1. percProg`, `2. dex`, `3. quoteMint`, `4. pvProg`,
    `5. pvVault` (Toly's PercolatorVault, owned by `pvProg`), `6. pvReceipt` (fresh 152 B owned by `pvProg`,
    magic 0: it signs its first deposit), `7. seniorMint`, `8. juniorMint` (fresh SPL mints, authority = the PDA,
    supply 0, no freeze authority, quote decimals), `9. tranchePda`, `10. pvPortfolio` (the vault's portfolio),
    `11. pins` (the `InitPins` singleton: `percProg` and `pvProg` must be the pinned ids, council r1 #6),
    `12. cashTok` (v6: a classic SPL quote account owned by the PDA, no delegate, no close authority, not native; the
    pinned account settled-by-others cash is collected in).
    Ix data (56 B): `[0, bump, pad×6, seniorTargetBps, juniorMinBps, withdrawDelay, exitWindow, launchEvery, launchWindow]`.
    The PV vault must have no withdraw delay (1116, `requireNoQueue`). It must allow at most 2 markets (1005). Floors: `withdrawDelay >= PV delay`, `withdrawDelay > PV lockup` (every batch leaves a deposit window),
    `1 <= exitWindow <= withdrawDelay`, `1 <= launchWindow < launchEvery` (v6, r5 LOW: a window equal to the period
    would let a launch happen at any slot). -/
def handleInitTranche (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 13 && ix.len >= 56) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor cfg
  let dex      ← AccountView.nextCursor percProg
  let quote    ← AccountView.nextCursor dex
  let pvProg   ← AccountView.nextCursor quote
  let vault    ← AccountView.nextCursor pvProg
  let receipt  ← AccountView.nextCursor vault
  let sMint    ← AccountView.nextCursor receipt
  let jMint    ← AccountView.nextCursor sMint
  let pda      ← AccountView.nextCursor jMint
  let pfl      ← AccountView.nextCursor pda
  let pins     ← AccountView.nextCursor pfl
  let cashTok  ← AccountView.nextCursor pins
  requireNonDup cfg; requireNonDup percProg; requireNonDup dex; requireNonDup quote; requireNonDup pvProg
  requireNonDup vault; requireNonDup receipt; requireNonDup sMint; requireNonDup jMint; requireNonDup pda
  requireNonDup pfl; requireNonDup pins; requireNonDup cashTok
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  -- program ids: Toly's Core and PercolatorVault as pinned by the upgrade authority (council r1 #6)
  checkPins pins percProg pvProg progId
  -- Core Dex
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
  requireKeyEq (AccountView.keyPtr quote) (AccountView.dataPtr dex + DexOff.quoteMint) TErr.mintMismatch
  -- the PV vault: Toly's, owned by pvProg, bound to this Core and dex
  PercolatorVault.checkPvVault vault (AccountView.keyPtr pvProg)
  let vData := AccountView.dataPtr vault
  requireNoQueue vData
  -- a withdrawal from a vault with positions in `k` markets takes `12 + 2k` accounts and `cpiPvAny` forwards 16: with a third market,
  -- a position there would stop every exit (1018; council track-programs-r7). The vault's market list never changes
  SolanaM.require ((← loadU8 vData PercolatorVault.PvOff.allowedCount) <= 2) TErr.badParams
  requireKeyEq (vData + PercolatorVault.PvOff.percProg) (AccountView.keyPtr percProg) TErr.pvMismatch
  requireKeyEq (vData + PercolatorVault.PvOff.dex) (AccountView.keyPtr dex) TErr.pvMismatch
  requireKeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) (AccountView.keyPtr pfl) TErr.pvMismatch
  -- the PV receipt: fresh, owned by pvProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) (AccountView.keyPtr pvProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PercolatorVault.PvRecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr receipt) 0) == 0) Err.accountAlreadyInitialized
  -- parameters
  let bump ← loadU8 ix.ptr 1
  let targetBps ← loadU64 ix.ptr 8
  let minBps ← loadU64 ix.ptr 16
  let wdDelay ← loadU64 ix.ptr 24
  let window ← loadU64 ix.ptr 32
  SolanaM.require (targetBps <= BPS_DEN && minBps <= BPS_DEN) TErr.badParams
  SolanaM.require (wdDelay >= (← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots) &&
                   wdDelay > (← loadU64 vData PercolatorVault.PvOff.lockupSlots) &&
                   wdDelay <= PercolatorVault.MAX_PV_WITHDRAW_DELAY) TErr.badParams
  SolanaM.require (window >= 1 && window <= wdDelay) TErr.badParams
  let lEvery ← loadU64 ix.ptr 40
  let lWindow ← loadU64 ix.ptr 48
  SolanaM.require (lWindow >= 1 && lWindow < lEvery) TErr.badParams
  -- v10: room for exits in every cycle that no deposit can lock (`deposit_never_blocks`)
  SolanaM.require ((← checkedAdd64 lWindow (← loadU64 vData PercolatorVault.PvOff.lockupSlots)) < lEvery) TErr.badParams
  -- the PDA
  SolanaM.require (!(← AccountView.isSigner pda)) TErr.badPda
  verifyPda3 TAG_ETRN (AccountView.keyPtr cfg) bump progId (AccountView.keyPtr pda) TErr.badPda
  -- share mints: classic SPL, fresh, authority = PDA, no freeze, same decimals as the quote mint
  let qDec ← loadU8 (AccountView.dataPtr quote) 44
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr sMint) (AccountView.keyPtr jMint))) PErr.aliasedAccounts
  let mintOk (m : AccountView) : SolanaM Unit := do
    SolanaM.require (← LeanSVM.Token2022.keyIsSplToken (AccountView.ownerPtr m)) TErr.mintMismatch
    SolanaM.require ((← AccountView.dataLen m) == 82) TErr.mintMismatch
    let d := AccountView.dataPtr m
    SolanaM.require ((← loadU32 d 0) == 1) TErr.mintMismatch
    SolanaM.require (← pubkeyEq (d + 4) (AccountView.keyPtr pda)) TErr.mintMismatch
    SolanaM.require ((← loadU64 d 36) == 0) TErr.mintMismatch
    SolanaM.require ((← loadU8 d 44) == qDec) TErr.mintMismatch
    SolanaM.require ((← loadU8 d 45) == 1) TErr.mintMismatch
    SolanaM.require ((← loadU32 d 46) == 0) TErr.mintMismatch
  mintOk sMint
  mintOk jMint
  -- the cash account (v6): quote, owned by the PDA, no delegate, not native, no close authority
  checkTok cashTok (AccountView.keyPtr quote) (AccountView.keyPtr pda) TErr.badDestination
  let cd := AccountView.dataPtr cashTok
  SolanaM.require ((← loadU8 cd 72) == 0 && (← loadU8 cd 109) == 0 && (← loadU8 cd 129) == 0) TErr.badDestination
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_ETRN
  storeU8  cData CfgOff.version 6
  storeU8  cData CfgOff.pdaBump bump
  storeU8  cData CfgOff.nVaults 1
  pubkeyCopy (cData + CfgOff.percProg)    (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.dex)         (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.quoteMint)   (AccountView.keyPtr quote)
  pubkeyCopy (cData + CfgOff.pvProg)      (AccountView.keyPtr pvProg)
  pubkeyCopy (cData + CfgOff.pvVault)     (AccountView.keyPtr vault)
  pubkeyCopy (cData + CfgOff.pvReceipt)   (AccountView.keyPtr receipt)
  pubkeyCopy (cData + CfgOff.pvPortfolio) (AccountView.keyPtr pfl)
  pubkeyCopy (cData + CfgOff.seniorMint)  (AccountView.keyPtr sMint)
  pubkeyCopy (cData + CfgOff.juniorMint)  (AccountView.keyPtr jMint)
  pubkeyCopy (cData + CfgOff.cashTok)     (AccountView.keyPtr cashTok)
  storeU64 cData CfgOff.seniorTargetBps targetBps
  storeU64 cData CfgOff.juniorMinBps minBps
  storeU64 cData CfgOff.withdrawDelay wdDelay
  storeU64 cData CfgOff.exitWindow window
  storeU64 cData CfgOff.launchEvery lEvery
  storeU64 cData CfgOff.launchWindow lWindow
  log64 EVT_INIT targetBps minBps wdDelay window

/-- v10: old tranches (vault with a withdraw delay). A vault can keep profit that is never paid (bad debt in one of its
    markets). After a day in which no `Sync(spot)` saw it paid, a batch may be launched all the same; the leavers then
    leave their part of that profit behind, as with any PV withdrawal (council track-programs-r5: they were locked in for ever). -/
def STUCK_SLOTS : UInt64 := 216_000

/-- Op 2 (`Sync`): permissionless. Accounts (>= 7): `0. cfg (W)`, `1. seniorMint`, `2. juniorMint`, `3. vault`,
    `4. receipt`, `5. vaultPfl`, `6. percProg`, then the open legs' `Market` accounts (read-only). Re-reads both classes'
    live supply, reconciles an external settle of the queue (`checkPvState`), runs Toly's `loadFreshPvNav` (the open legs must be
    refreshed in this slot) and crystallises the gain above the high-water mark. Ix data: `[2]` or `[2, 1]` (spot:
    v6, PV's withdraw spot rule `pvCheckDepositSpotAligned` (PV:852) on the open legs, whose `ammCtx` and one live feed
    per market follow the markets; records `spotSlot`, which `LaunchBatch` needs, and since when the vault has had unpaid profit, `stuckSlot`). -/
def handleSync (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let sMint    ← AccountView.nextCursor cfg
  let jMint    ← AccountView.nextCursor sMint
  let vault    ← AccountView.nextCursor jMint
  let receipt  ← AccountView.nextCursor vault
  let vaultPfl ← AccountView.nextCursor receipt
  let percProg ← AccountView.nextCursor vaultPfl
  requireNonDup cfg; requireNonDup sMint; requireNonDup jMint; requireNonDup vault; requireNonDup receipt
  requireNonDup vaultPfl; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkPvAccounts cData vault receipt vaultPfl percProg
  classMint cData 0 sMint
  classMint cData 1 jMint
  let slot ← getSlot
  let _r ← checkPvState cData (AccountView.dataPtr receipt) slot
  -- spot flag (ix[1] = 1): an open vault's `ammCtx` and one live feed per market follow the markets
  let spot := ix.len >= 2 && (← loadU8 ix.ptr 1) == 1
  let open_ := (← loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalIm) != 0
  let k ← if spot && open_ then do
      SolanaM.require (n >= 8 && (n - 8) % 2 == 0) TErr.badTail
      pure ((n - 8) >>> 1)
    else pure (n - 7)
  let sym ← freshNavSym (AccountView.dataPtr vault) vaultPfl percProg k slot 2
  if spot then
    -- the launch prices like a PV deposit (PV:1299-1305, Issue #121): no unpaid `posPnl` (council r7: such a launch moved
    -- value to outside PV LPs). v10: `LaunchBatch` checks that itself; here only since when it is so (`STUCK_SLOTS`)
    let stuck ← loadU64 cData CfgOff.stuckSlot
    if sym then
      if stuck != 0 then storeU64 cData CfgOff.stuckSlot 0
    else
      -- v11: a look that is more than a day old proves nothing about the time since: the day starts again
      let seen ← loadU64 cData CfgOff.spotSlot
      if stuck == 0 || slot > seen && slot - seen > STUCK_SLOTS then storeU64 cData CfgOff.stuckSlot slot
    let mktStart ← if n > 7 then AccountView.nextCursor percProg else pure 0
    let mCtx ← stackAlloc 24
    storeU64 mCtx 0  mktStart
    storeU64 mCtx 8  (AccountView.keyPtr percProg)
    storeU64 mCtx 16 k
    PercolatorVault.pvCheckDepositSpotAligned (AccountView.dataPtr vault) vaultPfl percProg mCtx true
    storeU64 cData CfgOff.spotSlot slot
  let nav ← poolNav cData (AccountView.dataPtr vault) (AccountView.dataPtr receipt) (AccountView.dataPtr vaultPfl)
  syncCfg cData nav
  storeU64 cData CfgOff.navLast nav
  storeU64 cData CfgOff.lastSyncSlot slot
  log64 EVT_SYNC nav (← loadU64 cData CfgOff.seniorClaim) (← loadU64 cData CfgOff.hwNav) slot

/-- Op 1 (`Deposit`): `user` receives SPL tranche shares for `amount` quote atoms that PV pulls straight from the
    user's OWN token account `userTok`, on which the user approved the tranche PDA as SPL delegate (council r1 #8).
    Only in the first `launchWindow` slots of every `launchEvery` (v10, 1100: a deposit restarts PV's lockup for all exits). The depositor is minted on
    `min(aEff, amount)` (v6, D3: the class prices anticipate the open batch's forfeit, `poolNav`).
    Accounts (>= 15): `0. cfg (W)`, `1. user (S)`, `2. shareMint (W)`, `3. userShareTok (W)`, `4. pvProg`, then the
    PV `DepositVault` account list (PV:1246) exactly as Toly's `pvDeposit` builds it: `vault, receipt,
    tranchePda (depositor), userTok (W), dex, vaultPfl, mint, dexVault, tokProg, percProg, trailing legs / ammCtx / feeds`.
    Ix data (24 B): `[1, class, pad×6, amount, minSharesOut]`. -/
def handleDeposit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 15 && ix.len >= 24) Err.invalidInstructionData
  let user         ← AccountView.nextCursor cfg
  let shareMint    ← AccountView.nextCursor user
  let userShareTok ← AccountView.nextCursor shareMint
  let pvProg       ← AccountView.nextCursor userShareTok
  let vault        ← AccountView.nextCursor pvProg
  let receipt      ← AccountView.nextCursor vault
  let pda          ← AccountView.nextCursor receipt
  let userTok      ← AccountView.nextCursor pda
  let dex          ← AccountView.nextCursor userTok
  let vaultPfl     ← AccountView.nextCursor dex
  let mint         ← AccountView.nextCursor vaultPfl
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup user; requireNonDup shareMint
  requireNonDup userShareTok; requireNonDup pvProg; requireNonDup vault; requireNonDup receipt
  requireNonDup pda; requireNonDup userTok; requireNonDup dex; requireNonDup vaultPfl; requireNonDup mint
  requireNonDup dexVault; requireNonDup tokProg; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  let cls ← loadU8 ix.ptr 1
  classOk cls
  let amount ← loadU64 ix.ptr 8
  let minOut ← loadU64 ix.ptr 16
  SolanaM.require (amount > 0) TErr.badParams
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  requireKeyEq (AccountView.keyPtr dex)  (cData + CfgOff.dex) TErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) TErr.mintMismatch
  checkTranchePda cfg pda progId
  checkTok userTok (AccountView.keyPtr mint) (AccountView.keyPtr user) TErr.badDestination
  PercolatorVault.checkSplTokenProg tokProg
  classMint cData cls shareMint
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  let slot ← getSlot
  let _r ← checkPvState cData rData slot
  requireNoQueue vData
  -- the deposit gate (theorem `deposit_never_blocks`): a deposit restarts PV's lockup of the receipt that pays every exit
  let every ← loadU64 cData CfgOff.launchEvery
  SolanaM.require (every > 0 && slot % every < (← loadU64 cData CfgOff.launchWindow)) TErr.depositWindow
  -- pre-state (freshness is enforced by the PV CPI below; a stale leg reverts the whole transaction)
  let navPre ← poolNav cData vData rData pData
  syncCfg cData navPre
  let preTok ← tokAmount userTok
  SolanaM.require (preTok >= amount) TErr.navMismatch
  let bump ← loadU8 cData CfgOff.pdaBump
  cpiPvAny pvProg vault (n - 5) 2 amount 0 (AccountView.keyPtr cfg) bump
  SolanaM.require ((← tokAmount userTok) == preTok - amount) TErr.navMismatch -- PV pulled exactly `amount`
  recordPvState cData rData
  let navPost ← poolNav cData vData rData pData
  SolanaM.require (navPost > navPre) TErr.navMismatch
  let aEff := navPost - navPre
  let aPay := if aEff < amount then aEff else amount
  let m ← applyDeposit cData cls navPre navPost aEff aPay
  SolanaM.require (m >= minOut) TErr.slippage
  tokenMintToSigned tokProg shareMint userShareTok pda m TAG_ETRN (AccountView.keyPtr cfg) bump
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSyncSlot slot
  log64 EVT_DEPOSIT (cls.toUInt64) aEff m navPost

/-- Common ticket / cfg checks: a live ticket of this cfg. -/
def checkOpenTicket (cfg ticket : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ticket) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ticket) == TktOff.size) Err.invalidAccountData
  let t := AccountView.dataPtr ticket
  SolanaM.require ((← loadU32 t TktOff.magic) == MAGIC_ETKT) PErr.invalidMagic
  requireKeyEq (t + TktOff.cfg) (AccountView.keyPtr cfg) TErr.ticketMismatch

/-- Close a ticket: drop its remaining PV shares from the tickets' total and the open-ticket counters (a launched
    ticket also leaves the launched / batch counts), zero it, tombstone it and return its rent to `wallet`. -/
@[noinline] def closeTicket (cData : Ptr) (ticket wallet : AccountView) (launched : Bool) : SolanaM Unit := do
  let t := AccountView.dataPtr ticket
  storeU64 cData CfgOff.tktPv (← checkedSub64 (← loadU64 cData CfgOff.tktPv) (← loadU64 t TktOff.pvShares))
  storeU64 cData CfgOff.openValue (← checkedSub64 (← loadU64 cData CfgOff.openValue) (← loadU64 t TktOff.claim))
  storeU64 cData CfgOff.openTickets (← checkedSub64 (← loadU64 cData CfgOff.openTickets) 1)
  if launched then
    storeU64 cData CfgOff.launchedOpen (← checkedSub64 (← loadU64 cData CfgOff.launchedOpen) 1)
    if (← loadU64 cData CfgOff.batchActive) == 1 then
      storeU64 cData CfgOff.batchEligible (← checkedSub64 (← loadU64 cData CfgOff.batchEligible) 1)
  zeroWords t 0 (TktOff.size >>> 3)
  storeU32 t TktOff.magic MAGIC_CLOSED
  let tl ← AccountView.lamports ticket
  let wl ← AccountView.lamports wallet
  AccountView.setLamports wallet (← checkedAdd64 wl tl)
  AccountView.setLamports ticket 0

/-- A ticket is launched once it is materialised (state 1) or its class's group was launched after it was requested
    (`ticketNo <= grpSeq`; every unlaunched ticket of the class at that launch is in the group). -/
@[noinline] def isLaunched (cData t : Ptr) : SolanaM Bool := do
  if (← loadU8 t TktOff.state) == 1 then pure true
  else do
    let cls ← loadU8 t TktOff.class_
    let g ← loadU64 cData (if cls == 0 then CfgOff.grpSeqS else CfgOff.grpSeqJ)
    pure ((← loadU64 t TktOff.ticketNo) <= g)

/-- Materialise a launched ticket: its pro-rata part of its group's PV shares and launch value (`matU`; the last
    ticket of the group takes the rest, `mat_le`). -/
@[noinline] def materialize (cData t : Ptr) : SolanaM Unit := do
  let cls ← loadU8 t TktOff.class_
  let base := if cls == 0 then CfgOff.grpSRemSh else CfgOff.grpJRemSh
  let s ← loadU64 t TktOff.shares
  let remSh  ← loadU64 cData base
  let remPv  ← loadU64 cData (base + 8)
  let remVal ← loadU64 cData (base + 16)
  SolanaM.require (remSh > 0 && s <= remSh) TErr.ticketMismatch
  -- v6b: a partially launched junior group: this ticket's launched shares, the rest is owed back (op 11 mints it)
  let fill ← if cls == 1 then loadU64 cData CfgOff.grpJFill else pure remSh
  let part ← if cls == 1 then matU s remSh fill else pure s
  if cls == 1 then
    storeU64 cData CfgOff.grpJFill (← checkedSub64 fill part)
    storeU64 t TktOff.back (← checkedSub64 s part)
  -- v10 (council track-programs-r5): PV shares and value for the launched shares only. By the requested shares a ticket
  -- whose launched part rounds to 0 got all its shares back and PV shares too
  let x ← if part == 0 then pure 0 else matU part fill remPv
  let v ← if part == 0 then pure 0 else matU part fill remVal
  storeU64 cData base (remSh - s)
  storeU64 cData (base + 8) (← checkedSub64 remPv x)
  storeU64 cData (base + 16) (← checkedSub64 remVal v)
  storeU64 t TktOff.pvShares x
  storeU64 t TktOff.claim v
  storeU8 t TktOff.state 1
  storeU64 cData CfgOff.openValue (← checkedAdd64 (← loadU64 cData CfgOff.openValue) v)
  log64 EVT_MATERIALIZE (← loadU64 t TktOff.ticketNo) s x v

/-- Junior request (v6): the class keeps its cover if every escrowed junior share (this request included) left at the
    junior price now. Accounts after `tokProg`: `vault, receipt, vaultPfl, percProg, open legs' markets`.
    v10: on a vault without a delay the cover is checked when the ticket is paid (`directExit`), not here: tickets that
    only wait must not keep other juniors from asking. Returns `true` then. -/
@[noinline] def juniorRequestCover (cData : Ptr) (tokProg : AccountView) (n shares : UInt64) : SolanaM Bool := do
  SolanaM.require (n >= 10) Err.notEnoughAccountKeys
  let vault    ← AccountView.nextCursor tokProg
  let receipt  ← AccountView.nextCursor vault
  let vaultPfl ← AccountView.nextCursor receipt
  let percProg ← AccountView.nextCursor vaultPfl
  requireNonDup vault; requireNonDup receipt; requireNonDup vaultPfl; requireNonDup percProg
  checkPvAccounts cData vault receipt vaultPfl percProg
  if (← loadU64 (AccountView.dataPtr vault) PercolatorVault.PvOff.withdrawDelaySlots) == 0 then return true
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let slot ← getSlot
  let _r ← checkPvState cData rData slot
  requireFreshNav vData vaultPfl percProg (n - 10) slot 2
  let nav ← poolNav cData vData rData (AccountView.dataPtr vaultPfl)
  let claim ← loadU64 cData CfgOff.seniorClaim
  let sj ← loadU64 cData CfgOff.juniorShares
  let pj ← checkedAdd64 (← loadU64 cData CfgOff.pendJ) shares
  SolanaM.require (pj < sj) TErr.badParams
  let vj := nav - (if nav < claim then nav else claim)
  let out ← mulDiv64 pj vj sj
  let post := nav - out
  let vj2 := post - (if post < claim then post else claim)
  SolanaM.require (vj2 >= (← ceilBpsU claim (← loadU64 cData CfgOff.juniorMinBps))) TErr.coverViolated
  return false

/-- Op 3 (`RequestExit`, v6): ESCROW only. The user's `shares` are burned from its token account and stay in the
    class (`pendS` / `pendJ`, inside `S` / `Sj`): no price is fixed and no PV call is made, so the model request moves no
    value (model: `request_cancel_price_neutral`; handler: rows TL1/TG1/TA1). The group of escrowed shares is priced and converted at the next scheduled
    `LaunchBatch` (forward pricing, council r5 veto). A junior request must keep the cover if every escrowed junior
    left now (`juniorRequestCover`). Accounts (>= 6): `0. cfg (W)`, `1. ticket (W,S)` fresh `TktOff.size` B owned by
    this program, `2. user (S)`, `3. userShareTok (W)`, `4. shareMint (W)`, `5. tokProg`; junior: then `vault, receipt,
    vaultPfl, percProg, markets`. Ix data (16 B): `[3, class, pad×6, shares]`. -/
def handleRequestExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 6 && ix.len >= 16) Err.invalidInstructionData
  let ticket       ← AccountView.nextCursor cfg
  let user         ← AccountView.nextCursor ticket
  let userShareTok ← AccountView.nextCursor user
  let shareMint    ← AccountView.nextCursor userShareTok
  let tokProg      ← AccountView.nextCursor shareMint
  requireNonDup cfg; requireNonDup ticket; requireNonDup user; requireNonDup userShareTok
  requireNonDup shareMint; requireNonDup tokProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  -- the ticket: fresh, owned by this program, signs its own init
  SolanaM.require (← AccountView.isSigner ticket) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable ticket) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ticket) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ticket) == TktOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr ticket) 0) == 0) Err.accountAlreadyInitialized
  let cls ← loadU8 ix.ptr 1
  classOk cls
  let shares ← loadU64 ix.ptr 8
  SolanaM.require (shares > 0) TErr.badParams
  PercolatorVault.checkSplTokenProg tokProg
  classMint cData cls shareMint
  let direct ← if cls == 1 then juniorRequestCover cData tokProg n shares else pure false
  -- escrow: the shares leave the holder (user-signed SPL burn) and stay in the class
  tokenBurn tokProg userShareTok shareMint user shares
  let pOff := if cls == 0 then CfgOff.pendS else CfgOff.pendJ
  let cOff := if cls == 0 then CfgOff.pendCntS else CfgOff.pendCntJ
  storeU64 cData pOff (← checkedAdd64 (← loadU64 cData pOff) shares)
  storeU64 cData cOff (← checkedAdd64 (← loadU64 cData cOff) 1)
  storeU64 cData CfgOff.openTickets (← checkedAdd64 (← loadU64 cData CfgOff.openTickets) 1)
  let tno ← checkedAdd64 (← loadU64 cData CfgOff.ticketSeq) 1
  storeU64 cData CfgOff.ticketSeq tno
  -- v10: a junior ticket that holds no cover may be cancelled at any time (`handleCancelExit`)
  if direct then storeU64 cData CfgOff.jSkipSeq tno
  let slot ← getSlot
  let t := AccountView.dataPtr ticket
  zeroWords t 0 (TktOff.size >>> 3)
  storeU32 t TktOff.magic MAGIC_ETKT
  storeU8  t TktOff.class_ cls
  storeU8  t TktOff.state 0
  pubkeyCopy (t + TktOff.cfg) (AccountView.keyPtr cfg)
  pubkeyCopy (t + TktOff.owner) (AccountView.keyPtr user)
  storeU64 t TktOff.shares shares
  storeU64 t TktOff.requestSlot slot
  storeU64 t TktOff.ticketNo tno
  log64 EVT_REQUEST (cls.toUInt64) shares 0 tno

/-- Op 5 (`CancelExit`, v6): an UNLAUNCHED ticket's escrow goes back to its owner, exactly `shares` re-minted: the
    state after `request; anything; cancel` is, in the model, the state after `anything` (`toggle_noop_S` / `toggle_noop_J`: model-level; handler: rows TL1/TG1/TA1). Refused
    once the ticket's group was launched (1108: from then on the ticket is a PV position and cannot be undone). A
    junior ticket on a vault with a delay may cancel only after a launch skipped the junior group for cover (1108 before:
    a junior's request holds cover capacity there, so it cannot be squatted for free), and never in the request's own slot. Accounts (7): `0. cfg (W)`, `1. ticket (W)`,
    `2. user (W,S)` (= ticket owner, gets the rent), `3. shareMint (W)`, `4. userShareTok (W)`, `5. tokProg`,
    `6. tranchePda`. Ix data: `[5]`. -/
def handleCancelExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 1) Err.invalidInstructionData
  let ticket       ← AccountView.nextCursor cfg
  let user         ← AccountView.nextCursor ticket
  let shareMint    ← AccountView.nextCursor user
  let userShareTok ← AccountView.nextCursor shareMint
  let tokProg      ← AccountView.nextCursor userShareTok
  let pda          ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup ticket; requireNonDup user; requireNonDup shareMint
  requireNonDup userShareTok; requireNonDup tokProg; requireNonDup pda
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable ticket) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable user) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkOpenTicket cfg ticket progId
  let t := AccountView.dataPtr ticket
  requireKeyEq (AccountView.keyPtr user) (t + TktOff.owner) TErr.ticketMismatch
  checkTranchePda cfg pda progId
  PercolatorVault.checkSplTokenProg tokProg
  let cls ← loadU8 t TktOff.class_
  classMint cData cls shareMint
  -- only an unlaunched ticket (its escrow is still class shares)
  SolanaM.require (!(← isLaunched cData t)) TErr.notCancelable
  if cls == 1 then
    SolanaM.require ((← loadU64 t TktOff.ticketNo) <= (← loadU64 cData CfgOff.jSkipSeq)) TErr.notCancelable
  -- not in the request's own slot (council r5 TA1: no request + cancel round trip in one transaction; it would be the
  -- identity anyway, `toggle_noop_S`)
  SolanaM.require ((← getSlot) > (← loadU64 t TktOff.requestSlot)) TErr.notCancelable
  let s ← loadU64 t TktOff.shares
  let pOff := if cls == 0 then CfgOff.pendS else CfgOff.pendJ
  let cOff := if cls == 0 then CfgOff.pendCntS else CfgOff.pendCntJ
  storeU64 cData pOff (← checkedSub64 (← loadU64 cData pOff) s)
  storeU64 cData cOff (← checkedSub64 (← loadU64 cData cOff) 1)
  let bump ← loadU8 cData CfgOff.pdaBump
  tokenMintToSigned tokProg shareMint userShareTok pda s TAG_ETRN (AccountView.keyPtr cfg) bump
  log64 EVT_CANCEL (← loadU64 t TktOff.ticketNo) s (cls.toUInt64) 0
  closeTicket cData ticket user false

/-- Op 11 (`Materialize`): permissionless. Gives a launched ticket its part of its group (`materialize`); a ticket
    whose part is 0 PV shares (rounding dust of a tiny ticket) is closed, its rent back to its owner (outside a
    settled batch). v6b: a junior ticket of a partially launched group gets the rest of its escrow minted back to the
    owner's junior token account (exactly `shares - launched part`; CompleteExit / ClaimSettled refuse such a ticket
    until this ran, 1111). Accounts (3, +4 when shares are owed back): `0. cfg (W)`, `1. ticket (W)`,
    `2. ownerWallet (W)`, `3. juniorMint (W)`, `4. ownerJuniorTok (W; token owner = ticket owner)`, `5. tokProg`,
    `6. tranchePda`. Ix data: `[11]`. -/
def handleMaterialize (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let ticket ← AccountView.nextCursor cfg
  let wallet ← AccountView.nextCursor ticket
  requireNonDup cfg; requireNonDup ticket; requireNonDup wallet
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable ticket) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable wallet) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkOpenTicket cfg ticket progId
  let t := AccountView.dataPtr ticket
  requireKeyEq (AccountView.keyPtr wallet) (t + TktOff.owner) TErr.ticketMismatch
  SolanaM.require ((← loadU8 t TktOff.state) == 0) TErr.notEligible
  SolanaM.require (← isLaunched cData t) TErr.notEligible
  materialize cData t
  -- v6b: the part of a partially launched junior ticket that was not launched goes back to its holder, exactly
  let back ← loadU64 t TktOff.back
  if back > 0 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    let shareMint ← AccountView.nextCursor wallet
    let ownerTok  ← AccountView.nextCursor shareMint
    let tokProg   ← AccountView.nextCursor ownerTok
    let pda       ← AccountView.nextCursor tokProg
    requireNonDup shareMint; requireNonDup ownerTok; requireNonDup tokProg; requireNonDup pda
    classMint cData 1 shareMint
    checkTok ownerTok (AccountView.keyPtr shareMint) (t + TktOff.owner) TErr.badDestination
    checkTranchePda cfg pda progId
    PercolatorVault.checkSplTokenProg tokProg
    storeU64 cData CfgOff.jBack (← checkedSub64 (← loadU64 cData CfgOff.jBack) back)
    storeU64 t TktOff.back 0
    tokenMintToSigned tokProg shareMint ownerTok pda back TAG_ETRN (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.pdaBump)
  if (← loadU64 t TktOff.pvShares) == 0 && (← loadU64 cData CfgOff.extActive) == 0 then
    closeTicket cData ticket wallet true

/-- Launch the senior group: `V = floor(pS * min(NAV, C) / S)` at the class price of this slot, in
    `Q = floor(V * T / cap)` PV shares of the launched tickets; the claim falls by its pro-rata part (`step6 .slaunch`,
    = the v5 request of the whole group: `launch_projects`, `slaunch_no_transfer`). Skipped when `Q = 0`. -/
@[noinline] def launchSenior (cData : Ptr) (nav cap totSh : UInt64) : SolanaM (UInt64 × UInt64) := do
  let p ← loadU64 cData CfgOff.pendS
  if p == 0 then return (0, 0)
  let ss ← loadU64 cData CfgOff.seniorShares
  let claim ← loadU64 cData CfgOff.seniorClaim
  SolanaM.require (p < ss) TErr.badParams
  let vs := if nav < claim then nav else claim
  let v ← mulDiv64 p vs ss
  let q ← mulDiv64 v totSh cap
  if q == 0 then return (0, 0)
  let c ← mulDiv64 p claim ss
  storeU64 cData CfgOff.seniorClaim (← checkedSub64 claim c)
  storeU64 cData CfgOff.seniorShares (ss - p)
  storeU64 cData CfgOff.tktPv (← checkedAdd64 (← loadU64 cData CfgOff.tktPv) q)
  storeU64 cData CfgOff.grpSRemSh p
  storeU64 cData CfgOff.grpSRemPv q
  storeU64 cData CfgOff.grpSRemVal v
  storeU64 cData CfgOff.grpSeqS (← loadU64 cData CfgOff.ticketSeq)
  storeU64 cData CfgOff.launchedOpen
    (← checkedAdd64 (← loadU64 cData CfgOff.launchedOpen) (← loadU64 cData CfgOff.pendCntS))
  storeU64 cData CfgOff.pendS 0
  storeU64 cData CfgOff.pendCntS 0
  return (v, q)

/-- Launch the junior group at the junior price of this slot (`step6 .jlaunch`) if the junior value left after it
    still covers `ceil(C * juniorMinBps / 10^4)` (council r5 O3/D1: the cover is checked on the state the launch leaves).
    v6b (self-attack J1): if the whole group does not fit, launch `l = floor((vj - need) * Sj / vj)` of its `p` escrowed
    shares (`jroom_le`), pro rata over the group's tickets; each ticket's rest is owed back to its holder (`jBack`, minted
    by op 11): `jcan (p - l)` then the full launch of `l` (`jpartial_projects`). No room (or 0 PV shares) = skip: the
    juniors stay escrowed and may cancel (`jSkipSeq`). -/
@[noinline] def launchJunior (cData : Ptr) (nav cap totSh recSh : UInt64) : SolanaM (UInt64 × UInt64) := do
  let p ← loadU64 cData CfgOff.pendJ
  if p == 0 then return (0, 0)
  let sj ← loadU64 cData CfgOff.juniorShares
  let claim ← loadU64 cData CfgOff.seniorClaim
  SolanaM.require (p < sj) TErr.badParams
  let vj := nav - (if nav < claim then nav else claim)
  let need ← ceilBpsU claim (← loadU64 cData CfgOff.juniorMinBps)
  let tkt0 ← loadU64 cData CfgOff.tktPv
  -- the whole group first
  let vF ← mulDiv64 p vj sj
  let qF ← mulDiv64 vF totSh cap
  let tF ← checkedAdd64 tkt0 qF
  let navF ← if qF > 0 && tF < recSh then navU recSh tF cap totSh else pure 0
  let fullOk := qF > 0 && tF < recSh && navF - (if navF < claim then navF else claim) >= need
  -- else the room the cover leaves
  let l ← if fullOk then pure p else if vj > need then mulDiv64 (vj - need) sj vj else pure 0
  let l := if l < p then l else p
  let v ← if fullOk then pure vF else mulDiv64 l vj sj
  let q ← if fullOk then pure qF else mulDiv64 v totSh cap
  let tkt' ← checkedAdd64 tkt0 q
  let nav2 ← if q > 0 && tkt' < recSh then navU recSh tkt' cap totSh else pure 0
  let vj2 := nav2 - (if nav2 < claim then nav2 else claim)
  if l == 0 || q == 0 || tkt' >= recSh || vj2 < need then
    storeU64 cData CfgOff.jSkipSeq (← loadU64 cData CfgOff.ticketSeq)
    return (0, 0)
  storeU64 cData CfgOff.juniorShares (sj - l)
  storeU64 cData CfgOff.tktPv tkt'
  storeU64 cData CfgOff.grpJRemSh p
  storeU64 cData CfgOff.grpJRemPv q
  storeU64 cData CfgOff.grpJRemVal v
  storeU64 cData CfgOff.grpJFill l
  storeU64 cData CfgOff.jBack (← checkedAdd64 (← loadU64 cData CfgOff.jBack) (p - l))
  storeU64 cData CfgOff.grpSeqJ (← loadU64 cData CfgOff.ticketSeq)
  storeU64 cData CfgOff.launchedOpen
    (← checkedAdd64 (← loadU64 cData CfgOff.launchedOpen) (← loadU64 cData CfgOff.pendCntJ))
  storeU64 cData CfgOff.pendJ 0
  storeU64 cData CfgOff.pendCntJ 0
  return (v, q)

/-- Op 6 (`LaunchBatch`, v6; v10: only for a tranche on a vault with a withdraw delay, 1117): permissionless, only in the scheduled windows `slot % launchEvery < launchWindow`. With
    PV's spot rule for withdrawals (`pvCheckDepositSpotAligned`, PV:852, the rule of PV's own `WithdrawVault`) and a
    synced claim, converts each class's escrowed group at the class price of THIS slot (`launchSenior`, then
    `launchJunior` at the updated NAV) and asks PV `RequestWithdrawVault` (PV:1573) for every launched ticket's PV
    shares (`tktPv`). The previous groups must all be materialised (1111), no
    settled batch may be open (1110). Records PV's queue as the expected receipt state.
    Accounts (>= 9): `0. cfg (W)`, `1. seniorMint`, `2. juniorMint`, `3. pvProg`, then the PV request list (Toly's
    `pvRequestWithdraw`): `vault (W), receipt (W), tranchePda (owner), vaultPfl, percProg, open legs' markets`.
    Requires a spot-aligned `Sync` in the same slot and PV's symmetric NAV (no unpaid posPnl) at this instruction too, or a day in which no such Sync saw it paid (1114). Ix data: `[6]`. -/
def handleLaunchBatch (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 9) Err.notEnoughAccountKeys
  let sMint    ← AccountView.nextCursor cfg
  let jMint    ← AccountView.nextCursor sMint
  let pvProg   ← AccountView.nextCursor jMint
  let vault    ← AccountView.nextCursor pvProg
  let receipt  ← AccountView.nextCursor vault
  let pda      ← AccountView.nextCursor receipt
  let vaultPfl ← AccountView.nextCursor pda
  let percProg ← AccountView.nextCursor vaultPfl
  requireNonDup cfg; requireNonDup sMint; requireNonDup jMint; requireNonDup pvProg; requireNonDup vault
  requireNonDup receipt; requireNonDup pda; requireNonDup vaultPfl; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  checkTranchePda cfg pda progId
  classMint cData 0 sMint
  classMint cData 1 jMint
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  let slot ← getSlot
  let settled ← checkPvState cData rData slot
  if settled then return ()
  -- v10: without a queue in PV there is nothing to batch: every ticket is paid by itself (`directExit`)
  let pvDelay ← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots
  SolanaM.require (pvDelay > 0) TErr.noBatch
  SolanaM.require ((← loadU64 cData CfgOff.batchActive) == 0) TErr.batchBusy
  SolanaM.require ((← loadU64 cData CfgOff.extActive) == 0) TErr.extSettled
  SolanaM.require ((← loadU64 cData CfgOff.grpSRemSh) == 0 && (← loadU64 cData CfgOff.grpJRemSh) == 0) TErr.groupOpen
  -- the launch window (deterministic schedule)
  let every ← loadU64 cData CfgOff.launchEvery
  SolanaM.require (every > 0 && slot % every < (← loadU64 cData CfgOff.launchWindow)) TErr.launchWindow
  -- PV's spot rule for an exit (PV:852, the rule of PV's own `WithdrawVault`): a `Sync` of THIS slot saw every open
  -- leg's mark equal its live feed (`spotSlot`; send `[Sync(spot), LaunchBatch]` in one transaction)
  SolanaM.require ((← loadU64 cData CfgOff.spotSlot) == slot) TErr.notAligned
  -- v6f (council r7 #7, A4): no unrealised posPnl at THIS instruction either, at every PV delay. Without it, posPnl
  -- that appears after a separate symmetric Sync(spot) in the same slot would be left out of the class price, which is
  -- the value move of both r7 vetoes (lanes/lean-earn-fix7/ROOTCAUSE.md). Markets: accounts 9.. (`n - 9`).
  let (capNow, capPnl) ← freshNavPair vData vaultPfl percProg (n - 9) slot 2
  if capNow != capPnl then
    let stuck ← loadU64 cData CfgOff.stuckSlot
    SolanaM.require (stuck > 0 && slot > stuck && slot - stuck > STUCK_SLOTS) TErr.notAligned
  -- the class prices of this slot (the PV request CPI below re-checks that the legs are fresh, mode 2)
  let nav0 ← poolNav cData vData rData pData
  syncCfg cData nav0
  let totSh ← loadU64 vData PercolatorVault.PvOff.totalShares
  let cap ← checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)
  let recSh ← loadU64 rData PercolatorVault.PvRecOff.shares
  SolanaM.require (cap > 0 && totSh > 0 && recSh >= 2) TErr.lastPvShare
  -- v12: priced on the vault's paid capital, with or without unpaid profit (`direct_worth`; council track-programs-r7: on `cap + posPnl`,
  -- as in v11, a leaver lost that part). PV's snapshot caps the payout at this price; `CloseBatch` keeps the cap in force
  let (vS, _) ← launchSenior cData nav0 cap totSh
  let nav1 ← poolNav cData vData rData pData
  let (vJ, _) ← launchJunior cData nav1 cap totSh recSh
  let tkt ← loadU64 cData CfgOff.tktPv
  if tkt == 0 then
    -- nothing to queue: only a junior group that waits for cover (its `jSkipSeq` is kept: those juniors may cancel)
    SolanaM.require ((← loadU64 cData CfgOff.pendJ) > 0) TErr.noTickets
    log64 EVT_LAUNCH 0 0 0 0
    return ()
  SolanaM.require (tkt < recSh) TErr.lastPvShare
  -- the NAV falls by at most the launched value (`request_nav_drop_le` per group); hw follows the flow
  let navEnd ← poolNav cData vData rData pData
  SolanaM.require (navEnd <= nav0 && nav0 - navEnd <= (← checkedAdd64 vS vJ)) TErr.navMismatch
  storeU64 cData CfgOff.hwNav (← checkedSub64 (← loadU64 cData CfgOff.hwNav) (nav0 - navEnd))
  let lastDep ← loadU64 rData PercolatorVault.PvRecOff.lastDepositSlot
  let lockup ← loadU64 vData PercolatorVault.PvOff.lockupSlots
  let wd ← loadU64 cData CfgOff.withdrawDelay
  let d := if pvDelay > wd then pvDelay else wd
  let u1 ← checkedAdd64 slot d
  let u2 ← checkedAdd64 lastDep lockup
  let u3 ← checkedAdd64 lastDep 1
  let u23 := if u2 > u3 then u2 else u3
  let unlock := if u1 > u23 then u1 else u23
  let bump ← loadU8 cData CfgOff.pdaBump
  cpiPvAny pvProg vault (n - 4) 5 tkt 0 (AccountView.keyPtr cfg) bump
  recordPvState cData rData
  SolanaM.require ((← loadU64 cData CfgOff.pvQueued) == tkt) TErr.pvStateMismatch
  let open_ ← loadU64 cData CfgOff.launchedOpen
  storeU64 cData CfgOff.batchActive 1
  storeU64 cData CfgOff.batchLaunchSeq (← loadU64 cData CfgOff.ticketSeq)
  storeU64 cData CfgOff.batchUnlock unlock
  storeU64 cData CfgOff.batchEligible open_
  storeU64 cData CfgOff.batchLaunchSlot slot
  storeU64 cData CfgOff.batchPv tkt
  storeU64 cData CfgOff.batchCount (← checkedAdd64 (← loadU64 cData CfgOff.batchCount) 1)
  storeU64 cData CfgOff.navLast navEnd
  storeU64 cData CfgOff.lastSyncSlot slot
  log64 EVT_LAUNCH vS vJ tkt unlock

/-- The profit of the vault's active legs that Core has booked and not paid (`posPnl`, the sum in PV's `loadFreshPvNav`; `f` = the data
    of the vault's own portfolio, which the caller has checked). -/
@[noinline] def bookedPnl (f : Ptr) : SolanaM UInt64 := do
  let leg (i : UInt64) : SolanaM UInt64 := do
    let l := f + PflOff.headerSize + i * PflOff.legStride
    if (← loadU8 l LegOff.active) == 0 then pure 0 else loadU64 l LegOff.posPnl
  let a ← checkedAdd64 (← leg 0) (← leg 1)
  let b ← checkedAdd64 (← leg 2) (← leg 3)
  let c ← checkedAdd64 (← leg 4) (← leg 5)
  let d ← checkedAdd64 (← leg 6) (← leg 7)
  checkedAdd64 (← checkedAdd64 a b) (← checkedAdd64 c d)

/-- Op 7 (`CloseBatch`): permissionless. Cancels the batch's PV request (PV `CancelWithdrawVault`, PV:1624) once every
    launched ticket is done or the batch is past `U + exitWindow` (an unfinished ticket keeps its PV shares and rides in
    the next batch). Not at expiry while the open queue forfeits (`exitCap < floor(pend*cap/T)`, 1115): the classes'
    price already holds that forfeit (`ancNavNat`), and a close would hand it back to the unpaid tickets (PORT-B
    observation 1: up to 40 USDC to one ticket). In that state every open ticket is payable by anyone at PV's cap
    (`strangerMayPay`, in part too; PV's IM exit gate, PV:1342-1345, can still refuse a payment and is not covered), which is the most it can be paid (`stranger_pays_cap`).
    v12: unpaid profit counts as if it were paid in that guard (`close_no_gain`), so nobody can wait out a batch and take a part of profit
    that is paid after it was closed. That needs a `Sync(spot)` in the same slot (1114: the legs are fresh, so all profit is booked). In that
    state too every ticket is payable by anyone (`CompleteExit`). A week after the expiry (`EXT_LONG_SLOTS`) the batch closes without it, so no
    batch stays open for good over profit that is never paid.
    Accounts (6): `0. cfg (W)`, `1. pvProg`, `2. vault (W)`, `3. receipt (W)`, `4. tranchePda`, `5. vaultPfl`.
    Ix data: `[7]`. -/
def handleCloseBatch (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let pvProg   ← AccountView.nextCursor cfg
  let vault    ← AccountView.nextCursor pvProg
  let receipt  ← AccountView.nextCursor vault
  let pda      ← AccountView.nextCursor receipt
  requireNonDup cfg; requireNonDup pvProg; requireNonDup vault; requireNonDup receipt; requireNonDup pda
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let vaultPfl ← AccountView.nextCursor pda
  requireNonDup vaultPfl
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr vault)   (cData + CfgOff.pvVault)   TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr receipt) (cData + CfgOff.pvReceipt) TErr.pvMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) (cData + CfgOff.pvProg)) TErr.pvMismatch
  checkTranchePda cfg pda progId
  let slot ← getSlot
  let settled ← checkPvState cData (AccountView.dataPtr receipt) slot
  if settled then return ()
  SolanaM.require ((← loadU64 cData CfgOff.batchActive) == 1) TErr.notPending
  let expiry ← checkedAdd64 (← loadU64 cData CfgOff.batchUnlock) (← loadU64 cData CfgOff.exitWindow)
  SolanaM.require ((← loadU64 cData CfgOff.batchEligible) == 0 || slot > expiry) TErr.batchOpen
  -- no forfeit handed back to unpaid tickets (the same `cap` as CompleteExit's stranger rule)
  requireKeyEq (AccountView.keyPtr vaultPfl) (cData + CfgOff.pvPortfolio) TErr.pvMismatch
  let rData := AccountView.dataPtr receipt
  let vData := AccountView.dataPtr vault
  let pend ← loadU64 rData PercolatorVault.PvRecOff.pendingWithdrawShares
  if pend > 0 && (← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots) > 0 then
    let pData := AccountView.dataPtr vaultPfl
    let cap ← checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)
    let capP ← if (← loadU64 cData CfgOff.batchEligible) == 0 || slot - expiry > EXT_LONG_SLOTS then pure cap else do
      SolanaM.require ((← loadU64 cData CfgOff.spotSlot) == slot) TErr.notAligned
      checkedAdd64 cap (← bookedPnl pData)
    let live ← mulDiv64 pend capP (← loadU64 vData PercolatorVault.PvOff.totalShares)
    SolanaM.require ((← loadU64 rData PercolatorVault.PvRecOff.exitCapPayout) >= live) TErr.forfeitOpen
  let bump ← loadU8 cData CfgOff.pdaBump
  if pend > 0 || (← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots) > 0 then
    cpiPv pvProg vault 3 6 0 0 (AccountView.keyPtr cfg) bump
  recordPvState cData (AccountView.dataPtr receipt)
  storeU64 cData CfgOff.batchActive 0
  storeU64 cData CfgOff.batchEligible 0
  storeU64 cData CfgOff.batchPv 0
  log64 EVT_CLOSE (← loadU64 cData CfgOff.batchLaunchSeq) (← loadU64 cData CfgOff.openTickets) slot 0

/-- v10: pays one ticket of a tranche on a vault WITHOUT a withdraw delay, by itself: no batch, no launch, no schedule. Only its
    owner may (signature), once `withdrawDelay` slots have passed since the request. Nobody else can start, price, hold up
    or finish it, and it holds up nobody else. The value of the tranche shares is the class value of this slot on the
    vault's capital, after `syncCfg`: senior `x * min(NAV, C) / S`, junior `x * (NAV - C) / Sj`. It is paid with
    `directQ` PV shares in the same instruction, at the price PV pays any holder: nothing less than that value but rounding
    (`direct_worth`), and nothing is taken from those who stay (`direct_nav_drop_le`, `direct_others_senior`,
    `direct_others_junior`, `direct_burn_le`). A junior exit must leave the cover of the seniors (1007; ask for fewer
    shares then). `maxShares` counts tranche shares here. A whole ticket worth 0 may be closed for 0. -/
@[noinline] def directExit (cData t : Ptr) (ticket wallet pvProg vault receipt destTok vaultPfl percProg : AccountView)
    (cfg : AccountView) (ixLen : UInt64) (ixPtr : Ptr) (n slot : UInt64) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner wallet) Err.missingRequiredSignature
  -- never a ticket that an earlier version of this program launched in a batch (its shares left the class then)
  SolanaM.require (!(← isLaunched cData t)) TErr.notEligible
  SolanaM.require (slot >= (← checkedAdd64 (← loadU64 t TktOff.requestSlot) (← loadU64 cData CfgOff.withdrawDelay)))
    TErr.delayActive
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  let b ← loadU64 t TktOff.shares
  let maxSh ← if ixLen >= 9 then loadU64 ixPtr 1 else pure 0
  let x := if maxSh > 0 && maxSh < b then maxSh else b
  let cls ← loadU8 t TktOff.class_
  let shOff := if cls == 0 then CfgOff.seniorShares else CfgOff.juniorShares
  -- the class value of `x` shares now
  let nav ← poolNav cData vData rData pData
  syncCfg cData nav
  let claim ← loadU64 cData CfgOff.seniorClaim
  let sh ← loadU64 cData shOff
  SolanaM.require (x < sh) TErr.badParams
  let vs := if nav < claim then nav else claim
  let v ← mulDiv64 x (if cls == 0 then vs else nav - vs) sh
  -- the PV shares that pay it
  let (cap, _) ← freshCapPnl vData vaultPfl percProg (n - 16) slot
  let totSh ← loadU64 vData PercolatorVault.PvOff.totalShares
  SolanaM.require (cap > 0 && totSh > 0) TErr.lastPvShare
  let q ← mulDiv64 v totSh cap
  SolanaM.require (q < (← loadU64 rData PercolatorVault.PvRecOff.shares)) TErr.lastPvShare
  let expected ← mulDiv64 q cap totSh
  SolanaM.require (expected > 0 || x == b) TErr.exitTooSmall
  let preDest ← tokAmount destTok
  if expected > 0 then
    cpiPvAny pvProg vault (n - 5) 3 q 0 (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.pdaBump)
  let paid := (← tokAmount destTok) - preDest
  SolanaM.require (paid == expected) TErr.navMismatch
  let minOut ← if ixLen >= 17 then loadU64 ixPtr 9 else pure 0
  SolanaM.require (paid >= minOut) TErr.slippage
  recordPvState cData rData
  -- the shares leave the class, and a senior takes the same part of the claim along
  storeU64 cData shOff (sh - x)
  let pOff := if cls == 0 then CfgOff.pendS else CfgOff.pendJ
  storeU64 cData pOff (← checkedSub64 (← loadU64 cData pOff) x)
  let claim' ← if cls == 0 then checkedSub64 claim (← mulDiv64 x claim sh) else pure claim
  storeU64 cData CfgOff.seniorClaim claim'
  let navPost ← poolNav cData vData rData pData
  -- `direct_nav_drop_le`; the high-water mark follows the flow
  SolanaM.require ((← checkedAdd64 navPost v) >= nav) TErr.navMismatch
  if navPost < nav then
    storeU64 cData CfgOff.hwNav (← checkedSub64 (← loadU64 cData CfgOff.hwNav) (nav - navPost))
  if cls == 1 then
    let vj2 := navPost - (if navPost < claim' then navPost else claim')
    SolanaM.require (vj2 >= (← ceilBpsU claim' (← loadU64 cData CfgOff.juniorMinBps))) TErr.coverViolated
  storeU64 t TktOff.shares (b - x)
  storeU64 t TktOff.paid (← checkedAdd64 (← loadU64 t TktOff.paid) paid)
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSyncSlot slot
  log64 EVT_COMPLETE (← loadU64 t TktOff.ticketNo) x paid (b - x)
  if x == b then
    let cOff := if cls == 0 then CfgOff.pendCntS else CfgOff.pendCntJ
    storeU64 cData cOff (← checkedSub64 (← loadU64 cData cOff) 1)
    closeTicket cData ticket wallet false

/-- Op 4 (`CompleteExit`). On a PV vault without a delay: `directExit`. On one with a delay: pays a launched ticket of the open batch once `slot >= U` (materialising it first): burns
    `x` of the ticket's OWN PV shares (all, or `maxShares` for an owner partial: PV's per-withdraw exit gate,
    PV:1342-1345) and the owner gets exactly what PV pays for them, `min(floor(x*cap/T), floor(x*exitCap/pending))`
    (PV:894-905; checked to the atom). No class pays or receives anything: the classes' anticipated NAV cannot fall
    (`anc_complete_mono`, checked). Who may pay (`strangerMayPay`): anyone, when PV pays
    the burn its snapshot cap (`capLim <= live`: the most it will ever pay), in full or in part, or past the batch's expiry while the
    vault has unpaid profit (v12: such a batch cannot be closed); otherwise (a dip, or PV delay 0) the owner's signature. A partial shrinks the ticket's launch value pro rata and must leave a remainder
    worth >= 1 atom.
    Accounts (>= 16): `0. cfg (W)`, `1. ticket (W)`, `2. ownerWallet (W)` (rent refund; the ticket owner; signer when
    required), `3. shareMint` (the ticket's class), `4. pvProg`, then the PV withdraw list (Toly's `pvWithdraw`): `vault,
    receipt, tranchePda (owner, W), destTok (W; token owner = ticket owner), dex, vaultPfl, vaultAuth, mint, dexVault,
    tokProg, percProg, legs / ammCtx / feeds`. Ix data: `[4]`, `[4, maxShares:u64]` (0 = the whole ticket)
    or `[4, maxShares:u64, minOut:u64]` (v7: 1009 when less would be paid).
    The accounts are the same for both kinds of vault. -/
def handleCompleteExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 16 && ix.len >= 1) Err.invalidInstructionData
  let ticket   ← AccountView.nextCursor cfg
  let wallet   ← AccountView.nextCursor ticket
  let shareMint ← AccountView.nextCursor wallet
  let pvProg   ← AccountView.nextCursor shareMint
  let vault    ← AccountView.nextCursor pvProg
  let receipt  ← AccountView.nextCursor vault
  let pda      ← AccountView.nextCursor receipt
  let destTok  ← AccountView.nextCursor pda
  let dex      ← AccountView.nextCursor destTok
  let vaultPfl ← AccountView.nextCursor dex
  let vaultAuth ← AccountView.nextCursor vaultPfl
  let mint     ← AccountView.nextCursor vaultAuth
  let dexVault ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor dexVault
  let percProg ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup ticket; requireNonDup wallet; requireNonDup shareMint; requireNonDup pvProg
  requireNonDup vault; requireNonDup receipt; requireNonDup pda; requireNonDup destTok; requireNonDup dex
  requireNonDup vaultPfl; requireNonDup vaultAuth; requireNonDup mint; requireNonDup dexVault; requireNonDup tokProg
  requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable ticket) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable wallet) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkOpenTicket cfg ticket progId
  let t := AccountView.dataPtr ticket
  requireKeyEq (AccountView.keyPtr wallet) (t + TktOff.owner) TErr.ticketMismatch
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  requireKeyEq (AccountView.keyPtr dex)  (cData + CfgOff.dex) TErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) TErr.mintMismatch
  checkTranchePda cfg pda progId
  checkTok destTok (AccountView.keyPtr mint) (t + TktOff.owner) TErr.badDestination
  PercolatorVault.checkSplTokenProg tokProg
  classMint cData (← loadU8 t TktOff.class_) shareMint
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  let slot ← getSlot
  let settled ← checkPvState cData rData slot
  if settled then return ()
  SolanaM.require ((← loadU64 cData CfgOff.extActive) == 0) TErr.extSettled
  if (← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots) == 0 then
    directExit cData t ticket wallet pvProg vault receipt destTok vaultPfl percProg cfg ix.len ix.ptr n slot
    return ()
  -- the ticket: launched (materialised here if it was not yet)
  SolanaM.require (← isLaunched cData t) TErr.notEligible
  if (← loadU8 t TktOff.state) == 0 then materialize cData t
  -- v6b: a partially launched junior ticket is materialised by op 11 first (its rest is minted back there)
  SolanaM.require ((← loadU64 t TktOff.back) == 0) TErr.groupOpen
  let b ← loadU64 t TktOff.pvShares
  if b == 0 then
    closeTicket cData ticket wallet true
    return ()
  -- the batch: open (every launched ticket rides in it) and unlocked (E5: both delays and PV's lockup)
  SolanaM.require ((← loadU64 cData CfgOff.batchActive) == 1) TErr.notPending
  SolanaM.require (slot >= (← loadU64 cData CfgOff.batchUnlock)) TErr.delayActive
  -- the burn: the ticket's own PV shares (all, or an owner partial)
  let maxSh ← if ix.len >= 9 then loadU64 ix.ptr 1 else pure 0
  let x := if maxSh > 0 && maxSh < b then maxSh else b
  let totSh ← loadU64 vData PercolatorVault.PvOff.totalShares
  let cap ← checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)
  SolanaM.require (cap > 0 && totSh > x) TErr.pvMismatch
  let pend ← loadU64 rData PercolatorVault.PvRecOff.pendingWithdrawShares
  let exitCap ← loadU64 rData PercolatorVault.PvRecOff.exitCapPayout
  let snap := (← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots) > 0
  SolanaM.require (!snap || (pend > 0 && x <= pend)) TErr.queueShort
  -- PV's payout for the burn (`pvPayNat`), the same formula PV applies in this transaction
  let live ← mulDiv64 x cap totSh
  let capLim ← if snap then mulDiv64 x exitCap pend else pure live
  let expected := if live < capLim then live else capLim
  let reqV ← loadU64 t TktOff.claim
  if !(strangerMayPayU snap live capLim) then
    if !(← AccountView.isSigner wallet) then
      -- v12: past the batch's expiry, while unpaid profit keeps it from being closed, anyone may pay a ticket what it is worth now
      SolanaM.require (slot > (← checkedAdd64 (← loadU64 cData CfgOff.batchUnlock) (← loadU64 cData CfgOff.exitWindow)))
        Err.missingRequiredSignature
      SolanaM.require ((← bookedPnl pData) > 0) Err.missingRequiredSignature
  -- v6d / v8 (`completeGate`, `batch_resolvable`): at least 1 atom, except a whole ticket that is worth 0 (paid 0)
  SolanaM.require (completeGateU snap live capLim (x == b)) TErr.exitTooSmall
  -- an owner partial must leave a remainder worth at least 1 atom (no stuck dust ticket)
  SolanaM.require (x == b || (← mulDiv64 (b - x) cap totSh) > 0) TErr.exitTooSmall
  let navPre ← poolNav cData vData rData pData
  let preDest ← tokAmount destTok
  let bump ← loadU8 cData CfgOff.pdaBump
  cpiPvAny pvProg vault (n - 5) 3 x 0 (AccountView.keyPtr cfg) bump
  let paid := (← tokAmount destTok) - preDest
  -- exactly PV's payout for the ticket's own shares
  SolanaM.require (paid == expected) TErr.navMismatch
  let minOut ← if ix.len >= 17 then loadU64 ix.ptr 9 else pure 0
  SolanaM.require (paid >= minOut) TErr.slippage
  recordPvState cData rData
  storeU64 cData CfgOff.tktPv (← checkedSub64 (← loadU64 cData CfgOff.tktPv) x)
  storeU64 t TktOff.pvShares (b - x)
  storeU64 t TktOff.paid (← checkedAdd64 (← loadU64 t TktOff.paid) paid)
  if x < b then
    -- a partial: the launch value left on the ticket shrinks pro rata to its PV shares (the stranger rule above)
    let dv ← mulDiv64 reqV x b
    storeU64 t TktOff.claim (reqV - dv)
    storeU64 cData CfgOff.openValue (← checkedSub64 (← loadU64 cData CfgOff.openValue) dv)
  let navPost ← poolNav cData vData rData pData
  -- `anc_complete_mono`: no class pays any part of a ticket, PV's forfeit was already in the class prices
  SolanaM.require (navPost >= navPre) TErr.navMismatch
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSyncSlot slot
  log64 EVT_COMPLETE (← loadU64 t TktOff.ticketNo) x paid (b - x)
  if x == b then closeTicket cData ticket wallet true

/-- Op 9 (`ClaimSettled`): after an external settle of the queue (upstream Op 9, `checkPvState`). Anybody may send it once
    the batch is final (`extFinal`); before that only the ticket's owner, who signs and names a minimum. Pays a launched ticket its
    pro-rata share of the settled cash, `floor(x * cashRem / sharesRem)` (the last ticket takes the rest, `matU`),
    to the owner's quote account, and closes it. Accounts (8): `0. cfg (W)`, `1. ticket (W)`, `2. ownerWallet (W)`
    (rent), `3. destTok (W; token owner = ticket owner)`, `4. cashTok (W)`, `5. tranchePda`, `6. tokProg`,
    `7. quoteMint`. Ix data: `[9]` or `[9, minOut:u64]` (needed when the owner claims early). -/
def handleClaimSettled (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 8) Err.notEnoughAccountKeys
  let ticket  ← AccountView.nextCursor cfg
  let wallet  ← AccountView.nextCursor ticket
  let destTok ← AccountView.nextCursor wallet
  let cashTok ← AccountView.nextCursor destTok
  let pda     ← AccountView.nextCursor cashTok
  let tokProg ← AccountView.nextCursor pda
  let mint    ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup ticket; requireNonDup wallet; requireNonDup destTok; requireNonDup cashTok
  requireNonDup pda; requireNonDup tokProg; requireNonDup mint
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable ticket) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable wallet) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkOpenTicket cfg ticket progId
  let t := AccountView.dataPtr ticket
  requireKeyEq (AccountView.keyPtr wallet) (t + TktOff.owner) TErr.ticketMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) TErr.mintMismatch
  checkTranchePda cfg pda progId
  checkTok destTok (AccountView.keyPtr mint) (t + TktOff.owner) TErr.badDestination
  PercolatorVault.checkSplTokenProg tokProg
  SolanaM.require ((← loadU64 cData CfgOff.extActive) != 0) TErr.notExt
  let slot ← getSlot
  creditCash cData cashTok slot
  if (← loadU64 cData CfgOff.extActive) != 2 then
    SolanaM.require ((← AccountView.isSigner wallet) && ix.len >= 9) TErr.extNotFinal
  let minOut ← if ix.len >= 9 then loadU64 ix.ptr 1 else pure 0
  SolanaM.require (← isLaunched cData t) TErr.notEligible
  if (← loadU8 t TktOff.state) == 0 then materialize cData t
  -- v6b: a partially launched junior ticket is materialised by op 11 first (its rest is minted back there)
  SolanaM.require ((← loadU64 t TktOff.back) == 0) TErr.groupOpen
  let x ← loadU64 t TktOff.pvShares
  let remSh ← loadU64 cData CfgOff.extSharesRem
  let remCash ← loadU64 cData CfgOff.extCashRem
  SolanaM.require (x <= remSh) TErr.ticketMismatch
  let pay ← if remSh == 0 then pure remCash else matU x remSh remCash
  SolanaM.require (pay >= minOut) TErr.slippage
  -- the ticket's part of what is owed leaves with it, so late cash can never pay it to somebody else (`claim_keeps_cap`)
  let owed ← loadU64 cData CfgOff.extCap
  let part ← if remSh == 0 then pure owed else matU x remSh owed
  storeU64 cData CfgOff.extCap (← checkedSub64 owed part)
  let bump ← loadU8 cData CfgOff.pdaBump
  if pay > 0 then
    tokenTransferCheckedSigned tokProg cashTok mint destTok pda pay
      (← loadU8 (AccountView.dataPtr mint) 44) TAG_ETRN (AccountView.keyPtr cfg) bump
  storeU64 cData CfgOff.extSharesRem (remSh - x)
  storeU64 cData CfgOff.extCashRem (← checkedSub64 remCash pay)
  storeU64 t TktOff.paid (← checkedAdd64 (← loadU64 t TktOff.paid) pay)
  storeU64 t TktOff.pvShares 0
  log64 EVT_CLAIM (← loadU64 t TktOff.ticketNo) x pay (remSh - x)
  closeTicket cData ticket wallet false
  let left ← checkedSub64 (← loadU64 cData CfgOff.extOpen) 1
  storeU64 cData CfgOff.extOpen left
  if left == 0 then storeU64 cData CfgOff.extActive 0

/-- Op 10 (`Sweep`): permissionless, while a settled batch has open tickets (1113 after). Upstream Op 9 may pay the settle to ANY quote
    account whose token owner is the tranche PDA: `Sweep` moves all of it into the pinned
    `cashTok` (`srcTok = cashTok` is refused as aliased, 109) and credits it to the settled batch. Accounts (7): `0. cfg (W)`, `1. receipt`, `2. srcTok (W; quote, token
    owner = PDA)`, `3. cashTok (W)`, `4. tranchePda`, `5. tokProg`, `6. quoteMint`. Ix data: `[10]`. -/
def handleSweep (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let receipt ← AccountView.nextCursor cfg
  let srcTok  ← AccountView.nextCursor receipt
  let cashTok ← AccountView.nextCursor srcTok
  let pda     ← AccountView.nextCursor cashTok
  let tokProg ← AccountView.nextCursor pda
  let mint    ← AccountView.nextCursor tokProg
  requireNonDup cfg; requireNonDup receipt; requireNonDup srcTok; requireNonDup cashTok; requireNonDup pda
  requireNonDup tokProg; requireNonDup mint
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  requireKeyEq (AccountView.keyPtr receipt) (cData + CfgOff.pvReceipt) TErr.pvMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) (cData + CfgOff.pvProg)) TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) TErr.mintMismatch
  checkTranchePda cfg pda progId
  PercolatorVault.checkSplTokenProg tokProg
  checkTok srcTok (AccountView.keyPtr mint) (AccountView.keyPtr pda) TErr.badDestination
  let slot ← getSlot
  let _r ← checkPvState cData (AccountView.dataPtr receipt) slot
  -- also after the day: the tickets still open get their own part, and no ticket gets the part of a closed one
  SolanaM.require ((← loadU64 cData CfgOff.extActive) != 0) TErr.notExt
  let amt ← tokAmount srcTok
  let bump ← loadU8 cData CfgOff.pdaBump
  if amt > 0 then
    tokenTransferCheckedSigned tokProg srcTok mint cashTok pda amt
      (← loadU8 (AccountView.dataPtr mint) 44) TAG_ETRN (AccountView.keyPtr cfg) bump
  creditCash cData cashTok slot
  log64 EVT_SWEEP amt (← loadU64 cData CfgOff.extCash) (← loadU64 cData CfgOff.extActive) slot
/-- Op 8 (`InitPins`): one-shot. Creates the singleton PDA `["etpn", bump]` that pins Toly's Core and PercolatorVault
    program ids on this cluster; this program's upgrade authority signs it (ProgramData check, the
    PositionCustody v2 / BufferTranche v2 pattern). Accounts (7): `0. pins (W)`, `1. authority (W,S)`, `2. selfProg`,
    `3. progData`, `4. percProg`, `5. pvProg`, `6. sysProg`. Ix data: `[8, bump]`. -/
@[noinline] def handleInitPins (input : Ptr) : SolanaM Unit := do
  let (n, pins, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 2) Err.invalidInstructionData
  let authority ← AccountView.nextCursor pins
  let selfProg  ← AccountView.nextCursor authority
  let progData  ← AccountView.nextCursor selfProg
  let percProg  ← AccountView.nextCursor progData
  let pvProg    ← AccountView.nextCursor percProg
  let sysProg   ← AccountView.nextCursor pvProg
  requireNonDup pins; requireNonDup authority; requireNonDup selfProg; requireNonDup progData
  requireNonDup percProg; requireNonDup pvProg; requireNonDup sysProg
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable authority) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable pins) Err.invalidAccountData
  SolanaM.require (!(← AccountView.isSigner pins)) TErr.badPins
  -- the upgrade authority: selfProg = this program (`Program { programdata }`), progData = `ProgramData { slot, Some(auth) }`
  requireKeyEq (AccountView.keyPtr selfProg) progId TErr.notUpgradeAuth
  SolanaM.require (← keyIsUpgradeableLoader (AccountView.ownerPtr selfProg)) TErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen selfProg) >= 36) TErr.notUpgradeAuth
  let spData := AccountView.dataPtr selfProg
  SolanaM.require ((← loadU32 spData 0) == 2) TErr.notUpgradeAuth
  SolanaM.require (← key4Eq (spData + 4) (AccountView.keyPtr progData)) TErr.notUpgradeAuth
  SolanaM.require (← keyIsUpgradeableLoader (AccountView.ownerPtr progData)) TErr.notUpgradeAuth
  SolanaM.require ((← AccountView.dataLen progData) >= 45) TErr.notUpgradeAuth
  let pdData := AccountView.dataPtr progData
  SolanaM.require ((← loadU32 pdData 0) == 3 && (← loadU8 pdData 12) == 1) TErr.notUpgradeAuth
  SolanaM.require (← keyAtEq (pdData + 13) (AccountView.keyPtr authority)) TErr.notUpgradeAuth
  -- the pins: two distinct executable programs, neither of them this one
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) TErr.progMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr pvProg) progId)) TErr.progMismatch
  SolanaM.require (← AccountView.isExecutable percProg) TErr.progMismatch
  SolanaM.require (← AccountView.isExecutable pvProg) TErr.progMismatch
  -- one-shot creation: the runtime derives the PDA from the seeds, so a pins key that is not PDA["etpn", bump] fails
  -- the signed CPIs
  SolanaM.require ((← AccountView.dataLen pins) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) (AccountView.keyPtr sysProg)) Err.accountAlreadyInitialized
  let bump ← loadU8 ix.ptr 1
  let curLam ← AccountView.lamports pins
  if curLam < PINS_RENT then
    systemTransfer sysProg authority pins (PINS_RENT - curLam)
  cpiAllocPins sysProg pins bump
  cpiAssignPins sysProg pins progId bump
  let d := AccountView.dataPtr pins
  zeroWords d 0 (PinsOff.size >>> 3)
  storeU32 d PinsOff.magic MAGIC_ETPN
  storeU8  d PinsOff.bump bump
  pubkeyCopy (d + PinsOff.percProg) (AccountView.keyPtr percProg)
  pubkeyCopy (d + PinsOff.pvProg)   (AccountView.keyPtr pvProg)
  log64 EVT_PINS 0 0 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitTranche input
  else if op == 1 then handleDeposit input
  else if op == 2 then handleSync input
  else if op == 3 then handleRequestExit input
  else if op == 4 then handleCompleteExit input
  else if op == 5 then handleCancelExit input
  else if op == 6 then handleLaunchBatch input
  else if op == 7 then handleCloseBatch input
  else if op == 8 then handleInitPins input
  else if op == 9 then handleClaimSettled input
  else if op == 10 then handleSweep input
  else if op == 11 then handleMaterialize input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.EarnTranche
