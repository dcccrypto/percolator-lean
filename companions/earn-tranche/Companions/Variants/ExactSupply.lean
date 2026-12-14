/-
  Companions.EarnTranche (v2: fixes for council lean-earn-r1)
  Senior/junior Earn tranches with fungible SPL share mints over Toly's UNMODIFIED
  `Percolator.PercolatorVault` (percolator-lean d8dee78 + lean-svm 4adb202), written in the style of
  his companions (zero admin after init, client pre-created program-owned accounts that sign their own
  initialisation, PDA authority `["etrn", cfg, bump]`, raw CPIs, pure `Nat` model + theorems in the file).

  What this program is: the TRANCHE PDA is the depositor and receipt owner of ONE PercolatorVault receipt
  (PV owner = depositor signer, PV:1262, 1283-1287; the receipt account signs its first deposit, PV:1279).
  Users hold SPL tranche shares; PV never sees them.

  Waterfall (the RC rule, `vault_lp_v18.rs:80` `tranche_split`): with `C` the senior claim and `NAV` the value of
  ALL the tranche's PV shares (exit tickets included: they stay in their class until they are paid),
      senior value = min(NAV, C),   junior value = NAV - senior value.
  `C` changes only at explicit events: a senior deposit (+a), a senior exit (-what it took out), and a GAIN
  crystallisation at `Sync`: `C += floor(floor((NAV - hw) * C / hw) * seniorTargetBps / 10^4)`, i.e. the senior keeps
  `seniorTargetBps` of ITS pro-rata part of every gain above the high-water mark `hw` (net of flows); the junior gets the
  rest. No bump while only dead senior shares exist.

  Share classes: the class share count is `S = SPL supply + dead + shares in open tickets`, read from the live mint
  (an external SPL Burn is a donation to the class; it can never freeze it).

  Exits (batched, v2): `RequestExit` burns the user's SPL shares into an `ExitTicket`; the shares STAY in the class
  (`pend*`) and keep its waterfall exposure. `LaunchBatch` (permissionless) asks PV `RequestWithdrawVault` for all but
  one of the receipt's PV shares; every ticket requested before the launch can be completed (permissionless) once the
  batch unlock `U = max(launch + max(PV delay, withdrawDelay), lastDeposit + lockup, lastDeposit + 1)` has passed, and is
  paid `min(claim at request, live class value of its shares)` with a partial PV `WithdrawVault`. `CloseBatch` cancels
  the PV request once every eligible ticket is done or `U + exitWindow` has passed. Deposits are refused while a batch is
  open and `slot + lockup >= U`, so no deposit can push PV's receipt lockup past a matured batch. One ticket can never
  hold the exit queue: any number of tickets ride in the same batch.

  Instructions (1-byte opcode):
  0 InitTranche  1 Deposit  2 Sync  3 RequestExit  4 CompleteExit  5 CancelExit  6 LaunchBatch  7 CloseBatch  8 InitPins

  Errors 1000-1019 and 1100-1119, events 171-179 (specs/README.md; 1090-1099 is the launcher's, 141-149 BufferTranche's).
-/
import LeanSVM
import LeanSVM.Token2022
import Percolator.Layout
import Percolator.PercolatorVault

namespace Companions.Variants.ExactSupply

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Pure tranche model and proofs (0 `sorry`, 0 custom axioms)

All amounts are `Nat` quote atoms / shares. The runtime code below mirrors these functions step for step
(the link `UInt64` runtime -> `Nat` model is by structure and by the e2e, like Toly's `PercolatorVault` model,
PV:128-443; it is not a refinement theorem). -/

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
    (so the senior claim never exceeds the highest NAV ever synced, net of flows). -/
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

/-- The program's guards of each event: deposits only into a whole tranche; an exit pays at most its class value. -/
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
  | [], s, hi, _ => hi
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
theorem mint_no_dilution (a S V : Nat) (hV : 0 < V) :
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
theorem exit_no_dilution (s S V d : Nat) (hs : s ≤ S) (hS : 0 < S) (hd : d ≤ exitNat s S V) :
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
    (`claim ≤ NAV`, the only state in which the program accepts deposits). -/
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

/-- **Ticket payout (E5, council r1 #3)**: a ticket is paid `min(claim at request, live class value of its shares)`:
    it keeps its class's loss exposure (junior-first) until completion and never gains after the request. -/
def ticketTarget (q s S V : Nat) : Nat := min q (exitNat s S V)

theorem ticket_target_le (q s S V : Nat) :
    ticketTarget q s S V ≤ q ∧ ticketTarget q s S V ≤ exitNat s S V := by
  unfold ticketTarget; omega

/-- A ticket's payout never beats holding: `target ≤ live value`, so filing a ticket ahead of a visible loss gains
    nothing over staying (the "exit ticket that outruns a visible loss" is closed). -/
theorem ticket_no_outrun (q s S V V' : Nat) (hloss : V' ≤ V) :
    ticketTarget q s S V' ≤ exitNat s S V := by
  unfold ticketTarget exitNat
  have : s * V' / S ≤ s * V / S := Nat.div_le_div_right (Nat.mul_le_mul_left s hloss)
  omega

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
theorem ticket_value_le_claim (q T cap : Nat) (hT : 0 < T) (hcap : 0 < cap) :
    pvSharesFor q T cap * cap / T ≤ q := by
  unfold pvSharesFor
  have h1 : q * T / cap * cap ≤ q * T := Nat.div_mul_le_self _ _
  have := Nat.div_le_div_right (c := T) h1
  rwa [Nat.mul_div_cancel _ hT] at this

/-- **E3 (ticket)**: burning the `b` PV shares lowers the pool NAV `floor(R*cap/T)` by at most the target `t`. -/
theorem ticket_pool_charge_le_claim (R q T cap : Nat) (hT : 0 < T) (hcap : 0 < cap)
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

/-- The deposit gate: a deposit at slot `d` while a batch is open is accepted only if `d + lockup < U`. Then PV's
    lockup of that deposit ends before `U` and the deposit slot is before `U`: **no deposit (by anyone) can make a
    matured batch revert with PV lockupActive 501** (council r1 #2). -/
def depositOpen (active : Bool) (d lockup U : Nat) : Bool := !active || decide (d + lockup < U)

theorem deposit_gate_keeps_lockup (d lockup U : Nat) (h : depositOpen true d lockup U = true) :
    d + lockup ≤ U ∧ d < U := by
  unfold depositOpen at h; simp at h; omega

/-- The unlock is bounded by the launch: `U ≤ launch + max(max(pvDelay, wd), max(lockup, 1))` (no third party can
    move it: it is fixed at launch from on-chain parameters). -/
theorem batch_unlock_bound (launch pvDelay wd lastDep lockup : Nat) (h : lastDep ≤ launch) :
    batchUnlock launch pvDelay wd lastDep lockup ≤ launch + max (max pvDelay wd) (max lockup 1) := by
  unfold batchUnlock; omega

/-- **Bounded exit time**: a ticket requested at slot `r` while an earlier batch (launched at `l0 ≤ r`) is open can be
    put in the next batch at the latest when the open one may be closed (`U0 + W + 1`), so it is completable by
    `r + 2*M + W + 1` with `M = max(max(pvDelay, wd), max(lockup, 1))`, whatever any third party does. -/
theorem exit_time_bounded (r l0 U0 W M l1 U1 : Nat) (hl0 : l0 ≤ r) (hU0 : U0 ≤ l0 + M) (hl1 : l1 ≤ U0 + W + 1)
    (hU1 : U1 ≤ l1 + M) : U1 ≤ r + 2 * M + W + 1 := by
  omega

/-- With `wd > lockup` every batch leaves a deposit window `[launch, U - lockup)` of at least `wd - lockup` slots. -/
theorem deposit_window_nonempty (launch pvDelay wd lastDep lockup : Nat) (h : lockup < wd) :
    launch + lockup < batchUnlock launch pvDelay wd lastDep lockup := by
  unfold batchUnlock; omega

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

/-- Junior value NOT queued to leave: `floor(Vj * (Sj - pending) / Sj)` (the cover never counts junior tickets). -/
def freeVal (v S pend : Nat) : Nat := v * (S - pend) / S

theorem free_val_le (v S pend : Nat) : freeVal v S pend ≤ v := by
  unfold freeVal
  rcases Nat.eq_zero_or_pos S with h0 | hpos
  · subst h0; simp
  · have : v * (S - pend) ≤ v * S := Nat.mul_le_mul_left v (Nat.sub_le S pend)
    have := Nat.div_le_div_right (c := S) this
    rwa [Nat.mul_div_cancel _ hpos] at this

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
  def supplyMismatch : UInt64 := 1014 -- v2: only if the live supply EXCEEDS the ledger (impossible: only the PDA mints)
  def navMismatch    : UInt64 := 1015
  def exitTooSmall   : UInt64 := 1016
  def lastPvShare    : UInt64 := 1017
  def badTail        : UInt64 := 1018
  def notPending     : UInt64 := 1019 -- v2: no batch open
  def depositWindow  : UInt64 := 1100 -- v2: deposit refused while an open batch is within PV's lockup of its unlock
  def notEligible    : UInt64 := 1101 -- v2: the ticket was requested after the open batch was launched
  def notUpgradeAuth : UInt64 := 1102
  def badPins        : UInt64 := 1103
  def batchOpen      : UInt64 := 1104 -- v2: CloseBatch before every eligible ticket is done and before U + exitWindow
  def noTickets      : UInt64 := 1105 -- v2: LaunchBatch with no open ticket
end TErr

/-! #### `TrancheCfg` (512 B), `ExitTicket` (128 B), `Pins` (72 B) -/

namespace CfgOff
  def size            : UInt64 := 512
  def magic           : UInt64 := 0   -- u32 "ETRN"
  def version         : UInt64 := 4   -- u8 (2)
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
  def seniorShares    : UInt64 := 320 -- u64 class count S = supply + dead + pending (re-read from the live mint)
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
  def pendSenior      : UInt64 := 432 -- u64 senior shares in open tickets (still in the class)
  def pendJunior      : UInt64 := 440
  def openTickets     : UInt64 := 448 -- u64
  def batchLaunchSlot : UInt64 := 456 -- u64 (informational)
  def batchCount      : UInt64 := 464 -- u64 (informational)
end CfgOff

namespace TktOff
  def size        : UInt64 := 128
  def magic       : UInt64 := 0   -- u32 "ETKT"
  def class_      : UInt64 := 4   -- u8 (0 senior, 1 junior)
  def cfg         : UInt64 := 8
  def owner       : UInt64 := 40  -- Pubkey (owner of the destination token account)
  def shares      : UInt64 := 72  -- u64 tranche shares (burned from SPL, still counted in the class)
  def claim       : UInt64 := 80  -- u64 q at request (the payout cap)
  def paid        : UInt64 := 88  -- u64 (0 while open)
  def requestSlot : UInt64 := 96
  def reserved    : UInt64 := 104
  def ticketNo    : UInt64 := 112
end TktOff

namespace PinsOff
  def size     : UInt64 := 72
  def magic    : UInt64 := 0   -- u32 "ETPN"
  def bump     : UInt64 := 4   -- u8
  def percProg : UInt64 := 8   -- Toly's Core on this cluster
  def pvProg   : UInt64 := 40  -- Toly's PercolatorVault on this cluster
end PinsOff

theorem tranche_layout_sizes_valid :
    CfgOff.batchCount + 8 ≤ CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    TktOff.ticketNo + 8 ≤ TktOff.size ∧ TktOff.size % 8 == 0 ∧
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

/-- Pool NAV from the raw PV state: `floor(receipt.shares * (capital + lockedMm) / totalShares)` (v2: ALL the tranche's
    PV shares; shares reserved by an open batch stay in the pool, as their tickets stay in their classes).
    Freshness is NOT checked here: every caller either runs Toly's `loadFreshPvNav` or CPIs a PV instruction that
    does (PV deposit / withdraw), which reverts the whole transaction on stale legs. 0 before the first deposit. -/
@[noinline] def poolNavRaw (vData rData pData : Ptr) : SolanaM UInt64 := do
  if (← loadU32 rData PercolatorVault.PvRecOff.magic) != PercolatorVault.MAGIC_PVREC then pure 0
  else do
    let totSh ← loadU64 vData PercolatorVault.PvOff.totalShares
    let recSh ← loadU64 rData PercolatorVault.PvRecOff.shares
    let cap   ← checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)
    if totSh == 0 then pure 0 else mulDiv64 recSh cap totSh

/-- `Sync` step on the stored state (`syncSt`): bump the senior claim by the senior's `bps` share of its pro-rata part
    `C / hw` of the gain above the high-water mark, only if a LIVE senior share exists (`S > dead`), and raise the
    high-water mark. -/
@[noinline] def syncCfg (cData : Ptr) (nav : UInt64) : SolanaM Unit := do
  let hw    ← loadU64 cData CfgOff.hwNav
  let claim ← loadU64 cData CfgOff.seniorClaim
  let ss    ← loadU64 cData CfgOff.seniorShares
  let sd    ← loadU64 cData CfgOff.seniorDead
  let bps   ← loadU64 cData CfgOff.seniorTargetBps
  let gain  := if nav > hw then nav - hw else 0
  let bump  ← if ss <= sd || hw == 0 || gain == 0 then pure 0 else do
    let pr ← mulDiv64 gain claim hw
    mulDiv64 pr bps BPS_DEN
  storeU64 cData CfgOff.seniorClaim (← checkedAdd64 claim bump)
  storeU64 cData CfgOff.hwNav (if nav > hw then nav else hw)

/-- Re-read a class's share count from its LIVE mint: `S = supply + dead + pending tickets` (council r1 #1). Only the
    PDA mints, so the live count can only be at or below the ledger; a lower count is an external burn = a donation to
    the class. Never freezes the class. -/
@[noinline] def resyncSupply (mint : AccountView) (cData : Ptr) (sharesOff deadOff pendOff : UInt64) : SolanaM Unit := do
  let supply ← loadU64 (AccountView.dataPtr mint) 36
  let live ← checkedAdd64 (← checkedAdd64 supply (← loadU64 cData deadOff)) (← loadU64 cData pendOff)
  SolanaM.require (live == (← loadU64 cData sharesOff) || (← loadU64 cData sharesOff) == 0) TErr.supplyMismatch -- (mutant: v1 exact supply)
  storeU64 cData sharesOff live

/-- Class pick: 0 = senior, 1 = junior (any other byte is refused). -/
def classOk (c : UInt8) : SolanaM Unit := SolanaM.require (c == 0 || c == 1) TErr.badParams

/-- `ceil(x * bps / 10^4)` on UInt64 (mirrors `ceilBps`). -/
def ceilBpsU (x bps : UInt64) : SolanaM UInt64 := mulDiv64Ceil x bps BPS_DEN

/-- `freeVal` on UInt64: junior value not queued to leave, `floor(v * (S - pend) / S)` (0 for an empty class). -/
def freeValU (v S pend : UInt64) : SolanaM UInt64 := do
  if S == 0 then pure 0 else do
    SolanaM.require (pend <= S) TErr.supplyMismatch
    mulDiv64 v (S - pend) S

/-- Model of a deposit of `aEff` into class `cls`, applied to the cfg (after `syncCfg navPre`):
    - senior: genesis `(a - DEAD, a)`, else `m = floor(a*Ss/C)`; `C += a`; junior unchanged;
    - junior: `pvMintSharesNat a Sj Vj`;
    both require a whole tranche (`NAV >= C`) and `hw += a` (net-of-flow high-water mark).
    Returns the minted share count. The junior cover (free junior value, junior tickets excluded) is enforced for
    senior deposits. -/
@[noinline] def applyDeposit (cData : Ptr) (cls : UInt8) (navPre navPost aEff : UInt64) : SolanaM UInt64 := do
  let claim ← loadU64 cData CfgOff.seniorClaim
  SolanaM.require (navPre >= claim) TErr.impaired
  let hw ← loadU64 cData CfgOff.hwNav
  storeU64 cData CfgOff.hwNav (← checkedAdd64 hw aEff)
  if cls == 0 then
    let ss ← loadU64 cData CfgOff.seniorShares
    let (m, newTot) ← if ss == 0 then do
        SolanaM.require (claim == 0 && aEff > DEAD) TErr.sharesZero
        pure (aEff - DEAD, aEff)
      else do
        SolanaM.require (claim > 0) TErr.sharesZero
        let m ← mulDiv64 aEff ss claim
        pure (m, ← checkedAdd64 ss m)
    SolanaM.require (m > 0) TErr.sharesZero
    if ss == 0 then storeU64 cData CfgOff.seniorDead (newTot - m)
    storeU64 cData CfgOff.seniorShares newTot
    let claim' ← checkedAdd64 claim aEff
    storeU64 cData CfgOff.seniorClaim claim'
    -- junior cover after the deposit: free junior value (junior tickets excluded) of Vj = NAV' - C'
    let vj ← checkedSub64 navPost claim'
    let vjFree ← freeValU vj (← loadU64 cData CfgOff.juniorShares) (← loadU64 cData CfgOff.pendJunior)
    let need ← ceilBpsU claim' (← loadU64 cData CfgOff.juniorMinBps)
    SolanaM.require (vjFree >= need) TErr.coverViolated
    pure m
  else
    let sj ← loadU64 cData CfgOff.juniorShares
    let vj ← checkedSub64 navPre claim
    let (m, newTot) ← if sj == 0 then do
        SolanaM.require (aEff > DEAD) TErr.sharesZero
        pure (aEff - DEAD, ← checkedAdd64 vj aEff)
      else do
        SolanaM.require (vj > 0) TErr.sharesZero
        let m ← mulDiv64 aEff sj vj
        pure (m, ← checkedAdd64 sj m)
    SolanaM.require (m > 0) TErr.sharesZero
    if sj == 0 then storeU64 cData CfgOff.juniorDead (newTot - m)
    storeU64 cData CfgOff.juniorShares newTot
    pure m

/-- Fresh-legs scan of Toly's PV over the `nMkts` market accounts that follow `percProg` (PV:749; `mode` 2 = the
    same-slot oracle rule of `RequestWithdrawVault`, 0 = the `WithdrawVault` rule). Reverts on a stale leg. -/
@[noinline] def requireFreshNav (vData : Ptr) (vaultPfl percProg : AccountView) (nMkts slot : UInt64) (mode : UInt8) :
    SolanaM Unit := do
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let (_, _) ← PercolatorVault.loadFreshPvNav vData vaultPfl percProg mCtx slot mode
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
@[noinline] def keyAtEq (p q : Ptr) : SolanaM Bool := do
  let buf ← stackAlloc 32
  memcpy buf p 32
  pubkeyEq buf q

/-- The initialised pins singleton (owned by this program, 72 B, magic "ETPN"; only `InitPins` writes it, and only
    the upgrade authority can run that). `percProg` and `pvProg` must be the pinned ids (council r1 #6). -/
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

/-- ONE outlined CPI into Toly's PercolatorVault (program `pvProg`) with EXACTLY `n` accounts (a literal at every call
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
    resyncSupply shareMint cData CfgOff.seniorShares CfgOff.seniorDead CfgOff.pendSenior
  else do
    requireKeyEq (AccountView.keyPtr shareMint) (cData + CfgOff.juniorMint) TErr.mintMismatch
    resyncSupply shareMint cData CfgOff.juniorShares CfgOff.juniorDead CfgOff.pendJunior

/-! ### Instructions -/

/-- Op 0 (`InitTranche`): one-shot immutable configuration. Accounts (12):
    `0. cfg (W,S)` fresh 512 B owned by this program, `1. percProg`, `2. dex`, `3. quoteMint`, `4. pvProg`,
    `5. pvVault` (Toly's PercolatorVault, owned by `pvProg`), `6. pvReceipt` (fresh 152 B owned by `pvProg`,
    magic 0: it signs its first deposit), `7. seniorMint`, `8. juniorMint` (fresh SPL mints, authority = the PDA,
    supply 0, no freeze authority, quote decimals), `9. tranchePda`, `10. pvPortfolio` (the vault's portfolio),
    `11. pins` (the `InitPins` singleton: `percProg` and `pvProg` must be the pinned ids, council r1 #6).
    Ix data (40 B): `[0, bump, pad×6, seniorTargetBps, juniorMinBps, withdrawDelay, exitWindow]`.
    Floors: `withdrawDelay >= PV delay`, `withdrawDelay > PV lockup` (every batch leaves a deposit window),
    `1 <= exitWindow <= withdrawDelay`. -/
def handleInitTranche (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 12 && ix.len >= 40) Err.invalidInstructionData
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
  requireNonDup cfg; requireNonDup percProg; requireNonDup dex; requireNonDup quote; requireNonDup pvProg
  requireNonDup vault; requireNonDup receipt; requireNonDup sMint; requireNonDup jMint; requireNonDup pda
  requireNonDup pfl; requireNonDup pins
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
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_ETRN
  storeU8  cData CfgOff.version 2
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
  storeU64 cData CfgOff.seniorTargetBps targetBps
  storeU64 cData CfgOff.juniorMinBps minBps
  storeU64 cData CfgOff.withdrawDelay wdDelay
  storeU64 cData CfgOff.exitWindow window
  log64 EVT_INIT targetBps minBps wdDelay window

/-- Op 2 (`Sync`): permissionless. Accounts (>= 5): `0. cfg (W)`, `1. vault`, `2. receipt`, `3. vaultPfl`,
    `4. percProg`, then the open legs' `Market` accounts (read-only). Runs Toly's `loadFreshPvNav` (every open leg
    refreshed in this slot) and crystallises the gain above the high-water mark. Ix data: `[2]`. -/
def handleSync (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let vault    ← AccountView.nextCursor cfg
  let receipt  ← AccountView.nextCursor vault
  let vaultPfl ← AccountView.nextCursor receipt
  let percProg ← AccountView.nextCursor vaultPfl
  requireNonDup cfg; requireNonDup vault; requireNonDup receipt; requireNonDup vaultPfl; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  checkPvAccounts cData vault receipt vaultPfl percProg
  let slot ← getSlot
  requireFreshNav (AccountView.dataPtr vault) vaultPfl percProg (n - 5) slot 2
  let nav ← poolNavRaw (AccountView.dataPtr vault) (AccountView.dataPtr receipt) (AccountView.dataPtr vaultPfl)
  syncCfg cData nav
  storeU64 cData CfgOff.navLast nav
  storeU64 cData CfgOff.lastSyncSlot slot
  log64 EVT_SYNC nav (← loadU64 cData CfgOff.seniorClaim) (← loadU64 cData CfgOff.hwNav) slot

/-- Op 1 (`Deposit`): `user` receives SPL tranche shares for `amount` quote atoms that PV pulls straight from the
    user's OWN token account `userTok`, on which the user approved the tranche PDA as SPL delegate (an `Approve` in the
    same transaction; council r1 #8: no shared staging account, so nobody can claim someone else's tokens).
    Refused while an open exit batch is within PV's lockup of its unlock (council r1 #2: a deposit can never re-lock a
    matured batch; the depositor can complete / close the batch first in the same transaction).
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
  -- the deposit gate (theorem `deposit_gate_keeps_lockup`)
  let slot ← getSlot
  if (← loadU64 cData CfgOff.batchActive) == 1 then
    let lockup ← loadU64 vData PercolatorVault.PvOff.lockupSlots
    SolanaM.require ((← checkedAdd64 slot lockup) < (← loadU64 cData CfgOff.batchUnlock)) TErr.depositWindow
  -- pre-state (freshness is enforced by the PV CPI below; a stale leg reverts the whole transaction)
  let navPre ← poolNavRaw vData rData pData
  syncCfg cData navPre
  let preTok ← tokAmount userTok
  SolanaM.require (preTok >= amount) TErr.navMismatch
  let bump ← loadU8 cData CfgOff.pdaBump
  cpiPvAny pvProg vault (n - 5) 2 amount 0 (AccountView.keyPtr cfg) bump
  SolanaM.require ((← tokAmount userTok) == preTok - amount) TErr.navMismatch -- PV pulled exactly `amount`
  let navPost ← poolNavRaw vData rData pData
  SolanaM.require (navPost > navPre) TErr.navMismatch
  let aEff := navPost - navPre
  SolanaM.require (aEff <= amount) TErr.navMismatch -- a deposit can only lose PV rounding dust, never gain
  let m ← applyDeposit cData cls navPre navPost aEff
  SolanaM.require (m >= minOut) TErr.slippage
  tokenMintToSigned tokProg shareMint userShareTok pda m TAG_ETRN (AccountView.keyPtr cfg) bump
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSyncSlot slot
  log64 EVT_DEPOSIT (cls.toUInt64) aEff m navPost

/-- Common ticket / cfg checks of `CompleteExit` and `CancelExit`: a live ticket of this cfg. -/
def checkOpenTicket (cfg ticket : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ticket) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen ticket) == TktOff.size) Err.invalidAccountData
  let t := AccountView.dataPtr ticket
  SolanaM.require ((← loadU32 t TktOff.magic) == MAGIC_ETKT) PErr.invalidMagic
  requireKeyEq (t + TktOff.cfg) (AccountView.keyPtr cfg) TErr.ticketMismatch

/-- Close a ticket: drop it from the class's pending count and the open-ticket counters, zero it, tombstone it and
    return its rent to `wallet` (as `PercolatorVault.pvApplyWithdrawReceipt`). -/
@[noinline] def closeTicket (cData : Ptr) (ticket wallet : AccountView) : SolanaM Unit := do
  let t := AccountView.dataPtr ticket
  let cls ← loadU8 t TktOff.class_
  let s ← loadU64 t TktOff.shares
  let pOff := if cls == 0 then CfgOff.pendSenior else CfgOff.pendJunior
  storeU64 cData pOff (← checkedSub64 (← loadU64 cData pOff) s)
  storeU64 cData CfgOff.openTickets (← checkedSub64 (← loadU64 cData CfgOff.openTickets) 1)
  if (← loadU64 cData CfgOff.batchActive) == 1 then
    if (← loadU64 t TktOff.ticketNo) <= (← loadU64 cData CfgOff.batchLaunchSeq) then
      storeU64 cData CfgOff.batchEligible (← checkedSub64 (← loadU64 cData CfgOff.batchEligible) 1)
  zeroWords t 0 (TktOff.size >>> 3)
  storeU32 t TktOff.magic MAGIC_CLOSED
  let tl ← AccountView.lamports ticket
  let wl ← AccountView.lamports wallet
  AccountView.setLamports wallet (← checkedAdd64 wl tl)
  AccountView.setLamports ticket 0

/-- Op 3 (`RequestExit`): the user burns `shares` of a class into an `ExitTicket`. The shares STAY in the class
    (`pend*`; the class count `S` is unchanged) and keep its waterfall exposure until the ticket is paid; `claim` =
    their class value now caps the payout. No PV call: the ticket rides in the next exit batch (any number of tickets
    per batch, council r1 #5). A junior request must leave the free junior value (junior tickets excluded) at the cover.
    Accounts (>= 10): `0. cfg (W)`, `1. ticket (W,S)` fresh `TktOff.size` B owned by this program, `2. user (S)`,
    `3. userShareTok (W)`, `4. shareMint (W)`, `5. tokProg`, `6. vault`, `7. receipt`, `8. vaultPfl`, `9. percProg`,
    then the open legs' markets (Toly's freshness scan, `RequestWithdrawVault` rule).
    Ix data (24 B): `[3, class, pad×6, shares, minClaim]`. -/
def handleRequestExit (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 10 && ix.len >= 24) Err.invalidInstructionData
  let ticket       ← AccountView.nextCursor cfg
  let user         ← AccountView.nextCursor ticket
  let userShareTok ← AccountView.nextCursor user
  let shareMint    ← AccountView.nextCursor userShareTok
  let tokProg      ← AccountView.nextCursor shareMint
  let vault        ← AccountView.nextCursor tokProg
  let receipt      ← AccountView.nextCursor vault
  let vaultPfl     ← AccountView.nextCursor receipt
  let percProg     ← AccountView.nextCursor vaultPfl
  requireNonDup cfg; requireNonDup ticket; requireNonDup user; requireNonDup userShareTok
  requireNonDup shareMint; requireNonDup tokProg; requireNonDup vault
  requireNonDup receipt; requireNonDup vaultPfl; requireNonDup percProg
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
  let minClaim ← loadU64 ix.ptr 16
  SolanaM.require (shares > 0) TErr.badParams
  checkPvAccounts cData vault receipt vaultPfl percProg
  PercolatorVault.checkSplTokenProg tokProg
  classMint cData cls shareMint
  let vData := AccountView.dataPtr vault
  let slot ← getSlot
  requireFreshNav vData vaultPfl percProg (n - 10) slot 2
  let navPre ← poolNavRaw vData (AccountView.dataPtr receipt) (AccountView.dataPtr vaultPfl)
  syncCfg cData navPre
  let claim1 ← loadU64 cData CfgOff.seniorClaim
  let ss ← loadU64 cData CfgOff.seniorShares
  let sj ← loadU64 cData CfgOff.juniorShares
  let vs := if navPre < claim1 then navPre else claim1
  let vj := navPre - vs
  let sx := if cls == 0 then ss else sj
  let vx := if cls == 0 then vs else vj
  SolanaM.require (sx > 0) TErr.badParams
  let q ← mulDiv64 shares vx sx
  SolanaM.require (q > 0 && q >= minClaim) TErr.exitTooSmall
  let pOff := if cls == 0 then CfgOff.pendSenior else CfgOff.pendJunior
  let pend' ← checkedAdd64 (← loadU64 cData pOff) shares
  if cls == 1 then
    -- junior cover: the junior value NOT queued to leave must still cover `ceil(C * juniorMinBps / 10^4)`
    let need ← ceilBpsU claim1 (← loadU64 cData CfgOff.juniorMinBps)
    SolanaM.require ((← freeValU vj sj pend') >= need) TErr.coverViolated
  -- the user's SPL shares are burned (user-signed); the class count S is unchanged (supply - s, pending + s)
  tokenBurn tokProg userShareTok shareMint user shares
  storeU64 cData pOff pend'
  storeU64 cData CfgOff.openTickets (← checkedAdd64 (← loadU64 cData CfgOff.openTickets) 1)
  let tno ← checkedAdd64 (← loadU64 cData CfgOff.ticketSeq) 1
  storeU64 cData CfgOff.ticketSeq tno
  storeU64 cData CfgOff.navLast navPre
  storeU64 cData CfgOff.lastSyncSlot slot
  let t := AccountView.dataPtr ticket
  zeroWords t 0 (TktOff.size >>> 3)
  storeU32 t TktOff.magic MAGIC_ETKT
  storeU8  t TktOff.class_ cls
  pubkeyCopy (t + TktOff.cfg) (AccountView.keyPtr cfg)
  pubkeyCopy (t + TktOff.owner) (AccountView.keyPtr user)
  storeU64 t TktOff.shares shares
  storeU64 t TktOff.claim q
  storeU64 t TktOff.requestSlot slot
  storeU64 t TktOff.ticketNo tno
  log64 EVT_REQUEST (cls.toUInt64) shares q tno

/-- Op 6 (`LaunchBatch`): permissionless. Asks PV `RequestWithdrawVault` (PV:1573) for all but one of the receipt's PV
    shares, so every open ticket (all requested before now) can be paid from it. Fixes the batch unlock
    `U = max(slot + max(PV delay, withdrawDelay), lastDeposit + lockup, lastDeposit + 1)` (`batchUnlock`).
    Accounts (>= 7): `0. cfg (W)`, `1. pvProg`, then the PV request list (Toly's `pvRequestWithdraw`):
    `vault (W), receipt (W), tranchePda (owner), vaultPfl, percProg, open legs' markets`. Ix data: `[6]`. -/
def handleLaunchBatch (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let pvProg   ← AccountView.nextCursor cfg
  let vault    ← AccountView.nextCursor pvProg
  let receipt  ← AccountView.nextCursor vault
  let pda      ← AccountView.nextCursor receipt
  let vaultPfl ← AccountView.nextCursor pda
  let percProg ← AccountView.nextCursor vaultPfl
  requireNonDup cfg; requireNonDup pvProg; requireNonDup vault; requireNonDup receipt; requireNonDup pda
  requireNonDup vaultPfl; requireNonDup percProg
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  checkTranchePda cfg pda progId
  SolanaM.require ((← loadU64 cData CfgOff.batchActive) == 0) TErr.batchBusy
  let open_ ← loadU64 cData CfgOff.openTickets
  SolanaM.require (open_ > 0) TErr.noTickets
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let recSh ← loadU64 rData PercolatorVault.PvRecOff.shares
  SolanaM.require (recSh >= 2) TErr.lastPvShare
  let slot ← getSlot
  let lastDep ← loadU64 rData PercolatorVault.PvRecOff.lastDepositSlot
  let lockup ← loadU64 vData PercolatorVault.PvOff.lockupSlots
  let pvDelay ← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots
  let wd ← loadU64 cData CfgOff.withdrawDelay
  let d := if pvDelay > wd then pvDelay else wd
  let u1 ← checkedAdd64 slot d
  let u2 ← checkedAdd64 lastDep lockup
  let u3 ← checkedAdd64 lastDep 1
  let u23 := if u2 > u3 then u2 else u3
  let unlock := if u1 > u23 then u1 else u23
  let bump ← loadU8 cData CfgOff.pdaBump
  cpiPvAny pvProg vault (n - 2) 5 (recSh - 1) 0 (AccountView.keyPtr cfg) bump
  storeU64 cData CfgOff.batchActive 1
  storeU64 cData CfgOff.batchLaunchSeq (← loadU64 cData CfgOff.ticketSeq)
  storeU64 cData CfgOff.batchUnlock unlock
  storeU64 cData CfgOff.batchEligible open_
  storeU64 cData CfgOff.batchLaunchSlot slot
  storeU64 cData CfgOff.batchCount (← checkedAdd64 (← loadU64 cData CfgOff.batchCount) 1)
  log64 EVT_LAUNCH (← loadU64 cData CfgOff.ticketSeq) open_ (recSh - 1) unlock

/-- Op 7 (`CloseBatch`): permissionless. Cancels the batch's PV request (PV `CancelWithdrawVault`, PV:1624) once every
    eligible ticket is done or the batch is past `U + exitWindow` (an unfinished ticket rides in the next batch).
    Accounts (5): `0. cfg (W)`, `1. pvProg`, `2. vault (W)`, `3. receipt (W)`, `4. tranchePda`. Ix data: `[7]`. -/
def handleCloseBatch (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let pvProg   ← AccountView.nextCursor cfg
  let vault    ← AccountView.nextCursor pvProg
  let receipt  ← AccountView.nextCursor vault
  let pda      ← AccountView.nextCursor receipt
  requireNonDup cfg; requireNonDup pvProg; requireNonDup vault; requireNonDup receipt; requireNonDup pda
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr vault)   (cData + CfgOff.pvVault)   TErr.pvMismatch
  requireKeyEq (AccountView.keyPtr receipt) (cData + CfgOff.pvReceipt) TErr.pvMismatch
  checkTranchePda cfg pda progId
  SolanaM.require ((← loadU64 cData CfgOff.batchActive) == 1) TErr.notPending
  let slot ← getSlot
  let expiry ← checkedAdd64 (← loadU64 cData CfgOff.batchUnlock) (← loadU64 cData CfgOff.exitWindow)
  SolanaM.require ((← loadU64 cData CfgOff.batchEligible) == 0 || slot > expiry) TErr.batchOpen
  let bump ← loadU8 cData CfgOff.pdaBump
  cpiPv pvProg vault 3 6 0 0 (AccountView.keyPtr cfg) bump
  storeU64 cData CfgOff.batchActive 0
  storeU64 cData CfgOff.batchEligible 0
  log64 EVT_CLOSE (← loadU64 cData CfgOff.batchLaunchSeq) (← loadU64 cData CfgOff.openTickets) slot 0

/-- Op 4 (`CompleteExit`): permissionless once the ticket's batch is open and `slot >= U`. The ticket is valued at the
    synced class price (its shares never left the class): `target = min(claim, floor(s * V / S))` (`ticketTarget`), and
    PV `WithdrawVault` (PV:1356) burns `b = floor(target * T / cap)` of the batch's PV shares into the ticket owner's
    token account. The class is charged the MEASURED pool NAV drop `delta <= target` (senior: `C -= delta`, junior value
    unchanged; junior: senior value unchanged). PV's own request snapshot can only lower what the owner gets.
    Accounts (>= 16): `0. cfg (W)`, `1. ticket (W)`, `2. ownerWallet (W)` (rent refund; the ticket owner),
    `3. shareMint` (the ticket's class), `4. pvProg`, then the PV withdraw list (Toly's `pvWithdraw`): `vault, receipt,
    tranchePda (owner, W), destTok (W; token owner = ticket owner), dex, vaultPfl, vaultAuth, mint, dexVault, tokProg,
    percProg, legs / ammCtx / feeds`. Ix data: `[4]`. -/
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
  -- the batch: open, the ticket rides in it, and it is unlocked (E5: both delays and PV's lockup)
  SolanaM.require ((← loadU64 cData CfgOff.batchActive) == 1) TErr.notPending
  SolanaM.require ((← loadU64 t TktOff.ticketNo) <= (← loadU64 cData CfgOff.batchLaunchSeq)) TErr.notEligible
  let slot ← getSlot
  SolanaM.require (slot >= (← loadU64 cData CfgOff.batchUnlock)) TErr.delayActive
  requireKeyEq (AccountView.keyPtr pvProg) (cData + CfgOff.pvProg) TErr.pvMismatch
  checkPvAccounts cData vault receipt vaultPfl percProg
  requireKeyEq (AccountView.keyPtr dex)  (cData + CfgOff.dex) TErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) TErr.mintMismatch
  checkTranchePda cfg pda progId
  checkTok destTok (AccountView.keyPtr mint) (t + TktOff.owner) TErr.badDestination
  PercolatorVault.checkSplTokenProg tokProg
  let cls ← loadU8 t TktOff.class_
  classMint cData cls shareMint
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  -- fresh pool NAV even for a zero payout (no PV CPI then): Toly's scan with PV's own withdraw market count
  let nMkts ← PercolatorVault.pvDepositMktCount vData vaultPfl (n - 6)
  requireFreshNav vData vaultPfl percProg nMkts slot 0
  let navPre ← poolNavRaw vData rData pData
  syncCfg cData navPre
  let claim ← loadU64 cData CfgOff.seniorClaim
  let vs := if navPre < claim then navPre else claim
  let vx := if cls == 0 then vs else navPre - vs
  let sx ← loadU64 cData (if cls == 0 then CfgOff.seniorShares else CfgOff.juniorShares)
  let s ← loadU64 t TktOff.shares
  let q ← loadU64 t TktOff.claim
  let live ← mulDiv64 s vx sx
  let target := if q < live then q else live
  let totSh ← loadU64 vData PercolatorVault.PvOff.totalShares
  let cap ← checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)
  SolanaM.require (cap > 0 && totSh > 0) TErr.pvMismatch
  let b ← mulDiv64 target totSh cap
  let pend ← loadU64 rData PercolatorVault.PvRecOff.pendingWithdrawShares
  SolanaM.require (b <= pend) TErr.lastPvShare
  let preDest ← tokAmount destTok
  if b > 0 then
    let bump ← loadU8 cData CfgOff.pdaBump
    cpiPvAny pvProg vault (n - 5) 3 b 0 (AccountView.keyPtr cfg) bump
  let paid := (← tokAmount destTok) - preDest
  let navPost ← poolNavRaw vData rData pData
  SolanaM.require (navPost <= navPre) TErr.navMismatch
  let delta := navPre - navPost
  SolanaM.require (delta <= target && paid <= target) TErr.navMismatch -- E4: never more than the ticket's value
  -- the class: shares leave (S -= s, pending -= s in closeTicket), value leaves by the measured delta
  let sOff := if cls == 0 then CfgOff.seniorShares else CfgOff.juniorShares
  storeU64 cData sOff (← checkedSub64 sx s)
  if cls == 0 then storeU64 cData CfgOff.seniorClaim (← checkedSub64 claim delta)
  storeU64 cData CfgOff.hwNav (← checkedSub64 (← loadU64 cData CfgOff.hwNav) delta)
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSyncSlot slot
  storeU64 t TktOff.paid paid
  log64 EVT_COMPLETE (← loadU64 t TktOff.ticketNo) target paid delta
  closeTicket cData ticket wallet

/-- Op 5 (`CancelExit`): the ticket owner takes the shares back (re-minted 1:1; they never left the class, so no PV call
    and no repricing; allowed in any state, impaired included).
    Accounts (7): `0. cfg (W)`, `1. ticket (W)`, `2. user (W,S)` (= ticket owner, gets the rent), `3. shareMint (W)`,
    `4. userShareTok (W)`, `5. tokProg`, `6. tranchePda`. Ix data: `[5]`. -/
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
  let s ← loadU64 t TktOff.shares
  let bump ← loadU8 cData CfgOff.pdaBump
  tokenMintToSigned tokProg shareMint userShareTok pda s TAG_ETRN (AccountView.keyPtr cfg) bump
  log64 EVT_CANCEL (← loadU64 t TktOff.ticketNo) s (cls.toUInt64) 0
  closeTicket cData ticket user

/-- Op 8 (`InitPins`): one-shot. Creates the singleton PDA `["etpn", bump]` that pins Toly's Core and PercolatorVault
    program ids on this cluster; only this program's upgrade authority can sign it (ProgramData check, the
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
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.Variants.ExactSupply
