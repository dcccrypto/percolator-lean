/-
  Companions.EarnTranche (v4: fixes for council lean-earn-r3, on top of v3 = lean-earn-r2 and v2 = lean-earn-r1)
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
  `C` changes only at explicit events: a senior deposit (+a), a senior ticket completion (-its target), and a GAIN
  crystallisation at `Sync`: `C += floor(floor(gain * C_free / hw) * seniorTargetBps / 10^4)` with
  `C_free = floor(C * (S - dead - pendingSenior) / S)`: only FREE live senior shares earn a bump (v3, council r2 #2).

  Share classes: the class share count is `S = SPL supply + dead + shares in open tickets`, re-read from the live mints
  by every instruction that prices a class (Deposit, RequestExit, CompleteExit, CancelExit: their class; Sync and
  LaunchBatch: both). An external SPL Burn is a donation to the class; it can never freeze it.

  Exits (batched; v3 prices them the way PV prices the tranche's own exit, PV:894-902 / 1606-1619):
  `RequestExit` burns the user's SPL shares into an `ExitTicket` with claim `q` = their class value; the shares STAY in
  the class (`pend*`). `LaunchBatch` (permissionless) syncs, snapshots each class's value per share, and asks PV
  `RequestWithdrawVault` for what the open tickets need (`ceil(Σq*T/cap)` + 25% + 1 per ticket + 2, at most all but one
  receipt share). Every ticket requested before the launch is completable (permissionless) once
  `U = max(launch + max(PV delay, withdrawDelay), lastDeposit + lockup, lastDeposit + 1)` has passed, at
  `target = min(q, live class share, class share at launch)` (losses flow until paid, upside frozen at the launch, as
  PV does for the tranche), with a PV burn sized at the BINDING price so PV pays at least the target. The class is
  charged exactly the target; PV's forfeited upside on the burned shares is a pool cost borne junior-first. The ticket
  owner may complete in parts (`maxPay`, PV's per-withdraw exit gate). v4 (council r3): anyone may complete a ticket only
  at its full request claim `q` (the price the owner chose by requesting, so no outsider picks the moment a lower value
  is taken: a loss, a launch snapshot taken in a dip, a partial all need the owner's signature, and a 0 target is not
  closed, it rolls into the next batch); the batch request is sized from `min(Σq, live value of the pending shares)`;
  a senior CancelExit re-mints at most the claim (`cancelMintNat`), the rest of the ticket's shares leave the class, so
  the gain bump sized for the free seniors stays with them. `CloseBatch` cancels the PV request once every
  eligible ticket is done or `U + exitWindow` has passed. Deposits are refused while a batch is open and
  `slot + lockup >= U`, so no deposit can push PV's receipt lockup past a matured batch.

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

All amounts are `Nat` quote atoms / shares. The runtime code below mirrors these functions step for step. v3 proves the
link for the money arithmetic of the v3 fixes: `bumpU`, `burnU`, `targetU`, `batchReqU` return exactly `bumpFreeNat`,
`burnNat`, `target3`, `batchReqNat` (`*_spec`, via lean-svm's `mulDiv64_ok_spec` / `mulDiv64Ceil_ok_spec`). The rest
of the handlers (loads, stores, checked adds, CPIs) is linked by structure and by the e2e, like Toly's `PercolatorVault`
model (PV:128-443); there is no whole-handler refinement theorem. -/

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

/-! #### v3 (council lean-earn-r2): tickets are priced the way PercolatorVault prices the tranche's own exit

PV snapshots `exitCap = floor(req * cap / T)` at `RequestWithdrawVault` (PV:1610-1619) and pays a burn of `b` queued shares
`min(floor(b*cap/T), floor(b*exitCap/pending))` (PV:894-902, 1423-1427): upside frozen at the request, downside live.
v3 applies the same rule one level up: a ticket is paid `min(q, live class share, class share at batch launch)`, and the
PV burn is sized at the BINDING price so PV pays at least that. PV's forfeited upside on the burned shares is a pool cost
borne junior-first; the ticket's own post-launch upside stays in the pool and pays for it. -/

/-- `ceil(a / d)` (0 for `d = 0`, as Lean's division). -/
def ceilDiv (a d : Nat) : Nat := (a + d - 1) / d

theorem ceilDiv_mul_ge (a d : Nat) (hd : 0 < d) : a ≤ ceilDiv a d * d := by
  unfold ceilDiv
  have h := Nat.div_add_mod (a + d - 1) d
  have hm := Nat.mod_lt (a + d - 1) hd
  have : d * ((a + d - 1) / d) = (a + d - 1) / d * d := Nat.mul_comm _ _
  omega

/-- PV's payout for burning `b` of the `P` queued shares with snapshot `E` (`snap`: PV delay > 0; with delay 0 PV pays
    the live value only, PV:924-925). -/
def pvPayNat (snap : Bool) (b T cap P E : Nat) : Nat :=
  if snap then min (b * cap / T) (b * E / P) else b * cap / T

/-- v3 burn: the PV shares that pay `t` at the binding price, `max(ceil(t*T/cap), ceil(t*P/E))` (live only if no snapshot). -/
def burnNat (snap : Bool) (t T cap P E : Nat) : Nat :=
  if snap then max (ceilDiv (t * T) cap) (ceilDiv (t * P) E) else ceilDiv (t * T) cap

theorem div_ge_of_mul_ge (t b c T : Nat) (hT : 0 < T) (h : t * T ≤ b * c) : t ≤ b * c / T := by
  have := Nat.div_le_div_right (c := T) h
  rwa [Nat.mul_div_cancel _ hT] at this

/-- **Veto fix (r2 #1)**: the v3 burn makes PV pay AT LEAST the target, whichever price binds. -/
theorem burn_pays_target (snap : Bool) (t T cap P E : Nat) (hT : 0 < T) (hcap : 0 < cap) (hP : 0 < P) (hE : 0 < E) :
    t ≤ pvPayNat snap (burnNat snap t T cap P E) T cap P E := by
  have h1 : t * T ≤ ceilDiv (t * T) cap * cap := ceilDiv_mul_ge _ _ hcap
  have h2 : t * P ≤ ceilDiv (t * P) E * E := ceilDiv_mul_ge _ _ hE
  cases snap
  · simp only [pvPayNat, burnNat, Bool.false_eq_true, ite_false]
    exact div_ge_of_mul_ge _ _ _ _ hT h1
  · simp only [pvPayNat, burnNat, ite_true]
    have hb1 : t * T ≤ max (ceilDiv (t * T) cap) (ceilDiv (t * P) E) * cap :=
      Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    have hb2 : t * P ≤ max (ceilDiv (t * T) cap) (ceilDiv (t * P) E) * E :=
      Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
    exact Nat.le_min.mpr ⟨div_ge_of_mul_ge _ _ _ _ hT hb1, div_ge_of_mul_ge _ _ _ _ hP hb2⟩

/-- v3 ticket target: the claim at request, the live class share, and the class share at batch launch. -/
def target3 (q s S V sS sV : Nat) : Nat := min q (min (exitNat s S V) (exitNat s sS sV))

theorem target3_le (q s S V sS sV : Nat) :
    target3 q s S V sS sV ≤ q ∧ target3 q s S V sS sV ≤ exitNat s S V ∧ target3 q s S V sS sV ≤ exitNat s sS sV := by
  unfold target3; omega

/-- **Veto fix (r2 #1), end to end**: if nothing was lost since the request (the claim is at most the live share and the
    launch share), the ticket's target IS its claim and PV pays at least the claim, gain during the batch or not. -/
theorem gain_exit_paid_in_full (snap : Bool) (q s S V sS sV T cap P E : Nat) (hl : q ≤ exitNat s S V)
    (h0 : q ≤ exitNat s sS sV) (hT : 0 < T) (hcap : 0 < cap) (hP : 0 < P) (hE : 0 < E) :
    target3 q s S V sS sV = q ∧ q ≤ pvPayNat snap (burnNat snap q T cap P E) T cap P E := by
  refine ⟨by unfold target3; omega, burn_pays_target snap q T cap P E hT hcap hP hE⟩

/-- **r2 #3 (batch sized to tickets)**: requesting `req ≥ ceil(Q*T/cap)` PV shares snapshots at least `Q` of value
    (PV:1611 `exitCap = floor(req*cap/T)`), so the batch covers every eligible claim at the launch price. -/
theorem batch_snapshot_covers (Q T cap req : Nat) (hT : 0 < T) (hcap : 0 < cap) (h : ceilDiv (Q * T) cap ≤ req) :
    Q ≤ req * cap / T := by
  have h1 := ceilDiv_mul_ge (Q * T) cap hcap
  have h2 : ceilDiv (Q * T) cap * cap ≤ req * cap := Nat.mul_le_mul_right _ h
  exact div_ge_of_mul_ge _ _ _ _ hT (Nat.le_trans h1 h2)

/-- v3 batch request: `need + need/4 + nOpen + 2`, at most `R - 1` (the receipt keeps one share, PV:1421). -/
def batchReqNat (Q T cap nOpen R : Nat) : Nat :=
  min (ceilDiv (Q * T) cap + ceilDiv (Q * T) cap / 4 + nOpen + 2) (R - 1)

/-- The request covers every eligible claim unless it is the whole receipt (then it is all the tranche has). -/
theorem batch_req_covers (Q T cap nOpen R : Nat) (hT : 0 < T) (hcap : 0 < cap) :
    (Q ≤ batchReqNat Q T cap nOpen R * cap / T ∨ batchReqNat Q T cap nOpen R = R - 1) ∧
    batchReqNat Q T cap nOpen R ≤ R - 1 := by
  refine ⟨?_, by unfold batchReqNat; omega⟩
  by_cases h : ceilDiv (Q * T) cap + ceilDiv (Q * T) cap / 4 + nOpen + 2 ≤ R - 1
  · left; apply batch_snapshot_covers _ _ _ _ hT hcap; unfold batchReqNat; omega
  · right; unfold batchReqNat; omega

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

/-- v3 bump base: the claim of the FREE live senior shares `S - dead - pending` (council r2 #2: tickets and dead shares
    take no bump; the ticketed part of the gain goes to the junior, who bears PV's forfeit). -/
def freeLive (ss sd pend : Nat) : Nat := ss - sd - pend

def bumpFreeNat (gain hw claim bps ss sd pend : Nat) : Nat :=
  if freeLive ss sd pend = 0 then 0 else gain * (claim * freeLive ss sd pend / ss) / hw * bps / BPS

def syncSt3 (nav hw claim bps ss sd pend : Nat) : Nat × Nat :=
  (claim + bumpFreeNat (gainAbove nav hw) hw claim bps ss sd pend, max hw nav)

/-- **r2 #2**: while every live senior share is in a ticket (or only dead shares are left) a gain does not bump the claim. -/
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

/-- **Senior ticket completion (v3)**: the claim falls by exactly the target `t`, the NAV by the measured `delta`; when the
    junior can absorb PV's forfeit `delta - t`, the seniors keep exactly `C - t` and the junior pays the forfeit. -/
theorem senior_complete3 (nav claim t delta : Nat) (hwhole : claim ≤ nav) (ht : t ≤ claim) (hd : t ≤ delta)
    (hj : delta - t ≤ juniorVal nav claim) :
    seniorVal (nav - delta) (claim - t) = claim - t ∧
    juniorVal (nav - delta) (claim - t) = juniorVal nav claim - (delta - t) := by
  unfold seniorVal juniorVal at *; omega

/-! #### v4 (council lean-earn-r3): cancel, batch sizing, who may settle a ticket -/

/-- **r3 #1 (cancel)**: a senior ticket that is cancelled gets back `m` shares. If the class value of its `s` shares
    (`floor(s*C/S)`) is at most the claim `q` it asked for, all `s` come back (no gain since the request: nothing changes).
    Otherwise the class gained while the ticket waited, and the gain bump was sized for the FREE seniors only
    (`bumpFreeNat`): the canceller gets back the shares worth at most `q` at the post-burn price,
    `m = floor(q*(S - s)/(C - q))`, and the other `s - m` shares leave the class count (a burn of the ticket's bump share, so
    the free seniors keep all of it). Mirrors the completion, which pays `min(q, ...)` and leaves the rest in the pool. -/
def cancelMintNat (s q S C : Nat) : Nat :=
  if s * C / S ≤ q then s else q * (S - s) / (C - q)

theorem cancel_branch (s q S C : Nat) (h : ¬ s * C / S ≤ q) : 0 < S ∧ q * S < s * C := by
  have hS : 0 < S := by
    rcases Nat.eq_zero_or_pos S with h0 | h0
    · subst h0; simp at h
    · exact h0
  refine ⟨hS, ?_⟩
  have h1 : q + 1 ≤ s * C / S := by omega
  have h2 := (Nat.le_div_iff_mul_le hS).mp h1
  rw [Nat.succ_mul] at h2
  omega

theorem q_lt_C (s q S C : Nat) (hs : s ≤ S) (h : ¬ s * C / S ≤ q) : q < C := by
  have hle : s * C / S ≤ C := by
    rcases Nat.eq_zero_or_pos S with h0 | hS
    · subst h0; simp
    · apply (Nat.div_le_iff_le_mul_add_pred hS).mpr
      have : s * C ≤ S * C := Nat.mul_le_mul_right C hs
      omega
  omega

/-- The canceller never gets back more shares than the ticket holds. -/
theorem cancelMint_le (s q S C : Nat) (hs : s ≤ S) : cancelMintNat s q S C ≤ s := by
  unfold cancelMintNat
  split
  · exact Nat.le_refl _
  · rename_i h
    obtain ⟨hS, hq⟩ := cancel_branch s q S C h
    have hC : q < C := q_lt_C s q S C hs h
    have e1 : q * s ≤ q * S := Nat.mul_le_mul_left q hs
    have e2 : s * q ≤ s * C := Nat.mul_le_mul_left s (Nat.le_of_lt hC)
    have hlt : q * (S - s) < s * (C - q) := by
      rw [Nat.mul_sub, Nat.mul_sub]
      have : q * s = s * q := Nat.mul_comm _ _
      omega
    have : q * (S - s) / (C - q) < s :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    omega

/-- **r3 #1, the fix**: when the class gained, the canceller's `m` shares are worth at most the claim `q` at the post-burn
    price `C / (S - (s - m))`: `m * C ≤ q * (S - s + m)`. The bump sized for the free seniors cannot be taken through a
    cancel. -/
theorem cancel_value_le_claim (s q S C : Nat) (hs : s ≤ S) (h : ¬ s * C / S ≤ q) :
    cancelMintNat s q S C * C ≤ q * (S - s + cancelMintNat s q S C) := by
  have hC : q < C := q_lt_C s q S C hs h
  unfold cancelMintNat
  simp only [h, ite_false]
  have hd : q * (S - s) / (C - q) * (C - q) ≤ q * (S - s) := Nat.div_mul_le_self _ _
  generalize q * (S - s) / (C - q) = m at *
  have : m * C = m * (C - q) + m * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hC)]
  rw [this, Nat.mul_add q, Nat.mul_comm q m]
  omega

/-- Nothing gained while the ticket waited: the cancel is the old 1:1 re-mint. -/
theorem cancel_no_gain_keeps_all (s q S C : Nat) (h : s * C / S ≤ q) : cancelMintNat s q S C = s := by
  unfold cancelMintNat; simp [h]

theorem div_add_le (x y S : Nat) : x / S + y / S ≤ (x + y) / S := by
  rcases Nat.eq_zero_or_pos S with h0 | hS
  · subst h0; simp
  · apply (Nat.le_div_iff_mul_le hS).mpr
    rw [Nat.add_mul]
    have h1 : x / S * S ≤ x := Nat.div_mul_le_self _ _
    have h2 : y / S * S ≤ y := Nat.div_mul_le_self _ _
    omega

/-- **r3 #3 (batch sizing after a loss)**: the value the open tickets can take from PV at the launch. `tkMin` is the sum
    over tickets `(q, s)` of one class of `min(q, live value of s)`; the batch request is sized from
    `launchQNat = min(Σq, live value of ALL pending shares per class)`, which is at least that sum (and at most `Σq`). -/
def tkMin (ts : List (Nat × Nat)) (S V : Nat) : Nat := (ts.map (fun p => min p.1 (exitNat p.2 S V))).sum

theorem tkMin_le (ts : List (Nat × Nat)) (S V : Nat) :
    tkMin ts S V ≤ min (ts.map Prod.fst).sum (exitNat (ts.map Prod.snd).sum S V) := by
  induction ts with
  | nil => simp [tkMin, exitNat]
  | cons p ps ih =>
    simp only [tkMin, List.map_cons, List.sum_cons] at ih ⊢
    have h := div_add_le (p.2 * V) ((ps.map Prod.snd).sum * V) S
    have e : (p.2 + (ps.map Prod.snd).sum) * V = p.2 * V + (ps.map Prod.snd).sum * V := Nat.add_mul _ _ _
    unfold exitNat at *
    rw [e]
    omega

def launchQNat (openClaim pS vs Ss pJ vj Sj : Nat) : Nat :=
  min openClaim (exitNat pS Ss vs + exitNat pJ Sj vj)

/-- The v3 target of a ticket is at most `min(q, its live share at the launch)` (the launch share is a factor of
    `target3`), so a request sized from the launch values covers it whatever happens during the batch. -/
theorem target3_sum_le (ts : List (Nat × Nat)) (S V sS sV : Nat) :
    (ts.map (fun p => target3 p.1 p.2 S V sS sV)).sum ≤ tkMin ts sS sV := by
  induction ts with
  | nil => simp [tkMin]
  | cons p ps ih =>
    simp only [tkMin, List.map_cons, List.sum_cons] at ih ⊢
    have h1 : target3 p.1 p.2 S V sS sV ≤ min p.1 (exitNat p.2 sS sV) := by unfold target3; omega
    omega

/-- **r3 #3**: for the open tickets of both classes, `launchQNat` bounds every ticket's target from above, and it never
    exceeds the sum of the claims: after a loss the request tracks the live value instead of climbing back to `R - 1`. -/
theorem launch_q_covers (tsS tsJ : List (Nat × Nat)) (vs Ss vj Sj sSs sVs sSj sVj : Nat)
    (hS : sSs = Ss ∧ sVs = vs) (hJ : sSj = Sj ∧ sVj = vj) :
    (tsS.map (fun p => target3 p.1 p.2 Ss vs sSs sVs)).sum + (tsJ.map (fun p => target3 p.1 p.2 Sj vj sSj sVj)).sum ≤
      launchQNat ((tsS.map Prod.fst).sum + (tsJ.map Prod.fst).sum) (tsS.map Prod.snd).sum vs Ss
        (tsJ.map Prod.snd).sum vj Sj ∧
    launchQNat ((tsS.map Prod.fst).sum + (tsJ.map Prod.fst).sum) (tsS.map Prod.snd).sum vs Ss
        (tsJ.map Prod.snd).sum vj Sj ≤ (tsS.map Prod.fst).sum + (tsJ.map Prod.fst).sum := by
  obtain ⟨e1, e2⟩ := hS
  obtain ⟨e3, e4⟩ := hJ
  subst e1 e2 e3 e4
  have h1 := target3_sum_le tsS sSs sVs sSs sVs
  have h2 := target3_sum_le tsJ sSj sVj sSj sVj
  have h3 := tkMin_le tsS sSs sVs
  have h4 := tkMin_le tsJ sSj sVj
  unfold launchQNat
  constructor <;> omega

/-- The rounding allowance of the signer rule: `q / 100000 + 2` atoms (0.001% and two atoms; the floors of a ticket's
    claim, its launch share and its live share, and the `q' = floor(q*(s-used)/s)` of a partial, differ by that much). -/
def settleSlack (q : Nat) : Nat := q / 100000 + 2

/-- **r3 #2 (who settles a ticket)**: the owner always may. Anyone else may only pay a ticket its request value `q`
    (the snapshot the owner chose by requesting, up to `settleSlack` of rounding) and in full. A value further below `q`
    (a loss, a launch snapshot taken in a dip) or a partial payout needs the owner's signature. -/
def needsOwner (q target maxPay : Nat) : Bool :=
  (decide (target < q) && decide (settleSlack q < q - target)) || (decide (0 < maxPay) && decide (maxPay < target))

theorem outsider_settles_only_at_claim (q target maxPay : Nat) (ht : target ≤ q)
    (h : needsOwner q target maxPay = false) : q ≤ target + settleSlack q ∧ (maxPay = 0 ∨ target ≤ maxPay) := by
  unfold needsOwner at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · by_cases hlt : target < q
    · rcases h1 with h1 | h1
      · exact absurd hlt h1
      · omega
    · omega
  · omega

/-! #### v3 multi-step model with tickets, pending shares and the launch snapshot (council r2 #5) -/

/-- Senior-side state: pool NAV, claim, high-water mark, senior class count `ss` (supply + dead + pending), dead shares
    `sd`, shares in open senior tickets `pend`. -/
structure St3 where
  nav : Nat
  claim : Nat
  hw : Nat
  ss : Nat
  sd : Nat
  pend : Nat

inductive Ev3 where
  | sync (nav : Nat)                      -- any gain or loss, then `Sync`
  | sdep (a m : Nat)                      -- senior deposit of value `a` minting `m` shares
  | jdep (a : Nat)                        -- junior deposit
  | sreq (s : Nat)                        -- senior RequestExit: `s` shares into a ticket (still in the class)
  | scancel (s q : Nat)                   -- senior CancelExit of a ticket (s shares, claim q): `cancelMintNat` come back, the rest leave the class
  | scomplete (s t delta : Nat)           -- senior ticket of `s` shares paid target `t`, measured NAV drop `delta`
  | jcomplete (t delta : Nat)             -- junior ticket paid `t`, measured NAV drop `delta`

def step3 (bps : Nat) (s : St3) : Ev3 → St3
  | .sync n => { s with nav := n, claim := (syncSt3 n s.hw s.claim bps s.ss s.sd s.pend).1,
                        hw := (syncSt3 n s.hw s.claim bps s.ss s.sd s.pend).2 }
  | .sdep a m => { s with nav := s.nav + a, claim := s.claim + a, hw := s.hw + a, ss := s.ss + m }
  | .jdep a => { s with nav := s.nav + a, hw := s.hw + a }
  | .sreq x => { s with pend := s.pend + x }
  | .scancel x q => { s with pend := s.pend - x, ss := s.ss - (x - cancelMintNat x q s.ss s.claim) }
  | .scomplete x t d => { s with nav := s.nav - d, claim := s.claim - t, hw := s.hw - min t d, ss := s.ss - x,
                                  pend := s.pend - x }
  | .jcomplete t d => { s with nav := s.nav - d, hw := s.hw - min t d }

/-- The program's guards (runtime: deposit refused when impaired, floor mint, free shares for a request, the ticket target
    at most its live class share, a junior completion leaves the senior value unchanged). -/
def guard3 (s : St3) : Ev3 → Prop
  | .sync _ => True
  | .sdep a m => s.claim ≤ s.nav ∧ m * s.claim ≤ a * s.ss
  | .jdep _ => s.claim ≤ s.nav
  | .sreq x => s.sd + s.pend + x ≤ s.ss
  | .scancel x _ => x ≤ s.pend
  | .scomplete x t d => x ≤ s.pend ∧ t * s.ss ≤ x * seniorVal s.nav s.claim ∧ d ≤ s.nav
  | .jcomplete t d => t ≤ juniorVal s.nav s.claim ∧ d ≤ s.nav ∧ (s.claim ≤ s.nav → s.claim ≤ s.nav - d)

def run3 (bps : Nat) : St3 → List Ev3 → St3
  | s, [] => s
  | s, e :: es => run3 bps (step3 bps s e) es

def guarded3 (bps : Nat) : St3 → List Ev3 → Prop
  | _, [] => True
  | s, e :: es => guard3 s e ∧ guarded3 bps (step3 bps s e) es

/-- Invariants: `C ≤ hw`, `NAV ≤ hw`, dead and pending shares inside the class, at least one dead share. -/
def Inv3 (s : St3) : Prop := s.claim ≤ s.hw ∧ s.nav ≤ s.hw ∧ s.sd + s.pend ≤ s.ss ∧ 0 < s.sd

theorem step3_inv (bps : Nat) (hb : bps ≤ BPS) (s : St3) (e : Ev3) (hi : Inv3 s) (hg : guard3 s e) :
    Inv3 (step3 bps s e) := by
  unfold Inv3 at *
  cases e with
  | sync n =>
    have hbump := bump3_le_gain (gainAbove n s.hw) s.hw s.claim bps s.ss s.sd s.pend hb hi.1
    simp only [step3, syncSt3, gainAbove] at *
    omega
  | sdep a m => simp only [step3, guard3] at *; omega
  | jdep a => simp only [step3, guard3] at *; omega
  | sreq x => simp only [step3, guard3] at *; omega
  | scancel x q =>
    simp only [step3, guard3] at *
    have hm := cancelMint_le x q s.ss s.claim (by omega)
    omega
  | scomplete x t d =>
    simp only [step3, guard3, seniorVal] at *
    obtain ⟨h1, h2, h3, h4⟩ := hi
    obtain ⟨g1, g2, g3⟩ := hg
    have ht : t ≤ s.claim := by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · subst hx; simp at g2
        rcases Nat.eq_zero_or_pos t with ht0 | ht0
        · omega
        · have : 0 < t * s.ss := Nat.mul_pos ht0 (by omega)
          omega
      · have hm : x * min s.nav s.claim ≤ s.ss * min s.nav s.claim :=
          Nat.mul_le_mul_right _ (by omega)
        have hc : t * s.ss ≤ s.ss * s.claim :=
          Nat.le_trans g2 (Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)))
        rw [Nat.mul_comm s.ss] at hc
        exact Nat.le_of_mul_le_mul_right hc (by omega)
    omega
  | jcomplete t d =>
    simp only [step3, guard3, juniorVal] at *
    omega

/-- **Invariants over ANY guarded sequence** of gains/losses + syncs, deposits, requests, cancels and completions. -/
theorem run3_inv (bps : Nat) (hb : bps ≤ BPS) : ∀ (es : List Ev3) (s : St3), Inv3 s → guarded3 bps s es →
    Inv3 (run3 bps s es)
  | [], s, hi, _ => hi
  | e :: es, s, hi, hg => run3_inv bps hb es (step3 bps s e) (step3_inv bps hb s e hi hg.1) hg.2

/-- One step never lowers the senior claim per class share: `C * S' ≤ C' * S`. -/
theorem step3_per_share (bps : Nat) (s : St3) (e : Ev3) (hi : Inv3 s) (hg : guard3 s e) :
    s.claim * (step3 bps s e).ss ≤ (step3 bps s e).claim * s.ss := by
  unfold Inv3 at hi
  obtain ⟨h1, h2, h3, h4⟩ := hi
  cases e with
  | sync n =>
    simp only [step3, syncSt3]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  | sdep a m =>
    simp only [step3, guard3] at *
    obtain ⟨_, g2⟩ := hg
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm s.claim m]
    omega
  | jdep a => simp only [step3]; exact Nat.le_refl _
  | sreq x => simp only [step3]; exact Nat.le_refl _
  | scancel x q => simp only [step3]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  | scomplete x t d =>
    simp only [step3, guard3, seniorVal] at *
    obtain ⟨g1, g2, g3⟩ := hg
    have hm : x * min s.nav s.claim ≤ x * s.claim := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    have g2' : t * s.ss ≤ x * s.claim := Nat.le_trans g2 hm
    have ht : t ≤ s.claim := by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · subst hx; simp at g2'
        rcases Nat.eq_zero_or_pos t with ht0 | ht0
        · omega
        · have : 0 < t * s.ss := Nat.mul_pos ht0 (by omega)
          omega
      · have hm : x * s.claim ≤ s.ss * s.claim := Nat.mul_le_mul_right _ (by omega)
        have hc : t * s.ss ≤ s.ss * s.claim := Nat.le_trans g2' hm
        rw [Nat.mul_comm s.ss] at hc
        exact Nat.le_of_mul_le_mul_right hc (by omega)
    obtain ⟨k, hk⟩ : ∃ k, s.ss = k + x := ⟨s.ss - x, by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, s.claim = t + u := ⟨s.claim - t, by omega⟩
    have e1 : s.ss - x = k := by omega
    have e2 : s.claim - t = u := by omega
    rw [e1, e2]
    rw [hk, hu] at g2'
    rw [hk, hu]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm x t, Nat.mul_comm x u] at g2' ⊢
    omega
  | jcomplete t d => simp only [step3]; exact Nat.le_refl _

/-- **Seniors protected with tickets (r2 #2/#5)**: over ANY guarded sequence of gains, losses, syncs, deposits, requests,
    cancels and senior/junior ticket completions, the senior claim per class share never falls. -/
theorem run3_per_share (bps : Nat) (hb : bps ≤ BPS) : ∀ (es : List Ev3) (s : St3), Inv3 s → guarded3 bps s es →
    s.claim * (run3 bps s es).ss ≤ (run3 bps s es).claim * s.ss := by
  intro es
  induction es with
  | nil => intro s _ _; simp only [run3]; exact Nat.le_refl _
  | cons e es ih =>
    intro s hi hg
    have hs := step3_per_share bps s e hi hg.1
    have hi' := step3_inv bps hb s e hi hg.1
    have h := ih (step3 bps s e) hi' hg.2
    simp only [run3]
    have hpos : 0 < (step3 bps s e).ss := by
      have := hi'.2.2.1; have := hi'.2.2.2; omega
    generalize (step3 bps s e).ss = s1 at *
    generalize (step3 bps s e).claim = c1 at *
    generalize (run3 bps (step3 bps s e) es).ss = s2 at *
    generalize (run3 bps (step3 bps s e) es).claim = c2 at *
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc s1 * (s.claim * s2) = (s.claim * s1) * s2 := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (c1 * s.ss) * s2 := Nat.mul_le_mul_right _ hs
      _ = (c1 * s2) * s.ss := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (c2 * s1) * s.ss := Nat.mul_le_mul_right _ h
      _ = s1 * (c2 * s.ss) := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- **No stranded gain (r2 #2)**: a sync while every live senior share is in a ticket leaves the claim unchanged, so after
    those tickets complete the dead shares hold only their own value. -/
theorem step3_sync_all_ticketed (bps n : Nat) (s : St3) (h : s.ss ≤ s.sd + s.pend) :
    (step3 bps s (.sync n)).claim = s.claim := by
  simp only [step3]; exact sync3_no_bump_all_ticketed n s.hw s.claim bps s.ss s.sd s.pend h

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
  def queueShort     : UInt64 := 1106 -- v3: the batch's PV queue cannot pay this ticket (it rides the next batch)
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
  -- v3 (council lean-earn-r2), in the v2 layout's free tail:
  def openClaim       : UInt64 := 472 -- u64 Σ claim q of open tickets (sizes the batch's PV request)
  def snapSV          : UInt64 := 480 -- u64 senior class value at the open batch's launch (min(NAV, C))
  def snapSS          : UInt64 := 488 -- u64 senior class count at launch
  def snapJV          : UInt64 := 496 -- u64 junior class value at launch
  def snapJS          : UInt64 := 504 -- u64 junior class count at launch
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
    CfgOff.snapJS + 8 ≤ CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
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

/-! #### v3 money arithmetic on `UInt64`, each proven equal to its `Nat` model (council r2 #5: UInt64 ↔ Nat link)
Built only from lean-svm's `mulDiv64` / `mulDiv64Ceil` (exact 128-bit, `mulDiv64_ok_spec` / `mulDiv64Ceil_ok_spec`) and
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

/-- `bumpFreeNat` on UInt64: no bump without a free live senior share (`ss > sd + pend`), else
    `floor(floor(gain * floor(C * free / ss) / hw) * bps / 10^4)`. -/
def bumpU (gain hw claim bps ss sd pend : UInt64) : SolanaM UInt64 := do
  if ss <= sd then return 0
  if ss - sd <= pend then return 0
  if hw == 0 || gain == 0 then return 0
  let cf ← mulDiv64 claim (ss - sd - pend) ss
  let pr ← mulDiv64 gain cf hw
  mulDiv64 pr bps BPS_DEN

theorem bumpU_spec (gain hw claim bps ss sd pend b : UInt64) (s s' : SvmState) (hsp : 64 ≤ s.stackSp.toNat)
    (h : bumpU gain hw claim bps ss sd pend s = .ok b s') :
    b.toNat = bumpFreeNat gain.toNat hw.toNat claim.toNat bps.toNat ss.toNat sd.toNat pend.toNat := by
  unfold bumpU at h
  by_cases h1 : ss ≤ sd
  · simp only [h1, ite_true] at h
    have : b = 0 := by
      simp only [Pure.pure, SolanaM.pure] at h
      cases h; rfl
    subst this
    have : ss.toNat ≤ sd.toNat := UInt64.le_iff_toNat_le.mp h1
    unfold bumpFreeNat freeLive; simp; omega
  simp only [h1, ite_false] at h
  have h1' : sd.toNat < ss.toNat := UInt64.lt_iff_toNat_lt.mp (by simpa using h1)
  have h1le : sd ≤ ss := UInt64.le_iff_toNat_le.mpr (by omega)
  by_cases h2 : ss - sd ≤ pend
  · simp only [h2, ite_true] at h
    have : b = 0 := by
      simp only [Pure.pure, SolanaM.pure] at h
      cases h; rfl
    subst this
    have := UInt64.le_iff_toNat_le.mp h2
    rw [UInt64.toNat_sub_of_le _ _ h1le] at this
    unfold bumpFreeNat freeLive; simp; omega
  simp only [h2, ite_false] at h
  have h2' : pend.toNat < ss.toNat - sd.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp (by simpa using h2 : pend < ss - sd)
    rwa [UInt64.toNat_sub_of_le _ _ h1le] at this
  have hsub : (ss - sd - pend).toNat = ss.toNat - sd.toNat - pend.toNat := by
    have hp : pend ≤ ss - sd := UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ h1le]; omega)
    rw [UInt64.toNat_sub_of_le _ _ hp, UInt64.toNat_sub_of_le _ _ h1le]
  by_cases h3 : (hw == 0 || gain == 0) = true
  · simp only [h3, ite_true] at h
    have : b = 0 := by
      simp only [Pure.pure, SolanaM.pure] at h
      cases h; rfl
    subst this
    unfold bumpFreeNat freeLive
    simp only [Bool.or_eq_true, beq_iff_eq] at h3
    rcases h3 with h3 | h3 <;> simp [h3]
  simp only [h3, ite_false] at h
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h3
  have hw0 : hw.toNat ≠ 0 := fun hz => h3.1 (UInt64.toNat_inj.mp hz)
  have hg0 : gain.toNat ≠ 0 := fun hz => h3.2 (UInt64.toNat_inj.mp hz)
  obtain ⟨cf, s1, e1, h⟩ := et_bind_ok _ _ _ _ _ h
  obtain ⟨pr, s2, e2, h⟩ := et_bind_ok _ _ _ _ _ h
  obtain ⟨hd1, hq1, hs1, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) e1
  have hsp1 := et_sp_step s s1 64 (by omega) hsp hs1
  obtain ⟨hd2, hq2, hs2, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) e2
  have hsp2 := et_sp_step s1 s2 56 (by omega) (by omega) hs2
  obtain ⟨hd3, hq3, -, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) h
  rw [hq3, hq2, hq1, hsub]
  have : BPS_DEN.toNat = 10000 := by decide
  rw [this]
  unfold bumpFreeNat freeLive BPS
  have hf : ss.toNat - sd.toNat - pend.toNat ≠ 0 := by omega
  simp [hf]

/-- `burnNat` on UInt64: `max(ceil(t*T/cap), ceil(t*P/E))` when PV snapshots (delay > 0), else `ceil(t*T/cap)`. -/
def burnU (snap : Bool) (t T cap P E : UInt64) : SolanaM UInt64 := do
  let b1 ← mulDiv64Ceil t T cap
  if snap then
    let b2 ← mulDiv64Ceil t P E
    return (if b1 < b2 then b2 else b1)
  else return b1

theorem burnU_spec (snap : Bool) (t T cap P E b : UInt64) (s s' : SvmState) (hsp : 64 ≤ s.stackSp.toNat)
    (h : burnU snap t T cap P E s = .ok b s') :
    b.toNat = burnNat snap t.toNat T.toNat cap.toNat P.toNat E.toNat := by
  unfold burnU at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at h
  rcases hb1 : mulDiv64Ceil t T cap s with ⟨b1, s1⟩ | ⟨c, s1⟩
  · rw [hb1] at h
    simp only at h
    have ⟨_, hq1, hs1, _⟩ := mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by omega) hb1
    cases snap
    · simp at h
      obtain ⟨rfl, _⟩ := h
      simp [burnNat, ceilDiv, hq1]
    · simp only [ite_true, SolanaM.bind] at h
      rcases hb2 : mulDiv64Ceil t P E s1 with ⟨b2, s2⟩ | ⟨c, s2⟩
      · rw [hb2] at h
        simp only at h
        have ⟨_, hq2, _, _⟩ := mulDiv64Ceil_ok_spec _ _ _ _ _ _ (et_sp_ge _ _ hsp hs1) hb2
        injection h with h1 h2
        subst h1
        simp only [burnNat, ceilDiv, ite_true]
        split
        · rename_i hlt
          rw [UInt64.lt_iff_toNat_lt] at hlt
          rw [hq1, hq2] at hlt
          rw [hq2]; omega
        · rename_i hlt
          rw [UInt64.lt_iff_toNat_lt] at hlt
          rw [hq1, hq2] at hlt
          rw [hq1]; omega
      · rw [hb2] at h; simp at h
  · rw [hb1] at h; simp at h

/-- `target3` on UInt64: `min(q, floor(s*V/S), floor(s*sV/sS))`. -/
def targetU (q x S V sS sV : UInt64) : SolanaM UInt64 := do
  let live ← mulDiv64 x V S
  let l0 ← mulDiv64 x sV sS
  let m := if live < l0 then live else l0
  return (if q < m then q else m)

theorem targetU_spec (q x S V sS sV t : UInt64) (s s' : SvmState) (hsp : 64 ≤ s.stackSp.toNat)
    (h : targetU q x S V sS sV s = .ok t s') :
    t.toNat = target3 q.toNat x.toNat S.toNat V.toNat sS.toNat sV.toNat := by
  unfold targetU at h
  obtain ⟨live, s1, e1, h⟩ := et_bind_ok _ _ _ _ _ h
  obtain ⟨l0, s2, e2, h⟩ := et_bind_ok _ _ _ _ _ h
  obtain ⟨hd1, hq1, hs1, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) e1
  have hsp1 := et_sp_step s s1 64 (by omega) hsp hs1
  obtain ⟨hd2, hq2, hs2, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) e2
  simp only [Pure.pure, SolanaM.pure] at h
  cases h
  unfold target3 exitNat
  have a := @UInt64.lt_iff_toNat_lt live l0
  by_cases c1 : live < l0
  · have c1' := a.mp c1
    simp only [c1, ite_true]
    by_cases c2 : q < live
    · have := UInt64.lt_iff_toNat_lt.mp c2
      simp only [c2, ite_true]; omega
    · have : ¬ q.toNat < live.toNat := fun hh => c2 (UInt64.lt_iff_toNat_lt.mpr hh)
      simp only [c2, ite_false]; omega
  · have c1' : ¬ live.toNat < l0.toNat := fun hh => c1 (a.mpr hh)
    simp only [c1, ite_false]
    by_cases c2 : q < l0
    · have := UInt64.lt_iff_toNat_lt.mp c2
      simp only [c2, ite_true]; omega
    · have : ¬ q.toNat < l0.toNat := fun hh => c2 (UInt64.lt_iff_toNat_lt.mpr hh)
      simp only [c2, ite_false]; omega

/-- `batchReqNat` on UInt64 (`R ≥ 2` checked by the caller): `min(need + need/4 + nOpen + 2, R - 1)`, no overflow. -/
def batchReqU (Q T cap nOpen R : UInt64) : SolanaM UInt64 := do
  let need ← mulDiv64Ceil Q T cap
  let top := R - 1
  if top <= need then return top
  let room := top - need
  let extra := need / 4 + 2
  let ex1 := if extra < room then extra else room
  let room2 := room - ex1
  let ex2 := if nOpen < room2 then nOpen else room2
  return need + ex1 + ex2

theorem batchReqU_spec (Q T cap nOpen R r : UInt64) (s s' : SvmState) (hsp : 64 ≤ s.stackSp.toNat) (hR : 1 ≤ R.toNat)
    (h : batchReqU Q T cap nOpen R s = .ok r s') :
    r.toNat = batchReqNat Q.toNat T.toNat cap.toNat nOpen.toNat R.toNat := by
  unfold batchReqU at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at h
  rcases hb1 : mulDiv64Ceil Q T cap s with ⟨need, s1⟩ | ⟨c, s1⟩
  · rw [hb1] at h
    simp only at h
    have ⟨_, hq1, _, _⟩ := mulDiv64Ceil_ok_spec _ _ _ _ _ _ (by omega) hb1
    have hR' : (R - 1).toNat = R.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le] <;> omega
    have hn := need.toNat_lt
    simp only [batchReqNat, ceilDiv, ← hq1]
    split at h
    · rename_i hle
      injection h with h1 h2
      subst h1
      rw [UInt64.le_iff_toNat_le, hR'] at hle
      omega
    · rename_i hle
      rw [UInt64.le_iff_toNat_le, hR'] at hle
      injection h with h1 h2
      subst h1
      have hroom : (R - 1 - need).toNat = R.toNat - 1 - need.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hR']; omega), hR']
      have hex : (need / 4 + 2).toNat = need.toNat / 4 + 2 := by
        rw [UInt64.toNat_add, UInt64.toNat_div]
        simp
        omega
      have hex1 : ((if need / 4 + 2 < R - 1 - need then need / 4 + 2 else R - 1 - need) : UInt64).toNat
          = min (need.toNat / 4 + 2) (R.toNat - 1 - need.toNat) := by
        split
        · rename_i hh; rw [UInt64.lt_iff_toNat_lt, hex, hroom] at hh; rw [hex]; omega
        · rename_i hh; rw [UInt64.lt_iff_toNat_lt, hex, hroom] at hh; rw [hroom]; omega
      generalize hE1 : (if need / 4 + 2 < R - 1 - need then need / 4 + 2 else R - 1 - need) = ex1 at *
      have hex1le : ex1.toNat ≤ R.toNat - 1 - need.toNat := by rw [hex1]; omega
      have hroom2 : (R - 1 - need - ex1).toNat = R.toNat - 1 - need.toNat - ex1.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hroom]; omega), hroom]
      have hex2 : ((if nOpen < R - 1 - need - ex1 then nOpen else R - 1 - need - ex1) : UInt64).toNat
          = min nOpen.toNat (R.toNat - 1 - need.toNat - ex1.toNat) := by
        split
        · rename_i hh; rw [UInt64.lt_iff_toNat_lt, hroom2] at hh; omega
        · rename_i hh; rw [UInt64.lt_iff_toNat_lt, hroom2] at hh; rw [hroom2]; omega
      generalize hE2 : (if nOpen < R - 1 - need - ex1 then nOpen else R - 1 - need - ex1) = ex2 at *
      have hex2le : ex2.toNat ≤ R.toNat - 1 - need.toNat - ex1.toNat := by rw [hex2]; omega
      rw [UInt64.toNat_add, UInt64.toNat_add]
      have : (need.toNat + ex1.toNat + ex2.toNat) < 2 ^ 64 := by
        have := UInt64.toNat_lt R; omega
      rw [Nat.mod_eq_of_lt (by have := UInt64.toNat_lt R; omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [hb1] at h; simp at h

/-- `cancelMintNat` on UInt64: refuses `s > S` (impossible for a live ticket), else `s` if `floor(s*C/S) <= q`, else
    `floor(q*(S - s)/(C - q))` (`C - q` cannot underflow there: `q < floor(s*C/S) <= C`). -/
def cancelMintU (s q S C : UInt64) : SolanaM UInt64 := do
  SolanaM.require (s <= S) TErr.supplyMismatch
  let live ← mulDiv64 s C S
  if live <= q then return s
  mulDiv64 q (S - s) (C - q)

theorem cancelMintU_spec (s q S C m : UInt64) (st st' : SvmState) (hsp : 64 ≤ st.stackSp.toNat)
    (h : cancelMintU s q S C st = .ok m st') :
    s.toNat ≤ S.toNat ∧ m.toNat = cancelMintNat s.toNat q.toNat S.toNat C.toNat := by
  unfold cancelMintU at h
  obtain ⟨u, s1, e0, hr⟩ := et_bind_ok _ _ _ _ _ h
  have hle : s ≤ S := by
    simp only [SolanaM.require] at e0
    split at e0
    · rename_i hc; simpa using hc
    · simp [SolanaM.fail] at e0
  have hle' : s.toNat ≤ S.toNat := UInt64.le_iff_toNat_le.mp hle
  have hs1 : s1 = st := by
    simp only [SolanaM.require] at e0
    split at e0
    · simp [SolanaM.pure] at e0; exact e0.symm
    · simp [SolanaM.fail] at e0
  subst hs1
  refine ⟨hle', ?_⟩
  obtain ⟨live, s2, e1, hr2⟩ := et_bind_ok _ _ _ _ _ hr
  obtain ⟨hd1, hq1, hs2, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) e1
  have hsp2 := et_sp_step _ s2 64 (by omega) hsp hs2
  unfold cancelMintNat
  by_cases hl : live ≤ q
  · simp only [hl, ite_true] at hr2
    simp only [Pure.pure, SolanaM.pure] at hr2
    cases hr2
    have := UInt64.le_iff_toNat_le.mp hl
    rw [hq1] at this
    simp [this]
  · simp only [hl, ite_false] at hr2
    have hl' : ¬ s.toNat * C.toNat / S.toNat ≤ q.toNat := by
      intro hh; apply hl; rw [UInt64.le_iff_toNat_le, hq1]; exact hh
    have hqC := q_lt_C _ _ _ _ hle' hl'
    have hCq : q ≤ C := UInt64.le_iff_toNat_le.mpr (by omega)
    have hSs : (S - s).toNat = S.toNat - s.toNat := UInt64.toNat_sub_of_le _ _ hle
    have hCq' : (C - q).toNat = C.toNat - q.toNat := UInt64.toNat_sub_of_le _ _ hCq
    obtain ⟨hd2, hq2, -, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hr2
    simp only [hl', ite_false]
    rw [hq2, hSs, hCq']

/-- `exitNat p S V` on UInt64 (0 for an empty class). -/
def liveShareU (p V S : UInt64) : SolanaM UInt64 := do
  if S == 0 then pure 0 else mulDiv64 p V S

theorem liveShareU_spec (p V S r : UInt64) (st st' : SvmState) (hsp : 8 ≤ st.stackSp.toNat)
    (h : liveShareU p V S st = .ok r st') :
    r.toNat = exitNat p.toNat S.toNat V.toNat ∧ (st'.stackSp = st.stackSp ∨ st'.stackSp = st.stackSp - 8) := by
  unfold liveShareU at h
  by_cases hS : S == 0
  · simp only [hS, ite_true, Pure.pure, SolanaM.pure] at h
    cases h
    have : S = 0 := by simpa using hS
    subst this
    simp [exitNat]
  · simp only [hS] at h
    obtain ⟨_, hq, hs, -⟩ := mulDiv64_ok_spec _ _ _ _ _ _ hsp h
    exact ⟨by unfold exitNat; rw [hq], hs⟩

/-- `launchQNat` on UInt64: `min(openClaim, live(pending senior) + live(pending junior))` without an overflowing add. -/
def launchQU (openClaim pS vs Ss pJ vj Sj : UInt64) : SolanaM UInt64 := do
  let a ← liveShareU pS vs Ss
  let b ← liveShareU pJ vj Sj
  if openClaim <= a then return openClaim
  let room := openClaim - a
  return (if b < room then a + b else openClaim)

theorem launchQU_spec (oc pS vs Ss pJ vj Sj r : UInt64) (st st' : SvmState) (hsp : 64 ≤ st.stackSp.toNat)
    (h : launchQU oc pS vs Ss pJ vj Sj st = .ok r st') :
    r.toNat = launchQNat oc.toNat pS.toNat vs.toNat Ss.toNat pJ.toNat vj.toNat Sj.toNat := by
  unfold launchQU at h
  obtain ⟨a, s1, e1, hr⟩ := et_bind_ok _ _ _ _ _ h
  obtain ⟨b, s2, e2, hr2⟩ := et_bind_ok _ _ _ _ _ hr
  obtain ⟨ha, hs1⟩ := liveShareU_spec _ _ _ _ _ _ (by omega) e1
  have hsp1 := et_sp_step _ s1 64 (by omega) hsp hs1
  obtain ⟨hb, -⟩ := liveShareU_spec _ _ _ _ _ _ (by omega) e2
  unfold launchQNat
  rw [← ha, ← hb]
  by_cases hl : oc ≤ a
  · simp only [hl, ite_true, Pure.pure, SolanaM.pure] at hr2
    cases hr2
    have := UInt64.le_iff_toNat_le.mp hl
    omega
  · simp only [hl, ite_false, Pure.pure, SolanaM.pure] at hr2
    have hl' : a.toNat < oc.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp (by simpa using hl : a < oc); exact this
    have hroom : (oc - a).toNat = oc.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    by_cases hb' : b < oc - a
    · simp only [hb', ite_true] at hr2
      cases hr2
      have := UInt64.lt_iff_toNat_lt.mp hb'
      rw [hroom] at this
      have hoc := UInt64.toNat_lt oc
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hb', ite_false] at hr2
      cases hr2
      have : ¬ b.toNat < (oc - a).toNat := fun hh => hb' (UInt64.lt_iff_toNat_lt.mpr hh)
      rw [hroom] at this
      omega

/-- `needsOwner` on UInt64 (the CompleteExit signer rule of council r3 #2). -/
def needsOwnerU (q target maxPay : UInt64) : Bool :=
  (target < q && q - target > q / 100000 + 2) || (maxPay > 0 && maxPay < target)

theorem needsOwnerU_spec (q target maxPay : UInt64) :
    needsOwnerU q target maxPay = needsOwner q.toNat target.toNat maxPay.toNat := by
  unfold needsOwnerU needsOwner settleSlack
  by_cases h : target < q
  · have h' : target.toNat < q.toNat := UInt64.lt_iff_toNat_lt.mp h
    have hs : (q - target).toNat = q.toNat - target.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)
    have hq : (q / 100000 + 2).toNat = q.toNat / 100000 + 2 := by
      have : q.toNat / 100000 + 2 < 2 ^ 64 := by have := UInt64.toNat_lt q; omega
      simp [UInt64.toNat_add, UInt64.toNat_div, Nat.mod_eq_of_lt this]
    simp [h, h', UInt64.lt_iff_toNat_lt, hs, hq]
  · have h' : ¬ target.toNat < q.toNat := fun hh => h (UInt64.lt_iff_toNat_lt.mpr hh)
    simp [h, h', UInt64.lt_iff_toNat_lt]

/-- `Sync` step on the stored state (`syncSt3`): bump the senior claim by the FREE live seniors' `bps` share of their
    pro-rata part of the gain above the high-water mark (`bumpU`; pending ticket shares and dead shares take none,
    council r2 #2), and raise the high-water mark. -/
@[noinline] def syncCfg (cData : Ptr) (nav : UInt64) : SolanaM Unit := do
  let hw    ← loadU64 cData CfgOff.hwNav
  let claim ← loadU64 cData CfgOff.seniorClaim
  let ss    ← loadU64 cData CfgOff.seniorShares
  let sd    ← loadU64 cData CfgOff.seniorDead
  let pend  ← loadU64 cData CfgOff.pendSenior
  let bps   ← loadU64 cData CfgOff.seniorTargetBps
  let gain  := if nav > hw then nav - hw else 0
  let bump  ← bumpU gain hw claim bps ss sd pend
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
  storeU8  cData CfgOff.version 3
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

/-- Op 2 (`Sync`): permissionless. Accounts (>= 7): `0. cfg (W)`, `1. seniorMint`, `2. juniorMint`, `3. vault`,
    `4. receipt`, `5. vaultPfl`, `6. percProg`, then the open legs' `Market` accounts (read-only). Re-reads both classes'
    live supply (v3, council r2 #6: an external burn is a donation and never counts as a free live senior), runs Toly's
    `loadFreshPvNav` (every open leg refreshed in this slot) and crystallises the gain above the high-water mark.
    Ix data: `[2]`. -/
def handleSync (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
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
  requireFreshNav (AccountView.dataPtr vault) vaultPfl percProg (n - 7) slot 2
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
  storeU64 cData CfgOff.openClaim (← checkedSub64 (← loadU64 cData CfgOff.openClaim) (← loadU64 t TktOff.claim))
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
  storeU64 cData CfgOff.openClaim (← checkedAdd64 (← loadU64 cData CfgOff.openClaim) q)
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

/-- Op 6 (`LaunchBatch`): permissionless. Syncs at the pool NAV, stores each class's value per share at the launch (the
    upside cap of every ticket in this batch: PV freezes the batch's upside here too, PV:1610-1619) and asks PV
    `RequestWithdrawVault` (PV:1573) for what the open tickets need at the launch price, `batchReqU`: `ceil(Σq * T / cap)`
    + 25% (a PV price drop during the batch) + one share per ticket + 2, at most all but one receipt share (council r2 #3:
    the rest of the tranche keeps earning PV reward slots, PV:878-889, and stays out of PV's AMM-exit trigger, PV:1714).
    Fixes the batch unlock `U = max(slot + max(PV delay, withdrawDelay), lastDeposit + lockup, lastDeposit + 1)`.
    Accounts (>= 9): `0. cfg (W)`, `1. seniorMint`, `2. juniorMint` (both classes' live counts for the snapshot),
    `3. pvProg`, then the PV request list (Toly's `pvRequestWithdraw`):
    `vault (W), receipt (W), tranchePda (owner), vaultPfl, percProg, open legs' markets`. Ix data: `[6]`.
    PV's request re-checks every open leg in this slot (`loadFreshPvNav` mode 2), so the NAV read here is fresh. -/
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
  SolanaM.require ((← loadU64 cData CfgOff.batchActive) == 0) TErr.batchBusy
  let open_ ← loadU64 cData CfgOff.openTickets
  SolanaM.require (open_ > 0) TErr.noTickets
  let vData := AccountView.dataPtr vault
  let rData := AccountView.dataPtr receipt
  let pData := AccountView.dataPtr vaultPfl
  let recSh ← loadU64 rData PercolatorVault.PvRecOff.shares
  SolanaM.require (recSh >= 2) TErr.lastPvShare
  let slot ← getSlot
  -- sync and snapshot the classes' value per share at the launch (`target3`'s launch share)
  let navPre ← poolNavRaw vData rData pData
  syncCfg cData navPre
  let claim ← loadU64 cData CfgOff.seniorClaim
  let vs := if navPre < claim then navPre else claim
  storeU64 cData CfgOff.snapSV vs
  storeU64 cData CfgOff.snapSS (← loadU64 cData CfgOff.seniorShares)
  storeU64 cData CfgOff.snapJV (navPre - vs)
  storeU64 cData CfgOff.snapJS (← loadU64 cData CfgOff.juniorShares)
  storeU64 cData CfgOff.navLast navPre
  storeU64 cData CfgOff.lastSyncSlot slot
  -- the request: sized to what the open tickets can be paid at the launch, `min(Σq, live value of the pending shares)`
  -- per `launchQU` (r3 #3: after a loss the claims `q` overstate it), then `batchReqU` (theorems `launch_q_covers`,
  -- `batch_req_covers`)
  let totSh ← loadU64 vData PercolatorVault.PvOff.totalShares
  let cap ← checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)
  SolanaM.require (cap > 0 && totSh > 0) TErr.pvMismatch
  let qLive ← launchQU (← loadU64 cData CfgOff.openClaim) (← loadU64 cData CfgOff.pendSenior) vs
    (← loadU64 cData CfgOff.seniorShares) (← loadU64 cData CfgOff.pendJunior) (navPre - vs) (← loadU64 cData CfgOff.juniorShares)
  let req ← batchReqU qLive totSh cap open_ recSh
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
  cpiPvAny pvProg vault (n - 4) 5 req 0 (AccountView.keyPtr cfg) bump
  storeU64 cData CfgOff.batchActive 1
  storeU64 cData CfgOff.batchLaunchSeq (← loadU64 cData CfgOff.ticketSeq)
  storeU64 cData CfgOff.batchUnlock unlock
  storeU64 cData CfgOff.batchEligible open_
  storeU64 cData CfgOff.batchLaunchSlot slot
  storeU64 cData CfgOff.batchCount (← checkedAdd64 (← loadU64 cData CfgOff.batchCount) 1)
  log64 EVT_LAUNCH (← loadU64 cData CfgOff.ticketSeq) open_ req unlock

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

/-- Op 4 (`CompleteExit`): permissionless once the ticket's batch is open and `slot >= U`, but only at the ticket's full
    request claim `q` (up to `settleSlack` of rounding) and in full (v4, council r3 #2: `needsOwnerU`): a value further below
    `q` (a loss, or a launch snapshot taken in a dip) or a PARTIAL completion needs the ticket owner's signature, a 0 payout is refused (1016, the ticket rolls into
    the next batch), and a partial must leave shares (#7). v3 (council lean-earn-r2) prices the ticket the way PV prices the batch:
    `target = min(claim, live class share, class share at the batch launch)` (`target3`: losses flow until paid, upside
    is frozen at the launch, as PV:894-902 freezes the tranche's), and burns the PV shares at the BINDING price,
    `b = max(ceil(t*T/cap), ceil(t*pending/exitCap))` (`burnU`), so PV pays at least `t` (`burn_pays_target`, checked:
    `t <= paid <= t + one PV share`). The class is charged exactly `t` (senior: `C -= t`); PV's forfeited upside on the
    burned shares (`delta - t`, the measured NAV drop beyond `t`) is a pool cost borne junior-first, paid for by the
    ticket's own post-launch upside that stays in the pool. `hw -= min(t, delta)`. A junior ticket never moves the senior
    value. Optional `maxPay` (council r2 #4: PV's per-withdraw exit gate, PV:1342-1345): the owner takes `x < t` now,
    `ceil(s*x/t)` shares leave, the rest keeps its claim per share (`q' = floor(q*s'/s)`) and stays in the batch.
    Accounts (>= 16): `0. cfg (W)`, `1. ticket (W)`, `2. ownerWallet (W)` (rent refund; the ticket owner; signer for a
    partial), `3. shareMint` (the ticket's class), `4. pvProg`, then the PV withdraw list (Toly's `pvWithdraw`): `vault,
    receipt, tranchePda (owner, W), destTok (W; token owner = ticket owner), dex, vaultPfl, vaultAuth, mint, dexVault,
    tokProg, percProg, legs / ammCtx / feeds`. Ix data: `[4]` or `[4, maxPay:u64]` (0 = the whole ticket). -/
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
  let sOff := if cls == 0 then CfgOff.seniorShares else CfgOff.juniorShares
  let pOff := if cls == 0 then CfgOff.pendSenior else CfgOff.pendJunior
  let sx ← loadU64 cData sOff
  let s ← loadU64 t TktOff.shares
  let q ← loadU64 t TktOff.claim
  let sV ← loadU64 cData (if cls == 0 then CfgOff.snapSV else CfgOff.snapJV)
  let sS ← loadU64 cData (if cls == 0 then CfgOff.snapSS else CfgOff.snapJS)
  let target ← targetU q s sx vx sS sV
  -- who may settle (r3 #2, `needsOwner`): anyone only pays a ticket its full request value `q` (the owner's own snapshot,
  -- so no outsider chooses the moment a lower value is taken); a value below `q` (a loss, or a launch snapshot taken in
  -- a dip) or a partial payout needs the owner's signature. A ticket worth 0 now is not closed: it rolls on.
  let maxPay ← if ix.len >= 9 then loadU64 ix.ptr 1 else pure 0
  let part := maxPay > 0 && maxPay < target
  if needsOwnerU q target maxPay then SolanaM.require (← AccountView.isSigner wallet) Err.missingRequiredSignature
  let pay := if part then maxPay else target
  SolanaM.require (pay > 0) TErr.exitTooSmall
  let used ← if part then mulDiv64Ceil s pay target else pure s
  -- r3 #7: a partial that would burn every share would close the ticket for less than its target
  SolanaM.require (!part || used < s) TErr.badParams
  -- the PV burn at the binding price
  let totSh ← loadU64 vData PercolatorVault.PvOff.totalShares
  let cap ← checkedAdd64 (← loadU64 pData PflOff.capital) (← loadU64 pData PflOff.totalLockedMm)
  SolanaM.require (cap > 0 && totSh > 0) TErr.pvMismatch
  let pend ← loadU64 rData PercolatorVault.PvRecOff.pendingWithdrawShares
  let exitCap ← loadU64 rData PercolatorVault.PvRecOff.exitCapPayout
  let snap := (← loadU64 vData PercolatorVault.PvOff.withdrawDelaySlots) > 0
  SolanaM.require (pay == 0 || (pend > 0 && (!snap || exitCap > 0))) TErr.queueShort
  let b ← if pay == 0 then pure 0 else burnU snap pay totSh cap pend exitCap
  SolanaM.require (b <= pend) TErr.queueShort
  let preDest ← tokAmount destTok
  if b > 0 then
    let bump ← loadU8 cData CfgOff.pdaBump
    cpiPvAny pvProg vault (n - 5) 3 b 0 (AccountView.keyPtr cfg) bump
  let paid := (← tokAmount destTok) - preDest
  let navPost ← poolNavRaw vData rData pData
  SolanaM.require (navPost <= navPre) TErr.navMismatch
  let delta := navPre - navPost
  -- PV paid the ticket its due, and less than one PV share more (`burn_pays_target`; the ceil burn)
  let slack1 ← mulDiv64Ceil 1 cap totSh
  let slack2 ← if snap && pend > 0 then mulDiv64Ceil 1 exitCap pend else pure 0
  SolanaM.require (paid >= pay && paid <= pay + slack1 + slack2) TErr.navMismatch
  -- a junior ticket bears its own PV forfeit: the senior value is untouched
  if cls == 1 then SolanaM.require (navPre < claim || navPost >= claim) TErr.navMismatch
  -- the class: `used` shares leave, the class is charged exactly `pay`; the forfeit `delta - pay` stays a pool loss
  storeU64 cData sOff (← checkedSub64 sx used)
  if cls == 0 then storeU64 cData CfgOff.seniorClaim (← checkedSub64 claim pay)
  let hwDrop := if pay < delta then pay else delta
  storeU64 cData CfgOff.hwNav (← checkedSub64 (← loadU64 cData CfgOff.hwNav) hwDrop)
  storeU64 cData CfgOff.navLast navPost
  storeU64 cData CfgOff.lastSyncSlot slot
  storeU64 t TktOff.paid (← checkedAdd64 (← loadU64 t TktOff.paid) paid)
  log64 EVT_COMPLETE (← loadU64 t TktOff.ticketNo) pay paid delta
  if used < s then
    -- partial: the rest of the ticket keeps its claim per share and stays in this batch
    let q' ← mulDiv64 q (s - used) s
    storeU64 cData pOff (← checkedSub64 (← loadU64 cData pOff) used)
    storeU64 cData CfgOff.openClaim (← checkedSub64 (← loadU64 cData CfgOff.openClaim) (q - q'))
    storeU64 t TktOff.shares (s - used)
    storeU64 t TktOff.claim q'
  else
    closeTicket cData ticket wallet

/-- Op 5 (`CancelExit`): the ticket owner takes the shares back (no PV call; allowed in any state, impaired included). A
    junior ticket gets all of them back (1:1). A SENIOR ticket gets `cancelMintU` of them (council r3 #1): all of them if the
    class did not gain since the request, else the shares worth the claim `q` at the post-burn price, and the rest leave
    the class count, so the gain bump (sized for the FREE seniors, `bumpU`) is not taken through a cancel.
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
  let q ← loadU64 t TktOff.claim
  -- r3 #1: a senior ticket takes back `cancelMintU` shares (worth at most its claim `q`); the rest of the ticket's shares
  -- leave the class count, so the gain bump that was sized for the free seniors stays with them (theorem
  -- `cancel_value_le_claim`; nothing gained since the request = all `s` shares, the old 1:1 re-mint). Juniors take no bump.
  let m ← if cls == 0 then do
      let sx ← loadU64 cData CfgOff.seniorShares
      let m ← cancelMintU s q sx (← loadU64 cData CfgOff.seniorClaim)
      storeU64 cData CfgOff.seniorShares (← checkedSub64 sx (← checkedSub64 s m))
      pure m
    else pure s
  let bump ← loadU8 cData CfgOff.pdaBump
  tokenMintToSigned tokProg shareMint userShareTok pda m TAG_ETRN (AccountView.keyPtr cfg) bump
  log64 EVT_CANCEL (← loadU64 t TktOff.ticketNo) m (cls.toUInt64) (s - m)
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
