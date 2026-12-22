import Percolator.Verify.AbstractExitGame

/-!
# Queued LP exit as an alternating `ExitGame` (shared by `PromiseVaultLp` and `PromiseInsuranceLp`)

One LP leaves a share pool through the queued-exit path that both `PercolatorVault` and
`InsuranceModule` implement:

  `idle` --request--> `queued` --(one charged attempt per slot until the timer matures)-->
  [`derisk`: a reducing fill clears open IM when the `20%` exit gate would reject] --withdraw--> `done`

The state is deliberately small and readable:

* `cash` is the backing the withdrawal is priced against (vault realized capital, insurance cash `I`),
* `front` is the receivable that counts for the request-time cap but is never paid out (insurance `F`,
  `0` for the vault),
* `cap` is the request-time payout cap `floor(mine * (cash + front) / shares)`,
* `im` is the vault's open initial margin (`0` for insurance).

**Two relies, two guarantees.** Between any two owner attempts every other actor may act.
* `ProgressEnv` (progress rely): it (1) leaves this LP's receipt alone, (2) never moves the timer
  backwards, (3) never adds open IM (the matcher is armed reduce-only), and (4) never burns below this
  LP's shares. `cash` and `front` are unconstrained, so realized losses and insurance fronting draws ARE
  allowed (`progressEnv_of_loss`). Under it `queued_exit_bounded_under_losses` proves the exit finishes
  in at most `delay + 3` attempts and never pays above the cap. It proves NO value floor.
* `Env` (value rely, alias `ValueEnv`) = `ProgressEnv` plus (5) no dilution: `cash` per share never falls. Clause (5) is
  discharged for deposits and withdrawals by the no-dilution theorems of the two promise files. Only
  under `Env` does `queued_exit_bounded_and_fair` add the floor "paid at least the starting claim".

**Model assumption.** The `derisk` attempt sets `im := 0`. That an LP can always find such a reducing
fill is an assumption of this model, not something the compiled vault proves.
-/

namespace Percolator.Verify.PromiseLpExitGame

open Percolator.Verify.AbstractExitGame

/-! ## 1. Integer ratio toolkit (`NAV / S` compared by cross-multiplication) -/

/-- Chaining two per-share comparisons: `a/s₀ ≤ b/s₁` and `b/s₁ ≤ c/s₂` give `a/s₀ ≤ c/s₂`. -/
theorem ratio_trans {a b c s₀ s₁ s₂ : Nat} (h₁ : 0 < s₁) (hab : a * s₁ ≤ b * s₀)
    (hbc : b * s₂ ≤ c * s₁) : a * s₂ ≤ c * s₀ := by
  have e₁ : a * s₂ * s₁ = a * s₁ * s₂ := Nat.mul_right_comm a s₂ s₁
  have e₂ : b * s₀ * s₂ = b * s₂ * s₀ := Nat.mul_right_comm b s₀ s₂
  have e₃ : c * s₁ * s₀ = c * s₀ * s₁ := Nat.mul_right_comm c s₁ s₀
  have k₁ := Nat.mul_le_mul_right s₂ hab
  have k₂ := Nat.mul_le_mul_right s₀ hbc
  exact Nat.le_of_mul_le_mul_right (by omega) h₁

/-- A holder of `m` shares is worth at least as much after the per-share value went up. -/
theorem claim_mono {m c s c' s' : Nat} (hs' : 0 < s') (h : c * s' ≤ c' * s) :
    m * c / s ≤ m * c' / s' := by
  rcases Nat.eq_zero_or_pos s with hz | hs
  · simp [hz]
  · refine (Nat.le_div_iff_mul_le hs').mpr (Nat.le_of_mul_le_mul_right ?_ hs)
    have k₁ := Nat.mul_le_mul_right s' (Nat.div_mul_le_self (m * c) s)
    have k₂ := Nat.mul_le_mul_left m h
    have e₁ : m * c / s * s' * s = m * c / s * s * s' := Nat.mul_right_comm _ s' s
    have e₂ : m * c * s' = m * (c * s') := Nat.mul_assoc m c s'
    have e₃ : m * c' * s = m * (c' * s) := Nat.mul_assoc m c' s
    omega

/-! ## 2. The queued-exit state machine -/

inductive Phase where | idle | queued | done
  deriving DecidableEq

/-- Pool plus one exiting LP. See the module docstring for the meaning of every field. -/
structure Lp where
  phase : Phase
  (wait cash front shares mine cap im paid : Nat)
  deriving DecidableEq

/-- Live pro-rata cash claim of the exiting LP: `floor(mine * cash / shares)`. -/
def claim (s : Lp) : Nat := s.mine * s.cash / s.shares

/-- What a matured withdrawal pays: the live claim, capped by the request-time cap. -/
def pay (s : Lp) : Nat := min (claim s) s.cap

/-- The `WithdrawVault` exit gate: a zero payout always passes, a paying exit needs `im ≤ equity' / 5`. -/
def gateOk (s : Lp) : Prop := pay s = 0 ∨ s.im ≤ (s.cash - pay s) / 5

instance (s : Lp) : Decidable (gateOk s) :=
  inferInstanceAs (Decidable (pay s = 0 ∨ s.im ≤ (s.cash - pay s) / 5))

/-- One owner attempt on a pool whose exit delay is `delay` slots. -/
def attempt (delay : Nat) (t : Lp) : Lp :=
  match t.phase with
  | .idle => { t with phase := .queued, wait := delay, cap := t.mine * (t.cash + t.front) / t.shares }
  | .queued =>
    if t.wait ≠ 0 then { t with wait := t.wait - 1 }
    else if gateOk t then
      { t with phase := .done, paid := pay t, cash := t.cash - pay t, shares := t.shares - t.mine, mine := 0 }
    else { t with im := 0 }
  | .done => t

/-- The PROGRESS rely: receipt intact, timer and IM never go up, shares stay above this LP's. It says
    nothing about `cash` or `front`, so realized losses and fronting draws are admissible. -/
structure ProgressEnv (s t : Lp) : Prop where
  (phase : t.phase = s.phase) (mine : t.mine = s.mine) (cap : t.cap = s.cap) (paid : t.paid = s.paid)
  (wait : t.wait ≤ s.wait) (im : t.im ≤ s.im)
  locked : t.phase ≠ .done → t.mine < t.shares

/-- The VALUE rely: the progress rely plus no dilution (`cash` per share never falls). -/
structure Env (s t : Lp) : Prop extends ProgressEnv s t where
  noDilution : t.phase ≠ .done → s.cash * t.shares ≤ t.cash * s.shares

abbrev ValueEnv := Env

/-- Invariant: dead shares keep the pool non-empty, and a finished exit never beat its cap. -/
def Inv (s : Lp) : Prop := (s.phase ≠ .done → s.mine < s.shares) ∧ (s.phase = .done → s.paid ≤ s.cap)

/-- Remaining owner attempts: request, one per timer slot, at most one derisk, one withdraw. -/
def rank (delay : Nat) (s : Lp) : Nat :=
  match s.phase with
  | .idle => delay + 3
  | .queued => s.wait + (if s.im = 0 then 1 else 2)
  | .done => 0

/-- Value floor: the cash already paid once done, the capped live claim while queued, the claim before. -/
def floor (s : Lp) : Nat :=
  match s.phase with
  | .idle => claim s
  | .queued => pay s
  | .done => s.paid

/-- The queued LP exit as an `AbstractExitGame.Game` over a rely `env`. Every attempt costs one fee unit. -/
def gameOf (env : Lp → Lp → Prop) (delay : Nat) : Game Lp Unit Unit :=
  { inv := Inv, goal := fun s => s.phase = .done, observe := fun _ => (), choose := fun _ => (),
    rank := rank delay, env := env, ready := fun _ _ => True, cap := 1,
    result := fun t _ u fee => u = attempt delay t ∧ fee = 1 }
/-- The value game: others obey `Env` (no dilution). -/
def game (delay : Nat) : Game Lp Unit Unit := gameOf Env delay
/-- The progress game: others obey only `ProgressEnv`, so losses may be realized between attempts. -/
def progressGame (delay : Nat) : Game Lp Unit Unit := gameOf ProgressEnv delay

/-! ## 3. Contract: bounded exit, whatever the environment does within the PROGRESS rely -/

theorem gate_im_pos {t : Lp} (h : ¬ gateOk t) : t.im ≠ 0 := fun hz => h (.inr (by omega))

theorem attempt_progress {delay : Nat} {s t : Lp} (live : s.phase ≠ .done) (e : ProgressEnv s t) :
    Inv (attempt delay t) ∧ ((attempt delay t).phase = .done ∨ rank delay (attempt delay t) < rank delay s) := by
  have hLock := e.locked
  have hPh := e.phase
  have hW := e.wait
  have hIm := e.im
  cases hp : s.phase with
  | done => exact absurd hp live
  | idle =>
    rw [hp] at hPh
    refine ⟨⟨fun _ => ?_, ?_⟩, .inr ?_⟩
    · simpa [attempt, hPh] using hLock (by simp [hPh])
    · simp [attempt, hPh]
    · simp only [attempt, rank, hPh, hp]
      split
      all_goals omega
  | queued =>
    rw [hp] at hPh
    have hLt := hLock (by simp [hPh])
    by_cases hw : t.wait = 0
    · by_cases hg : gateOk t
      · refine ⟨⟨?_, ?_⟩, .inl ?_⟩
        · simp [attempt, hPh, hw, hg]
        · simpa [attempt, hPh, hw, hg, pay] using Nat.min_le_right _ _
        · simp [attempt, hPh, hw, hg]
      · have hpos := gate_im_pos hg
        refine ⟨⟨fun _ => ?_, ?_⟩, .inr ?_⟩
        · simpa [attempt, hPh, hw, hg] using hLt
        · simp [attempt, hPh, hw, hg]
        · simp only [attempt, rank, hPh, hp, hw, hg, ne_eq, not_true_eq_false, ↓reduceIte]
          split
          all_goals omega
    · refine ⟨⟨fun _ => ?_, ?_⟩, .inr ?_⟩
      · simpa [attempt, hPh, hw] using hLt
      · simp [attempt, hPh, hw]
      · simp only [attempt, rank, hPh, hp, hw, ne_eq, not_false_eq_true, ↓reduceIte]
        split
        all_goals split
        all_goals omega

theorem env_refl {s : Lp} (hs : Inv s) : Env s s :=
  ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, hs.1⟩, fun _ => Nat.le_refl _⟩

theorem env_inv {s t : Lp} (hs : Inv s) (e : ProgressEnv s t) : Inv t :=
  ⟨e.locked, fun h => by simpa [e.paid, e.cap] using hs.2 (e.phase ▸ h)⟩

/-- Realized losses and fronting draws are progress-rely moves: ANY new `cash` and `front` is admissible. -/
theorem progressEnv_of_loss {s : Lp} (hs : Inv s) (cash front : Nat) :
    ProgressEnv s { s with cash := cash, front := front } :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, hs.1⟩

/-- **Bounded exit.** The game meets the `AbstractExitGame` contract for every delay and EVERY rely that
    is reflexive on `Inv` and at least as strong as `ProgressEnv`. No-dilution is never used. -/
theorem contractOf {env : Lp → Lp → Prop} (hP : ∀ {s t}, env s t → ProgressEnv s t)
    (hR : ∀ s, Inv s → env s s) (delay : Nat) : Contract (gameOf env delay) where
  zero := fun s _ (h : rank delay s = 0) => show s.phase = .done by grind [rank]
  available := fun _ _ _ => trivial
  quiet := hR
  closed := fun _ _ hs e => env_inv hs (hP e)
  sticky := fun _ _ _ g e => (hP e).phase.trans g
  decision := fun _ t _ _ _ => ⟨attempt delay t, 1, .mk ⟨rfl, rfl⟩⟩
  decrease := fun s t u fee _ live e r => by
    obtain ⟨rfl, rfl⟩ := r
    exact ⟨(attempt_progress live (hP e)).1, Nat.le_refl 1, (attempt_progress live (hP e)).2⟩

theorem contract (delay : Nat) : Contract (game delay) := contractOf Env.toProgressEnv (fun _ => env_refl) delay

/-- One turn in the shape concrete witnesses use: the environment moves `s` to `t`, then the owner acts. -/
theorem play_turn {delay : Nat} {s t z : Lp} {n rest : Nat} (live : s.phase ≠ .done) (e : Env s t)
    (tail : Play (game delay) (attempt delay t) n z rest) : Play (game delay) s (n + 1) z (rest + 1) :=
  Nat.add_comm 1 rest ▸ .turn live trivial e ⟨rfl, rfl⟩ tail
/-- A quiet turn: nobody else moves, then the owner acts on `s` itself. -/
theorem play_quiet {delay : Nat} {s z : Lp} {n rest : Nat} (live : s.phase ≠ .done) (hs : Inv s)
    (tail : Play (game delay) (attempt delay s) n z rest) : Play (game delay) s (n + 1) z (rest + 1) :=
  play_turn live (env_refl hs) tail

/-- From `.idle` the rank is `delay + 3`, so that many turns are enough fuel, for every rely. -/
theorem rank_idle {E : Lp → Lp → Prop} {delay n : Nat} {s : Lp} (hIdle : s.phase = .idle) (hn : delay + 3 ≤ n) :
    (gameOf E delay).rank s ≤ n := by simpa [gameOf, rank, hIdle] using hn
/-- **Bounded exit, any rely.** Against EVERY rely `E` that implies `ProgressEnv` and is reflexive on `Inv` (the
    quiet move the `AbstractExitGame` contract requires), an idle LP has a play that finishes, and every play of
    at least `delay + 3` turns ends `done` after at most that many charged attempts, paying at most the cap. -/
theorem queued_exit_bounded_of {E : Lp → Lp → Prop} (hP : ∀ {a b}, E a b → ProgressEnv a b)
    (hR : ∀ a, Inv a → E a a) (delay : Nat) {s : Lp} (hs : Inv s) (hIdle : s.phase = .idle) :
    (∃ z cost, Play (gameOf E delay) s (delay + 3) z cost) ∧
    ∀ {z : Lp} {n cost : Nat}, Play (gameOf E delay) s n z cost → delay + 3 ≤ n →
      z.phase = .done ∧ cost ≤ n ∧ z.paid ≤ z.cap := by
  refine ⟨playable _ (contractOf hP hR delay) _ s hs, fun {z n cost} p hn => ?_⟩
  obtain ⟨hGoal, hCost⟩ := bound _ (contractOf hP hR delay) p hs (rank_idle hIdle hn)
  exact ⟨hGoal, by simpa [gameOf] using hCost, (play_preserves_inv _ (contractOf hP hR delay) p hs).2 hGoal⟩

/-! ## 4. Value contract (needs `Env`): the exit pays at least the claim the LP started with -/

theorem floor_attempt (delay : Nat) {t : Lp} : floor t ≤ floor (attempt delay t) := by
  cases hp : t.phase with
  | done => simp [attempt, hp]
  | idle =>
    have hLe : claim t ≤ t.mine * (t.cash + t.front) / t.shares :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    simpa [attempt, floor, hp, pay, claim] using Nat.le_min.mpr ⟨Nat.le_refl _, hLe⟩
  | queued =>
    by_cases hw : t.wait = 0
    · by_cases hg : gateOk t
      · simp [attempt, floor, hp, hw, hg]
      · simp [attempt, floor, hp, hw, hg, pay, claim]
    · simp [attempt, floor, hp, hw, pay, claim]

theorem floor_env {s t : Lp} (e : Env s t) : floor s ≤ floor t := by
  have hPh := e.phase
  have hc : s.phase ≠ .done → claim s ≤ claim t := fun live => by
    have hLive : t.phase ≠ .done := hPh ▸ live
    have hPos : 0 < t.shares := Nat.lt_of_le_of_lt (Nat.zero_le _) (e.locked hLive)
    simpa [claim, e.mine] using claim_mono (m := s.mine) hPos (e.noDilution hLive)
  cases hp : s.phase with
  | done => simp [floor, hp, hp ▸ hPh, e.paid]
  | idle => simpa [floor, hp, hp ▸ hPh] using hc (by simp [hp])
  | queued =>
    have h := hc (by simp [hp])
    simp only [floor, hp, hp ▸ hPh, pay, e.cap]
    omega

/-- **Value floor.** Credited cash `paid` at the goal is at least the starting `floor`. -/
theorem valueContract (delay : Nat) : ValueContract (game delay) (fun s => s.paid) floor where
  env_lb := fun _ _ _ e => floor_env e
  step_lb := fun _ t _ _ _ _ _ r => r.1 ▸ floor_attempt delay
  goal_val := fun s _ g => by simp [floor, show s.phase = .done from g]

/-- **Queued exit, end to end (value rely `Env`).** `queued_exit_bounded_of` at `Env`, plus the value floor: from
    any not-yet-requested position the LP has a play that finishes, and EVERY play of at least `delay + 3` turns
    (any `Env` interference) ends `done` after at most that many charged attempts, having paid at least the
    LP's starting pro-rata cash claim and at most the request-time cap. -/
theorem queued_exit_bounded_and_fair (delay : Nat) {s : Lp} (hs : Inv s) (hIdle : s.phase = .idle) :
    (∃ z cost, Play (game delay) s (delay + 3) z cost) ∧
    ∀ {z : Lp} {n cost : Nat}, Play (game delay) s n z cost → delay + 3 ≤ n →
      z.phase = .done ∧ cost ≤ n ∧ s.mine * s.cash / s.shares ≤ z.paid ∧ z.paid ≤ z.cap := by
  obtain ⟨hPlay, hAll⟩ := queued_exit_bounded_of Env.toProgressEnv (fun _ => env_refl) delay hs hIdle
  refine ⟨hPlay, fun p hn => ⟨(hAll p hn).1, (hAll p hn).2.1, ?_, (hAll p hn).2.2⟩⟩
  simpa [floor, hIdle, claim] using
    (valued_play_bound (game delay) (contract delay) (valueContract delay) p hs (rank_idle hIdle hn)).2.2

/-- **Queued exit is bounded even under realized losses.** `queued_exit_bounded_of` at the progress rely alone
    (others may realize losses or draw fronting, lowering `cash` per share arbitrarily). No lower bound on `paid`
    is claimed here: a loss can shrink the payout, down to zero. The floor needs `Env` (`..._bounded_and_fair`). -/
theorem queued_exit_bounded_under_losses (delay : Nat) {s : Lp} (hs : Inv s) (hIdle : s.phase = .idle) :
    (∃ z cost, Play (progressGame delay) s (delay + 3) z cost) ∧
    ∀ {z : Lp} {n cost : Nat}, Play (progressGame delay) s n z cost → delay + 3 ≤ n →
      z.phase = .done ∧ cost ≤ n ∧ z.paid ≤ z.cap :=
  queued_exit_bounded_of id (fun _ hs => (env_refl hs).toProgressEnv) delay hs hIdle

end Percolator.Verify.PromiseLpExitGame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseLpExitGame."
