import LeanSVM.Verify.Hygiene

/-!
Generic alternating-game `ExitGame` kernel (Issue #193).

Models observations (`observe`), owner-prepared commands (`choose`), admissible environment
interleavings (`env`, plus reflexive-transitive closure `EnvStar`), charged execution outcomes
(`result`), rank/progress bounds (`bound`, `playable`, `anyReply`), charged attempt counts
(`PlayAtt`), and lower bounds on credited value (`ValueContract`, `valued_play_bound`).
-/

namespace Percolator.Verify.AbstractExitGame

/-! ## 1. Admissible Environment Closure (`EnvStar`) -/

/-- Reflexive-transitive closure of single-step admissible environment actions. -/
inductive EnvStar {S : Type} (step : S → S → Prop) : S → S → Prop where
  | refl (s : S) : EnvStar step s s
  | tail {s t u : S} : EnvStar step s t → step t u → EnvStar step s u

theorem envStar_refl {S : Type} {step : S → S → Prop} (s : S) : EnvStar step s s :=
  .refl s

theorem envStar_single {S : Type} {step : S → S → Prop} {s t : S} (h : step s t) :
    EnvStar step s t :=
  .tail (.refl s) h

theorem envStar_trans {S : Type} {step : S → S → Prop} {s t u : S}
    (h₁ : EnvStar step s t) (h₂ : EnvStar step t u) : EnvStar step s u := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hStep ih => exact .tail ih hStep

theorem envStar_preserves {S : Type} {step : S → S → Prop} {P : S → Prop}
    (hPres : ∀ s t, P s → step s t → P t) {s t : S} (hs : P s) (hStar : EnvStar step s t) :
    P t := by
  induction hStar with
  | refl => exact hs
  | tail _ hStep ih => exact hPres _ _ ih hStep

theorem envStar_preserves_under {S : Type} {step : S → S → Prop} {Inv P : S → Prop}
    (hInv : ∀ s t, Inv s → step s t → Inv t)
    (hPres : ∀ s t, Inv s → P s → step s t → P t)
    {s t : S} (hsI : Inv s) (hsP : P s) (hStar : EnvStar step s t) :
    Inv t ∧ P t := by
  induction hStar with
  | refl => exact ⟨hsI, hsP⟩
  | tail _ hStep ih => exact ⟨hInv _ _ ih.1 hStep, hPres _ _ ih.1 ih.2 hStep⟩

/-! ## 2. Alternating Exit Game & Contract -/

/-- Generic alternating-turn exit game over state `S`, observation `O`, and command `A`. -/
structure Game (S O A : Type) where
  inv : S → Prop
  goal : S → Prop
  observe : S → O
  choose : O → A
  rank : S → Nat
  env : S → S → Prop
  ready : S → A → Prop
  result : S → A → S → Nat → Prop
  cap : Nat

/-- Inductive step wrapper so `Contract.decision` binds `u` and `fee` cleanly under Hygiene. -/
inductive GameStep {S O A : Type} (g : Game S O A) : S → A → S → Nat → Prop where
  | mk {t : S} {a : A} {u : S} {fee : Nat} : g.result t a u fee → GameStep g t a u fee

/-- Soundness contract guaranteeing progress and bounded fee expenditure across interference. -/
structure Contract {S O A : Type} (g : Game S O A) : Prop where
  zero : ∀ s, g.inv s → g.rank s = 0 → g.goal s
  available : ∀ s, g.inv s → ¬ g.goal s → g.ready s (g.choose (g.observe s))
  quiet : ∀ s, g.inv s → g.env s s
  closed : ∀ s t, g.inv s → g.env s t → g.inv t
  sticky : ∀ s t, g.inv s → g.goal s → g.env s t → g.goal t
  decision : ∀ s t, g.inv s → ¬ g.goal s → g.env s t →
    ∃ u fee, GameStep g t (g.choose (g.observe s)) u fee
  decrease : ∀ s t u fee, g.inv s → ¬ g.goal s → g.env s t →
    g.result t (g.choose (g.observe s)) u fee →
    g.inv u ∧ fee ≤ g.cap ∧ (g.goal u ∨ g.rank u < g.rank s)

/-- Alternating play of up to `n` turns from `s` ending at `z` with total fee `cost`. -/
inductive Play {S O A : Type} (g : Game S O A) : S → Nat → S → Nat → Prop where
  | stop (s : S) (n : Nat) (done : g.goal s) : Play g s n s 0
  | empty (s : S) : Play g s 0 s 0
  | turn {s t u z : S} {n fee rest : Nat}
      (live : ¬ g.goal s) (can : g.ready s (g.choose (g.observe s)))
      (env : g.env s t) (step : g.result t (g.choose (g.observe s)) u fee)
      (tail : Play g u n z rest) : Play g s (n + 1) z (fee + rest)

/-- Play tracking exact charged owner attempts `att` alongside turn budget `n`. -/
inductive PlayAtt {S O A : Type} (g : Game S O A) : S → Nat → Nat → S → Nat → Prop where
  | stop (s : S) (n : Nat) (done : g.goal s) : PlayAtt g s n 0 s 0
  | empty (s : S) : PlayAtt g s 0 0 s 0
  | turn {s t u z : S} {n att fee rest : Nat}
      (live : ¬ g.goal s) (can : g.ready s (g.choose (g.observe s)))
      (env : g.env s t) (step : g.result t (g.choose (g.observe s)) u fee)
      (tail : PlayAtt g u n att z rest) : PlayAtt g s (n + 1) (att + 1) z (fee + rest)

theorem bound {S O A : Type} (g : Game S O A) (h : Contract g) {s z : S} {n cost : Nat}
    (p : Play g s n z cost) (ok : g.inv s) (fuel : g.rank s ≤ n) :
    g.goal z ∧ cost ≤ n * g.cap := by
  induction p with
  | stop _ _ done => exact ⟨done, Nat.zero_le _⟩
  | empty => exact ⟨h.zero _ ok (by omega), Nat.zero_le _⟩
  | @turn s t u z n fee rest live _can env step tail ih =>
    obtain ⟨next, price, progress⟩ := h.decrease s t u fee ok live env step
    rw [Nat.succ_mul]
    rcases progress with done | lower
    · cases tail with
      | stop _ _ goal => exact ⟨goal, by omega⟩
      | empty => exact ⟨done, by omega⟩
      | turn still _ _ _ _ => exact (still done).elim
    · obtain ⟨goal, paid⟩ := ih next (by omega)
      exact ⟨goal, by omega⟩

theorem play_preserves_inv {S O A : Type} (g : Game S O A) (h : Contract g) {s z : S}
    {n cost : Nat} (p : Play g s n z cost) (ok : g.inv s) : g.inv z := by
  induction p with
  | stop => exact ok
  | empty => exact ok
  | turn live _ env step _ ih => exact ih (h.decrease _ _ _ _ ok live env step).1

theorem bound_at_rank {S O A : Type} (g : Game S O A) (h : Contract g) {s z : S} {cost : Nat}
    (p : Play g s (g.rank s) z cost) (ok : g.inv s) :
    g.goal z ∧ cost ≤ g.rank s * g.cap :=
  bound g h p ok (Nat.le_refl _)

theorem playable {S O A : Type} (g : Game S O A) (h : Contract g) (n : Nat) (s : S)
    (ok : g.inv s) : ∃ z cost, Play g s n z cost := by
  induction n generalizing s with
  | zero => exact ⟨s, 0, .empty s⟩
  | succ n ih =>
    by_cases goal : g.goal s
    · exact ⟨s, 0, .stop s _ goal⟩
    · have env := h.quiet s ok
      obtain ⟨u, fee, step⟩ := h.decision s s ok goal env
      cases step with | mk hStep =>
        obtain ⟨z, rest, tail⟩ := ih u (h.decrease s s u fee ok goal env hStep).1
        exact ⟨z, fee + rest, .turn goal (h.available s ok goal) env hStep tail⟩

theorem playable_at_rank {S O A : Type} (g : Game S O A) (h : Contract g) (s : S)
    (ok : g.inv s) : ∃ z cost, Play g s (g.rank s) z cost ∧ g.goal z ∧ cost ≤ g.rank s * g.cap := by
  obtain ⟨z, cost, p⟩ := playable g h (g.rank s) s ok
  exact ⟨z, cost, p, bound_at_rank g h p ok⟩

theorem anyReply {S O A : Type} (g : Game S O A) (h : Contract g) (n : Nat) (s t : S)
    (ok : g.inv s) (live : ¬ g.goal s) (env : g.env s t) :
    ∃ u fee z rest, GameStep g t (g.choose (g.observe s)) u fee ∧
      Play g u n z rest ∧ Play g s (n + 1) z (fee + rest) := by
  obtain ⟨u, fee, step⟩ := h.decision s t ok live env
  cases step with | mk hStep =>
    obtain ⟨z, rest, tail⟩ := playable g h n u (h.decrease s t u fee ok live env hStep).1
    exact ⟨u, fee, z, rest, .mk hStep, tail, .turn live (h.available s ok live) env hStep tail⟩

theorem play_has_attempts {S O A : Type} {g : Game S O A} {s z : S} {n cost : Nat}
    (p : Play g s n z cost) : ∃ att, att ≤ n ∧ PlayAtt g s n att z cost := by
  induction p with
  | stop s n done => exact ⟨0, Nat.zero_le _, .stop s n done⟩
  | empty s => exact ⟨0, Nat.le_refl _, .empty s⟩
  | turn live can env step _ ih =>
    obtain ⟨att, hLe, hAtt⟩ := ih
    exact ⟨att + 1, Nat.succ_le_succ hLe, .turn live can env step hAtt⟩

theorem playAtt_to_play {S O A : Type} {g : Game S O A} {s z : S} {n att cost : Nat}
    (p : PlayAtt g s n att z cost) : Play g s n z cost := by
  induction p with
  | stop s n done => exact .stop s n done
  | empty s => exact .empty s
  | turn live can env step _ ih => exact .turn live can env step ih

private theorem playAtt_att_le {S O A : Type} {g : Game S O A} {s z : S} {n att cost : Nat}
    (p : PlayAtt g s n att z cost) : att ≤ n := by
  induction p with
  | stop => exact Nat.zero_le _
  | empty => exact Nat.le_refl _
  | turn _ _ _ _ _ ih => exact Nat.succ_le_succ ih

theorem playAtt_bounds {S O A : Type} (g : Game S O A) (h : Contract g) {s z : S}
    {n att cost : Nat} (p : PlayAtt g s n att z cost) (ok : g.inv s) (fuel : g.rank s ≤ n) :
    att ≤ n ∧ g.goal z ∧ cost ≤ n * g.cap :=
  ⟨playAtt_att_le p, bound g h (playAtt_to_play p) ok fuel⟩

/-! ## 3. Credited Value Lower Bound (`ValueContract`) -/

/-- Monotonicity of a credited value lower bound `floor` against `credited` at `goal`. -/
structure ValueContract {S O A : Type} (g : Game S O A) (credited floor : S → Nat) : Prop where
  env_lb : ∀ s t, g.inv s → g.env s t → floor s ≤ floor t
  step_lb : ∀ s t u fee, g.inv s → ¬ g.goal s → g.env s t →
    g.result t (g.choose (g.observe s)) u fee → floor t ≤ floor u
  goal_val : ∀ s, g.inv s → g.goal s → floor s ≤ credited s

theorem valued_play_floor {S O A : Type} (g : Game S O A) (h : Contract g)
    {credited floor : S → Nat} (hv : ValueContract g credited floor)
    {s z : S} {n cost : Nat} (p : Play g s n z cost) (ok : g.inv s) :
    g.inv z ∧ floor s ≤ floor z := by
  induction p with
  | stop _ _ _ => exact ⟨ok, Nat.le_refl _⟩
  | empty _ => exact ⟨ok, Nat.le_refl _⟩
  | @turn s t u z n fee rest live _can env step _ ih =>
    have hFl₁ : floor s ≤ floor t := hv.env_lb s t ok env
    have hFl₂ : floor t ≤ floor u := hv.step_lb s t u fee ok live env step
    have hInvU : g.inv u := (h.decrease s t u fee ok live env step).1
    obtain ⟨hInvZ, hFl₃⟩ := ih hInvU
    exact ⟨hInvZ, Nat.le_trans hFl₁ (Nat.le_trans hFl₂ hFl₃)⟩

/-- Combined exit guarantee: goal reached, fee bounded by `n * g.cap`, and credited value
    at least `floor s`. -/
theorem valued_play_bound {S O A : Type} (g : Game S O A) (h : Contract g)
    {credited floor : S → Nat} (hv : ValueContract g credited floor)
    {s z : S} {n cost : Nat} (p : Play g s n z cost) (ok : g.inv s) (fuel : g.rank s ≤ n) :
    g.goal z ∧ cost ≤ n * g.cap ∧ floor s ≤ credited z := by
  obtain ⟨hGoal, hCost⟩ := bound g h p ok fuel
  obtain ⟨hInvZ, hFl⟩ := valued_play_floor g h hv p ok
  exact ⟨hGoal, hCost, Nat.le_trans hFl (hv.goal_val z hInvZ hGoal)⟩

/-! ## 4. Concrete `decide +kernel` Witness -/

private def sampleGame : Game Nat Nat Nat where
  inv := fun s => s ≤ 2
  goal := fun s => s = 0
  observe := id
  choose := id
  rank := id
  env := fun s t => t ≤ s
  ready := fun s a => s = a ∧ s > 0
  result := fun t _ u fee => (if t = 0 then u = 0 else u = t - 1) ∧ fee = 1
  cap := 1

theorem exitGame_witness :
    PlayAtt sampleGame 2 2 2 0 2 ∧
    Play sampleGame 2 2 0 2 := by
  have h1 : PlayAtt sampleGame 1 1 1 0 1 :=
    .turn (t := 1) (by simp [sampleGame]) (by simp [sampleGame]) (by simp [sampleGame])
      (by simp [sampleGame]) (.stop 0 0 (by simp [sampleGame]))
  have h2 : PlayAtt sampleGame 2 2 2 0 2 :=
    .turn (t := 2) (by simp [sampleGame]) (by simp [sampleGame]) (by simp [sampleGame])
      (by simp [sampleGame]) h1
  exact ⟨h2, playAtt_to_play h2⟩

end Percolator.Verify.AbstractExitGame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExitGame."
