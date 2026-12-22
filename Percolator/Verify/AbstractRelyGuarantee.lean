/-
  Percolator.Verify.AbstractRelyGuarantee
  Pillar 3 (M8) General Rely-Guarantee Compositional Verification Framework.

  Provides a state-polymorphic Rely-Guarantee calculus (`RGModule σ`) supporting:
  1. Two-module parallel composition (`InterleavedStep`, `rg_parallel_compose`, `rgCompose2`).
  2. N-program compositional lifting (`MultiModuleStep`, `rg_n_compose`, `rgComposeN`) for
     Percolator's 6-program architecture (Core, Vault, InsuranceLp, BufferLp, OracleAdapter, Matcher).
  3. Three-line Layer-1 -> Layer-2 lifting (`rg_lifts_compiled`, `rg_lifts_multi_compiled`, and the
     stuttering `rg_lifts_multi_compiled_stutter`) combining `RefinesStep` / `RefinesStutterStep`
     forward simulation with `rg_n_compose` over arbitrary compiled traces.
-/
import Percolator.Verify.AbstractWorld
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractRelyGuarantee

open Percolator.Verify.AbstractWorld

/-! ## 1. Core Rely-Guarantee Definitions -/

/-- Reflexive-transitive closure of a step relation (alias for `AbstractTrace`). -/
abbrev Star {σ : Type} (R : σ → σ → Prop) : σ → σ → Prop := AbstractTrace R

/-- Relation inclusion (`R₁ ≤ R₂`): every pair in `R₁` is in `R₂`. -/
def RelLe {σ : Type} (R₁ R₂ : σ → σ → Prop) : Prop :=
  ∀ s s', R₁ s s' → R₂ s s'

/-- A Rely-Guarantee module over abstract state `σ`:
    - `step` is the module's local transition relation,
    - `rely` is the environment assumption (what other modules may do),
    - `guar` is the module's guarantee (what every valid local step establishes),
    - `inv` is the module's local invariant, preserved by both `step` and `rely`. -/
structure RGModule (σ : Type) where
  step : σ → σ → Prop
  rely : σ → σ → Prop
  guar : σ → σ → Prop
  inv : σ → Prop
  guar_sound : ∀ s s', inv s → step s s' → guar s s'
  inv_step : ∀ s s', inv s → step s s' → inv s'
  inv_rely : ∀ s s', inv s → rely s s' → inv s'

/-! ## 2. Two-Module Parallel Rely-Guarantee Composition -/

/-- Interleaved single step of two Rely-Guarantee modules `M₁` and `M₂`. -/
inductive InterleavedStep {σ : Type} (M₁ M₂ : RGModule σ) : σ → σ → Prop where
  | left {s s' : σ} : M₁.step s s' → InterleavedStep M₁ M₂ s s'
  | right {s s' : σ} : M₂.step s s' → InterleavedStep M₁ M₂ s s'

/-- Single-step Rely-Guarantee parallel composition for two compatible modules. -/
theorem rg_parallel_compose_step {σ : Type} (M₁ M₂ : RGModule σ)
    (h12 : RelLe M₁.guar M₂.rely) (h21 : RelLe M₂.guar M₁.rely)
    {s s' : σ} (hInv : M₁.inv s ∧ M₂.inv s) (hStep : InterleavedStep M₁ M₂ s s') :
    M₁.inv s' ∧ M₂.inv s' := by
  cases hStep with
  | left h1 =>
    exact ⟨M₁.inv_step s s' hInv.1 h1,
      M₂.inv_rely s s' hInv.2 (h12 s s' (M₁.guar_sound s s' hInv.1 h1))⟩
  | right h2 =>
    exact ⟨M₁.inv_rely s s' hInv.1 (h21 s s' (M₂.guar_sound s s' hInv.2 h2)),
      M₂.inv_step s s' hInv.2 h2⟩

/-- **Binary Rely-Guarantee Parallel Composition**: if `M₁.guar ≤ M₂.rely` and `M₂.guar ≤ M₁.rely`,
    then `InterleavedStep M₁ M₂` preserves `M₁.inv ∧ M₂.inv` across arbitrary finite traces. -/
theorem rg_parallel_compose {σ : Type} (M₁ M₂ : RGModule σ)
    (h12 : RelLe M₁.guar M₂.rely) (h21 : RelLe M₂.guar M₁.rely)
    {s₀ sₙ : σ} (hInv₀ : M₁.inv s₀ ∧ M₂.inv s₀)
    (hTr : Star (InterleavedStep M₁ M₂) s₀ sₙ) :
    M₁.inv sₙ ∧ M₂.inv sₙ :=
  AbstractTrace.preserves_inv (I := fun s => M₁.inv s ∧ M₂.inv s)
    (fun _ _ => rg_parallel_compose_step M₁ M₂ h12 h21) hInv₀ hTr

/-- Package two compatible `RGModule`s into a single composite `RGModule σ`. -/
def rgCompose2 {σ : Type} (M₁ M₂ : RGModule σ)
    (h12 : RelLe M₁.guar M₂.rely) (h21 : RelLe M₂.guar M₁.rely) : RGModule σ where
  step := InterleavedStep M₁ M₂
  rely := fun s s' => M₁.rely s s' ∧ M₂.rely s s'
  guar := fun s s' => M₁.guar s s' ∨ M₂.guar s s'
  inv := fun s => M₁.inv s ∧ M₂.inv s
  guar_sound := fun s s' hInv hStep => by
    cases hStep with
    | left h1 => exact Or.inl (M₁.guar_sound s s' hInv.1 h1)
    | right h2 => exact Or.inr (M₂.guar_sound s s' hInv.2 h2)
  inv_step := fun _ _ hInv hStep => rg_parallel_compose_step M₁ M₂ h12 h21 hInv hStep
  inv_rely := fun s s' hInv hRely =>
    ⟨M₁.inv_rely s s' hInv.1 hRely.1, M₂.inv_rely s s' hInv.2 hRely.2⟩

/-! ## 3. N-Program Rely-Guarantee Composition -/

/-- Interleaved single step of an indexed family of `n` Rely-Guarantee modules. -/
inductive MultiModuleStep {σ : Type} {n : Nat} (Ms : Fin n → RGModule σ) : σ → σ → Prop where
  | step (i : Fin n) {s s' : σ} : (Ms i).step s s' → MultiModuleStep Ms s s'

/-- Pairwise rely-guarantee compatibility across an `n`-module system. -/
def PairwiseCompatible {σ : Type} {n : Nat} (Ms : Fin n → RGModule σ) : Prop :=
  ∀ i j : Fin n, i ≠ j → RelLe (Ms i).guar (Ms j).rely

/-- Single-step N-program Rely-Guarantee preservation. -/
theorem rg_n_compose_step {σ : Type} {n : Nat} (Ms : Fin n → RGModule σ)
    (hCompat : PairwiseCompatible Ms)
    {s s' : σ} (hInv : ∀ i, (Ms i).inv s) (hStep : MultiModuleStep Ms s s') :
    ∀ j, (Ms j).inv s' := by
  cases hStep with
  | step i hSi =>
    intro j
    by_cases hEq : j = i
    · subst hEq
      exact (Ms j).inv_step s s' (hInv j) hSi
    · have hGi := (Ms i).guar_sound s s' (hInv i) hSi
      exact (Ms j).inv_rely s s' (hInv j) (hCompat i j (Ne.symm hEq) s s' hGi)

/-- **N-Program Rely-Guarantee Composition**: if every pair of distinct modules satisfies
    `(Ms i).guar ≤ (Ms j).rely`, then any interleaved finite trace of all `n` modules
    preserves `∀ i, (Ms i).inv s`. -/
theorem rg_n_compose {σ : Type} {n : Nat} (Ms : Fin n → RGModule σ)
    (hCompat : PairwiseCompatible Ms)
    {s₀ sₙ : σ} (hInv₀ : ∀ i, (Ms i).inv s₀)
    (hTr : Star (MultiModuleStep Ms) s₀ sₙ) :
    ∀ i, (Ms i).inv sₙ :=
  AbstractTrace.preserves_inv (I := fun s => ∀ i, (Ms i).inv s)
    (fun _ _ => rg_n_compose_step Ms hCompat) hInv₀ hTr

/-- Disjunctive guarantee relation for an `n`-module system. -/
inductive MultiGuar {σ : Type} {n : Nat} (Ms : Fin n → RGModule σ) : σ → σ → Prop where
  | guar (i : Fin n) {s s' : σ} : (Ms i).guar s s' → MultiGuar Ms s s'

/-- Package `n` pairwise-compatible `RGModule`s into a single composite `RGModule σ`. -/
def rgComposeN {σ : Type} {n : Nat} (Ms : Fin n → RGModule σ)
    (hCompat : PairwiseCompatible Ms) : RGModule σ where
  step := MultiModuleStep Ms
  rely := fun s s' => ∀ i, (Ms i).rely s s'
  guar := MultiGuar Ms
  inv := fun s => ∀ i, (Ms i).inv s
  guar_sound := fun s s' hInv hStep => by
    cases hStep with
    | step i hSi => exact .guar i ((Ms i).guar_sound s s' (hInv i) hSi)
  inv_step := fun _ _ hInv hStep => rg_n_compose_step Ms hCompat hInv hStep
  inv_rely := fun s s' hInv hRely i => (Ms i).inv_rely s s' (hInv i) (hRely i)

/-! ## 4. Layer-1 -> Layer-2 Compiled Multi-Program Trace Lifting -/

/-- Interleaved compiled concrete step relation for an `n`-program system. -/
inductive MultiCompiledStep {α : Type} {n : Nat} (Cs : Fin n → α → α → Prop) : α → α → Prop where
  | step (i : Fin n) {c c' : α} : Cs i c c' → MultiCompiledStep Cs c c'

/-- Pointwise Layer-1 forward simulation lifts automatically to `MultiCompiledStep`. -/
theorem multiCompiledStep_refines {α σ : Type} {n : Nat} {R : α → σ → Prop}
    {Cs : Fin n → α → α → Prop} {Ms : Fin n → RGModule σ}
    (hRef : ∀ i, RefinesStep R (Cs i) (Ms i).step) :
    RefinesStep R (MultiCompiledStep Cs) (MultiModuleStep Ms) := by
  intro c c' s hR hStep
  cases hStep with
  | step i hCi =>
    obtain ⟨s', hR', hAi⟩ := hRef i c c' s hR hCi
    exact ⟨s', hR', .step i hAi⟩

/-- **Compiled Multi-Program Rely-Guarantee Lift**: combines Layer-1 forward simulation
    (`RefinesStep`) with `rg_n_compose` so compiled multi-program `AccountDb` traces inherit
    the composed Layer-2 invariant in 3 lines. -/
theorem rg_lifts_compiled {α σ : Type} {n : Nat} {R : α → σ → Prop}
    {CStep : α → α → Prop} (Ms : Fin n → RGModule σ)
    (hSim : RefinesStep R CStep (MultiModuleStep Ms))
    (hCompat : PairwiseCompatible Ms)
    {c₀ cₙ : α} {s₀ : σ} (hR₀ : R c₀ s₀) (hInv₀ : ∀ i, (Ms i).inv s₀)
    (hTr : Star CStep c₀ cₙ) :
    ∃ sₙ, R cₙ sₙ ∧ ∀ i, (Ms i).inv sₙ := by
  obtain ⟨sₙ, hRₙ, hATr⟩ := sim_lifts_trace hSim hR₀ hTr
  exact ⟨sₙ, hRₙ, rg_n_compose Ms hCompat hInv₀ hATr⟩

/-- Pointwise-refinement corollary of `rg_lifts_compiled` for `MultiCompiledStep`. -/
theorem rg_lifts_multi_compiled {α σ : Type} {n : Nat} {R : α → σ → Prop}
    {Cs : Fin n → α → α → Prop} (Ms : Fin n → RGModule σ)
    (hRef : ∀ i, RefinesStep R (Cs i) (Ms i).step)
    (hCompat : PairwiseCompatible Ms)
    {c₀ cₙ : α} {s₀ : σ} (hR₀ : R c₀ s₀) (hInv₀ : ∀ i, (Ms i).inv s₀)
    (hTr : Star (MultiCompiledStep Cs) c₀ cₙ) :
    ∃ sₙ, R cₙ sₙ ∧ ∀ i, (Ms i).inv sₙ :=
  rg_lifts_compiled Ms (multiCompiledStep_refines hRef) hCompat hR₀ hInv₀ hTr

/-- Stuttering form of `rg_lifts_multi_compiled`: each compiled step of program `i` either leaves the
    abstract state unchanged or refines one `(Ms i).step`. -/
theorem rg_lifts_multi_compiled_stutter {α σ : Type} {n : Nat} {R : α → σ → Prop}
    {Cs : Fin n → α → α → Prop} (Ms : Fin n → RGModule σ)
    (hRef : ∀ i, RefinesStutterStep R (Cs i) (Ms i).step)
    (hCompat : PairwiseCompatible Ms)
    {c₀ cₙ : α} {s₀ : σ} (hR₀ : R c₀ s₀) (hInv₀ : ∀ i, (Ms i).inv s₀)
    (hTr : Star (MultiCompiledStep Cs) c₀ cₙ) :
    ∃ sₙ, R cₙ sₙ ∧ ∀ i, (Ms i).inv sₙ :=
  sim_lifts_inv_stutter (AStep := MultiModuleStep Ms)
    (fun c c' s hR ⟨i, hCi⟩ => (hRef i c c' s hR hCi).imp fun _ h => ⟨h.1, h.2.imp id (.step i)⟩)
    (fun _ _ => rg_n_compose_step Ms hCompat) hR₀ hInv₀ hTr

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRelyGuarantee."

end Percolator.Verify.AbstractRelyGuarantee
