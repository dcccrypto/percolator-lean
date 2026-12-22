/-
  Percolator.Verify.AbstractWorld
  Two-Tier Data Abstraction & Forward Simulation foundation (`Compiled ⊑ AbstractSpec`).

  Layer 1 maps concrete `AccountDb` states to typed `AbstractWorld` states via `AbsRel`,
  reusing exact `Percolator.Layout` structs (`Dex`, `Market`, `PortfolioHeader`, `Leg`)
  with zero schema duplication.
  Layer 2 proves protocol invariants purely over `AbstractTrace` and lifts them to
  arbitrary compiled `AccountDb` traces in one line via `sim_lifts_inv`.
-/
import Percolator.Layout
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractWorld

open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.TypedChainComposition

/-! ## 1. Typed Abstract Protocol State -/

/-- Typed portfolio state: header plus 8 fixed leg slots (exact `Layout` structs). -/
structure PortfolioState where
  hdr  : PortfolioHeader
  legs : Fin 8 → Leg

/-- Typed functional protocol world abstracted from an `AccountDb`. -/
structure AbstractWorld where
  slot        : Nat
  dex         : Pubkey → Option Dex
  markets     : Pubkey → Option Market
  portfolios  : Pubkey → Option PortfolioState
  splBalances : Pubkey → Option Nat

/-- Pointwise functional map update on `Pubkey → Option α`. -/
def mapUpdate {α : Type} (f : Pubkey → Option α) (k : Pubkey) (v : α) : Pubkey → Option α :=
  fun x => if x = k then some v else f x

@[simp] theorem mapUpdate_self {α : Type} (f : Pubkey → Option α) (k : Pubkey) (v : α) :
    mapUpdate f k v k = some v := by
  simp [mapUpdate]

theorem mapUpdate_ne {α : Type} (f : Pubkey → Option α) {k x : Pubkey} (v : α) (hne : x ≠ k) :
    mapUpdate f k v x = f x := by
  simp [mapUpdate, hne]

/-! ## 2. Abstraction Relation `AbsRel` -/

/-- Abstraction relation tying a concrete `AccountDb` to a typed `AbstractWorld` via
    the real byte-layout readers (`dexOf`, `mktOf`, `pflOf`, `legOf`, `splAmount`). -/
structure AbsRel (progId : Pubkey) (c : AccountDb) (w : AbstractWorld) : Prop where
  slotEq : w.slot = c.slot.toNat
  dexRel : ∀ k d, w.dex k = some d ↔
    ∃ a, c.accts k = some a ∧ IsDexAcct progId a ∧ dexOf a = d
  mktRel : ∀ k m, w.markets k = some m ↔
    ∃ a, c.accts k = some a ∧ IsMktAcct progId a ∧ mktOf a = m
  pflRel : ∀ k p, w.portfolios k = some p ↔
    ∃ a, c.accts k = some a ∧ IsPflAcct progId a ∧ pflOf a = p.hdr ∧
      ∀ j : Fin 8, legOf a j.val = p.legs j
  splRel : ∀ k bal, w.splBalances k = some bal ↔
    ∃ a, c.accts k = some a ∧ a.isInitSplTokenV1 ∧ a.splAmount.toNat = bal

private theorem option_eq_of_some_iff {α : Type} {o₁ o₂ : Option α}
    (h : ∀ v, o₁ = some v ↔ o₂ = some v) : o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some v => exact nomatch (h v).mpr rfl
  | some v =>
    exact ((h v).mp rfl).symm

/-- `AbsRel` is functional: a concrete `AccountDb` determines its `AbstractWorld` uniquely. -/
theorem AbsRel.unique {progId : Pubkey} {c : AccountDb} {w₁ w₂ : AbstractWorld}
    (h₁ : AbsRel progId c w₁) (h₂ : AbsRel progId c w₂) : w₁ = w₂ := by
  cases w₁
  cases w₂
  congr 1
  · exact h₁.slotEq.trans h₂.slotEq.symm
  · funext k
    exact option_eq_of_some_iff fun d => (h₁.dexRel k d).trans (h₂.dexRel k d).symm
  · funext k
    exact option_eq_of_some_iff fun m => (h₁.mktRel k m).trans (h₂.mktRel k m).symm
  · funext k
    exact option_eq_of_some_iff fun p => (h₁.pflRel k p).trans (h₂.pflRel k p).symm
  · funext k
    exact option_eq_of_some_iff fun b => (h₁.splRel k b).trans (h₂.splRel k b).symm

private def acctProj {α : Type} (c : AccountDb) (ok : ChainAcct → Bool) (rd : ChainAcct → α)
    (k : Pubkey) : Option α :=
  match c.accts k with
  | some a => if ok a then some (rd a) else none
  | none => none

private theorem acctProj_iff {α : Type} {c : AccountDb} {ok : ChainAcct → Bool}
    {P : ChainAcct → Prop} {rd : ChainAcct → α}
    (hOk : ∀ a, ok a = true ↔ P a) (k : Pubkey) (v : α) :
    acctProj c ok rd k = some v ↔ ∃ a, c.accts k = some a ∧ P a ∧ rd a = v := by
  unfold acctProj
  cases hLk : c.accts k with
  | none => simp
  | some a =>
    by_cases hT : ok a = true
    · simp only [hT, ↓reduceIte, Option.some.injEq, exists_eq_left']
      exact ⟨fun h => ⟨(hOk a).mp hT, h⟩, fun ⟨_, h⟩ => h⟩
    · simp only [Bool.eq_false_iff.mpr hT, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨a', ha', hP, _⟩
      cases Option.some.inj ha'
      exact hT ((hOk a).mpr hP)

/-- Canonical projection from a concrete `AccountDb` to its typed `AbstractWorld`. -/
def abstractOf (progId : Pubkey) (c : AccountDb) : AbstractWorld where
  slot := c.slot.toNat
  dex := acctProj c
    (fun a => a.owner == progId && a.data.size == Dex.size.toNat && (dexOf a).magic == MAGIC_DEX) dexOf
  markets := acctProj c
    (fun a => a.owner == progId && a.data.size == Market.size.toNat && (mktOf a).magic == MAGIC_MARKET) mktOf
  portfolios := acctProj c
    (fun a => a.owner == progId && a.data.size == portfolioLayout.totalSize.toNat &&
      (pflOf a).magic == MAGIC_PORTFOLIO)
    (fun a => ⟨pflOf a, fun j => legOf a j.val⟩)
  splBalances := acctProj c
    (fun a => a.owner == splTokenProgId && a.data.size == 165 && a.splState == 1)
    (fun a => a.splAmount.toNat)

/-- `AbsRel` is total: every concrete `AccountDb` relates to its canonical `abstractOf`. -/
theorem absRel_abstractOf (progId : Pubkey) (c : AccountDb) :
    AbsRel progId c (abstractOf progId c) where
  slotEq := rfl
  dexRel := acctProj_iff (fun a => by simp [IsDexAcct, Bool.and_eq_true, and_assoc])
  mktRel := acctProj_iff (fun a => by simp [IsMktAcct, Bool.and_eq_true, and_assoc])
  pflRel := fun k p => by
    rw [show (abstractOf progId c).portfolios k =
      acctProj c (fun a => a.owner == progId && a.data.size == portfolioLayout.totalSize.toNat &&
        (pflOf a).magic == MAGIC_PORTFOLIO) (fun a => ⟨pflOf a, fun j => legOf a j.val⟩) k from rfl]
    rw [acctProj_iff (P := IsPflAcct progId) (fun a => by simp [IsPflAcct, Bool.and_eq_true, and_assoc])]
    cases p
    simp [PortfolioState.mk.injEq, funext_iff]
  splRel := acctProj_iff (fun a => by simp [ChainAcct.isInitSplTokenV1, Bool.and_eq_true, and_assoc])

/-- `AbsRel` totality corollary. -/
theorem AbsRel.total (progId : Pubkey) (c : AccountDb) : ∃ w, AbsRel progId c w :=
  ⟨abstractOf progId c, absRel_abstractOf progId c⟩

/-! ## 3. Size-Disjointness & Frame Helpers for `AbsRel` Preservation -/

theorem dex_size_val : Dex.size.toNat = 136 := by decide
theorem mkt_size_val : Market.size.toNat = 464 := by decide
theorem pfl_size_val : portfolioLayout.totalSize.toNat = 976 := by decide

/-- Generic updated-account helper: at key `k` where `c'.accts k = some a'` satisfies `P a'`
    and reads `v'`, `some v' = some v ↔ ∃ a, c'.accts k = some a ∧ P a ∧ rd a = v`. -/
theorem acct_updated_at {α : Type} {P : ChainAcct → Prop} {rd : ChainAcct → α}
    {c' : AccountDb} {k : Pubkey} {a' : ChainAcct} {v' : α}
    (ha' : c'.accts k = some a') (hIs : P a') (hEq : rd a' = v') (v : α) :
    some v' = some v ↔ ∃ a, c'.accts k = some a ∧ P a ∧ rd a = v := by
  constructor
  · intro h
    cases h
    exact ⟨a', ha', hIs, hEq⟩
  · rintro ⟨a, ha, -, hR⟩
    have hEqA : a = a' := Option.some.inj (ha.symm.trans ha')
    subst hEqA
    exact congrArg some (hEq.symm.trans hR)

/-- Generic size-exclusion helper: if both `a` and `a'` at key `k` fail `P`, then the
    existence of a `P`-satisfying account at `k` is preserved (`False ↔ False`). -/
theorem acct_disjoint_at {P : ChainAcct → Prop} {c c' : AccountDb} {k : Pubkey} {a a' : ChainAcct}
    (ha : c.accts k = some a) (ha' : c'.accts k = some a') (hN : ¬ P a) (hN' : ¬ P a') :
    (∃ x, c.accts k = some x ∧ P x) ↔ (∃ x, c'.accts k = some x ∧ P x) := by
  constructor
  · rintro ⟨x, hx, hP⟩
    have hEq := Option.some.inj (hx.symm.trans ha)
    subst hEq
    exact absurd hP hN
  · rintro ⟨x, hx, hP⟩
    have hEq := Option.some.inj (hx.symm.trans ha')
    subst hEq
    exact absurd hP hN'

/-- Generic account-predicate frame helper: if `P` depends only on `(owner, data)` and
    forbids empty (`data.size = 0`) accounts, then unchanged owner/data preserves `∃ a, P a`. -/
theorem acct_prop_unchanged {P : ChainAcct → Prop} {c c' : AccountDb} {k : Pubkey}
    (hCong : ∀ a a', a'.owner = a.owner → a'.data = a.data → (P a ↔ P a'))
    (hNonEmpty : ∀ a, P a → a.data.size ≠ 0)
    (hPres : ∀ a, c.accts k = some a →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hNone : c.accts k = none → ∀ a', c'.accts k = some a' → a'.data.size = 0) :
    (∃ a, c.accts k = some a ∧ P a) ↔ (∃ a', c'.accts k = some a' ∧ P a') := by
  constructor
  · rintro ⟨a, ha, hP⟩
    obtain ⟨a', ha', hOwn, hDat⟩ := hPres a ha
    exact ⟨a', ha', (hCong a a' hOwn hDat).mp hP⟩
  · rintro ⟨a', ha', hP'⟩
    cases hLk : c.accts k with
    | none => exact absurd (hNone hLk a' ha') (hNonEmpty a' hP')
    | some a =>
      obtain ⟨a'', ha'', hOwn, hDat⟩ := hPres a hLk
      have hEqA : a'' = a' := Option.some.inj (ha''.symm.trans ha')
      subst hEqA
      exact ⟨a, rfl, (hCong a a'' hOwn hDat).mpr hP'⟩

theorem dex_unchanged_at {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld} {k : Pubkey}
    (hR : AbsRel progId c w)
    (hPres : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hNone : c.accts k = none → ∀ a', c'.accts k = some a' → a'.data.size = 0) (d : Dex) :
    w.dex k = some d ↔ ∃ a', c'.accts k = some a' ∧ IsDexAcct progId a' ∧ dexOf a' = d :=
  (hR.dexRel k d).trans <| acct_prop_unchanged (fun a a' hO hD => by simp only [IsDexAcct, dexOf, hO, hD])
    (fun a h => (dex_size_val ▸ h.1.2.1).symm ▸ by decide) hPres hNone

theorem mkt_unchanged_at {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld} {k : Pubkey}
    (hR : AbsRel progId c w)
    (hPres : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hNone : c.accts k = none → ∀ a', c'.accts k = some a' → a'.data.size = 0) (m : Market) :
    w.markets k = some m ↔ ∃ a', c'.accts k = some a' ∧ IsMktAcct progId a' ∧ mktOf a' = m :=
  (hR.mktRel k m).trans <| acct_prop_unchanged (fun a a' hO hD => by simp only [IsMktAcct, mktOf, hO, hD])
    (fun a h => (mkt_size_val ▸ h.1.2.1).symm ▸ by decide) hPres hNone

theorem pfl_unchanged_at {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld} {k : Pubkey}
    (hR : AbsRel progId c w)
    (hPres : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hNone : c.accts k = none → ∀ a', c'.accts k = some a' → a'.data.size = 0) (p : PortfolioState) :
    w.portfolios k = some p ↔
      ∃ a', c'.accts k = some a' ∧ IsPflAcct progId a' ∧ pflOf a' = p.hdr ∧
        ∀ j : Fin 8, legOf a' j.val = p.legs j :=
  (hR.pflRel k p).trans <| acct_prop_unchanged (fun a a' hO hD => by simp only [IsPflAcct, pflOf, legOf, hO, hD])
    (fun a h => (pfl_size_val ▸ h.1.2.1).symm ▸ by decide) hPres hNone

theorem spl_unchanged_at {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld} {k : Pubkey}
    (hR : AbsRel progId c w)
    (hPres : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hNone : c.accts k = none → ∀ a', c'.accts k = some a' → a'.data.size = 0) (bal : Nat) :
    w.splBalances k = some bal ↔
      ∃ a', c'.accts k = some a' ∧ a'.isInitSplTokenV1 ∧ a'.splAmount.toNat = bal :=
  (hR.splRel k bal).trans <| acct_prop_unchanged
    (fun a a' hO hD => by simp only [ChainAcct.isInitSplTokenV1, ChainAcct.splState, ChainAcct.splAmount, hO, hD])
    (fun a h => h.1.2.1.symm ▸ by decide) hPres hNone

/-! ## 4. Generic Two-Tier Forward Simulation -/

/-- Forward simulation: every concrete step `CStep c c'` refines an abstract step `AStep w w'`
    preserving the abstraction relation `R`. -/
def RefinesStep {α β : Type} (R : α → β → Prop)
    (CStep : α → α → Prop) (AStep : β → β → Prop) : Prop :=
  ∀ c c' w, R c w → CStep c c' → ∃ w', R c' w' ∧ AStep w w'

/-- Reflexive-transitive closure of a step relation (used for concrete and abstract traces). -/
inductive AbstractTrace {β : Type} (AStep : β → β → Prop) : β → β → Prop where
  | refl (w : β) : AbstractTrace AStep w w
  | step {w₁ w₂ w₃ : β} : AbstractTrace AStep w₁ w₂ → AStep w₂ w₃ → AbstractTrace AStep w₁ w₃

/-- Every invariant preserved by single abstract steps holds across arbitrary `AbstractTrace`s. -/
theorem AbstractTrace.preserves_inv {β : Type} {AStep : β → β → Prop} {I : β → Prop}
    (hPres : ∀ w w', I w → AStep w w' → I w') {w₀ wₙ : β}
    (hI₀ : I w₀) (hTr : AbstractTrace AStep w₀ wₙ) : I wₙ := by
  induction hTr with
  | refl => exact hI₀
  | step _ hStep ih => exact hPres _ _ ih hStep

/-- Forward simulation lifts any concrete trace to a matching abstract trace. -/
theorem sim_lifts_trace {α β : Type} {R : α → β → Prop}
    {CStep : α → α → Prop} {AStep : β → β → Prop}
    (hSim : RefinesStep R CStep AStep) {c₀ cₙ : α} {w₀ : β}
    (hR₀ : R c₀ w₀) (hTr : AbstractTrace CStep c₀ cₙ) :
    ∃ wₙ, R cₙ wₙ ∧ AbstractTrace AStep w₀ wₙ := by
  induction hTr with
  | refl => exact ⟨w₀, hR₀, .refl w₀⟩
  | step _ hStep ih =>
    obtain ⟨w₂, hR₂, hATr⟩ := ih
    obtain ⟨w₃, hR₃, hAStep⟩ := hSim _ _ _ hR₂ hStep
    exact ⟨w₃, hR₃, .step hATr hAStep⟩

/-- One-line invariant lifting from Layer 2 (`AbstractTrace`) to compiled concrete traces. -/
theorem sim_lifts_inv {α β : Type} {R : α → β → Prop}
    {CStep : α → α → Prop} {AStep : β → β → Prop} {I : β → Prop}
    (hSim : RefinesStep R CStep AStep)
    (hPres : ∀ w w', I w → AStep w w' → I w')
    {c₀ cₙ : α} {w₀ : β} (hR₀ : R c₀ w₀) (hI₀ : I w₀)
    (hTr : AbstractTrace CStep c₀ cₙ) :
    ∃ wₙ, R cₙ wₙ ∧ I wₙ := by
  obtain ⟨wₙ, hRₙ, hATr⟩ := sim_lifts_trace hSim hR₀ hTr
  exact ⟨wₙ, hRₙ, hATr.preserves_inv hPres hI₀⟩

/-- Stuttering closure of a step relation: either the state is unchanged or `Step` fires. -/
def Stutter {α : Type} (Step : α → α → Prop) (s s' : α) : Prop := s' = s ∨ Step s s'

/-- Stuttering forward simulation: a concrete step may leave the abstract state unchanged. -/
abbrev RefinesStutterStep {α β : Type} (R : α → β → Prop)
    (CStep : α → α → Prop) (AStep : β → β → Prop) : Prop := RefinesStep R CStep (Stutter AStep)

/-- `sim_lifts_inv` under stuttering refinement: `hPres` is still only about strict `AStep`s. -/
theorem sim_lifts_inv_stutter {α β : Type} {R : α → β → Prop}
    {CStep : α → α → Prop} {AStep : β → β → Prop} {I : β → Prop}
    (hSim : RefinesStutterStep R CStep AStep)
    (hPres : ∀ w w', I w → AStep w w' → I w')
    {c₀ cₙ : α} {w₀ : β} (hR₀ : R c₀ w₀) (hI₀ : I w₀)
    (hTr : AbstractTrace CStep c₀ cₙ) :
    ∃ wₙ, R cₙ wₙ ∧ I wₙ :=
  sim_lifts_inv hSim (fun w w' hI h => h.elim (fun hEq => hEq ▸ hI) (hPres w w' hI)) hR₀ hI₀ hTr

/-- One-line relational / trace-property lifting from Layer 2 to compiled concrete traces. -/
theorem sim_lifts_rel {α β : Type} {R : α → β → Prop}
    {CStep : α → α → Prop} {AStep : β → β → Prop} {P : β → β → Prop}
    (hSim : RefinesStep R CStep AStep)
    (hP : ∀ w₀ wₙ, AbstractTrace AStep w₀ wₙ → P w₀ wₙ)
    {c₀ cₙ : α} {w₀ : β} (hR₀ : R c₀ w₀) (hTr : AbstractTrace CStep c₀ cₙ) :
    ∃ wₙ, R cₙ wₙ ∧ P w₀ wₙ := by
  obtain ⟨wₙ, hRₙ, hATr⟩ := sim_lifts_trace hSim hR₀ hTr
  exact ⟨wₙ, hRₙ, hP w₀ wₙ hATr⟩

end Percolator.Verify.AbstractWorld

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWorld."
