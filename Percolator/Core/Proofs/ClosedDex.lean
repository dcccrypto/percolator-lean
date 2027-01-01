import Percolator.Core.Audit.ClosedDex
import Percolator.Core.Proofs.GrowthRows

/-! # A closed DEX: the proofs of `Audit/ClosedDex.lean`

Op 5 is the only row that makes a portfolio (`Growth.noNewOpSteps`), and `Cranks.init_works` says when it succeeds. The
sentences about a history go through it step by step. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.ClosedDex

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions Percolator.Core.Audit.ClosedDex
open Percolator.Core.Proofs.Never

/-! ### One step -/

/-- The other programs, the clock and the removal of empty accounts make no portfolio. -/
private theorem quiet_noNew {pid dex p : Pubkey} {c c' : Chain} (quiet : Quiet pid c c')
    (is : PortfolioOf c' pid dex p) : PortfolioOf c pid dex p := by
  have owner := quiet.records dex p (.inr (.inl is))
  have data := quiet.data p (owner ▸ is.1) is.1
  unfold PortfolioOf portfolioAt at is ⊢
  rwa [data, owner] at is

open Percolator.Core.Audit.Cranks in
/-- Op 5 makes one portfolio. -/
private theorem opened {dep : Deployment} {c c' : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {data : ByteArray}
    {calls : List CpiCall} (reached : Reached Percolator.Core.program dep c)
    (byte : byteArrayRead data 0 = IxOp.initPortfolio) (step : EntryStep dep c (.ours metas sg data calls) c')
    {dex p : Pubkey} (new : ¬ PortfolioOf c dep.progId dex p) (is : PortfolioOf c' dep.progId dex p)
    (lives : (c'.acctOrEmpty p).lamports ≠ 0) :
    p ∈ metas.map (·.key) ∧ (Closed c dex → dex ∈ sg) := by
  refine of_handler_calls Percolator.Core.itself
    (Q := fun a b => ¬ PortfolioOf a dep.progId dex p → PortfolioOf b dep.progId dex p →
      (b.acctOrEmpty p).lamports ≠ 0 → p ∈ metas.map (·.key) ∧ (Closed a dex → dex ∈ sg))
    reached byte step (fun d ok pid _ entry new is lives => ?_) new is lives
  obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
  have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
  let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have allowed := (Audit.Cranks.init_works call).mp done
  obtain ⟨now, -, -, -, only⟩ := Audit.Cranks.init_effect call done
  cases entry
  have eq : d.committed.acctOrEmpty p = d.after.acctOrEmpty p := (d.after_acct ok (.inl lives)).symm
  by_cases one : p = call.pfl.key
  · subst one
    have at_ : call.pfl.key ∈ d.metas.map (·.key) := by
      have second : 1 < d.metas.length := by
        rw [count]
        decide
      exact List.mem_map.mpr ⟨d.metas[1], List.getElem_mem second, rfl⟩
    have home : dex = call.dex.key := by
      have named : (Rec.Portfolio.readBytes (d.committed.acctOrEmpty call.pfl.key).data).dex = dex := is.2.2.2
      rw [eq] at named
      change call.pfl.after.dex = dex at named
      rw [now] at named
      exact named.symm
    refine ⟨at_, fun closed => ?_⟩
    subst home
    exact allowed.2.2.2.2.2.2.2.2.2.2.2.resolve_left closed
  · have same : d.after.acctOrEmpty p = d.c.acctOrEmpty p :=
      call.after_of_onlyChanges done only fun m => one (List.mem_singleton.mp m)
    refine absurd ?_ new
    unfold PortfolioOf portfolioAt at is ⊢
    rwa [← same, ← eq]

/-- **What a new portfolio says of the step that made it.** -/
theorem newcomer {dep : Deployment} {c c' : Chain} {e : TxEntry} {dex p : Pubkey}
    (reached : Reached Percolator.Core.program dep c) (one : EntryStep dep c e c')
    (new : ¬ PortfolioOf c dep.progId dex p) (is : PortfolioOf c' dep.progId dex p) :
    ∃ metas sg data calls, e = .ours metas sg data calls ∧ byteArrayRead data 0 = IxOp.initPortfolio ∧
      p ∈ metas.map (·.key) ∧ (Closed c dex → dex ∈ sg) := by
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  cases e with
  | other prog => exact absurd (quiet_noNew (quiet_other ours one) is) new
  | ours metas sg data calls =>
    obtain ⟨numbered, sane⟩ := reached_sane opsStep reached
    have entry : dep.entrypoint = Percolator.Core.program := reached.1
    obtain ⟨bounds, ran⟩ := one.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    by_cases five : byteArrayRead data 0 = IxOp.initPortfolio
    · have after := (opsStep dep c c' metas sg data calls reached numbered sane one).2
      have lives : (c'.acctOrEmpty p).lamports ≠ 0 := (after dex).2.2.2 p (.inr (.inr is))
      exact ⟨metas, sg, data, calls, rfl, five, opened reached five one new is lives⟩
    · exact absurd (Growth.noNewOpSteps _ listed five dep c c' metas sg data calls reached numbered sane rfl one
        dex p is) new

theorem onlyItsKeyLetsIn : OnlyItsKeyLetsIn := by
  intro dep dex p c c' e next new is
  obtain ⟨metas, sg, data, calls, same, five, there, signed⟩ := newcomer next.1 next.2.2 new is
  exact ⟨⟨metas, sg, data, calls, same, five⟩, fun closed =>
    ⟨metas, sg, data, calls, same, five, there, signed closed⟩⟩

theorem closedForGood : ClosedForGood := by
  intro dep dex c c' e next
  obtain ⟨is, -, same, -⟩ := rulesStay.2.1 dep dex c c' e next
  refine ⟨is, ?_⟩
  unfold Closed
  rw [same]

/-! ### A history -/

theorem everybodyWasLetIn : EverybodyWasLetIn := by
  intro dep dex p first c history entry other fresh path closed is
  have start : Reached Percolator.Core.program dep first := ⟨entry, other, first, [], fresh, .nil _⟩
  refine (along opsStep (Inv := fun x => ∀ q, Closed x dex → PortfolioOf x dep.progId dex q →
    ∃ e ∈ history, LetIn dex q e) path start (reached_numbered opsStep start)
    (fun q _ is => absurd is.1 (fresh.unowned q)) ?_).2 p closed is
  intro a b reached numbered step what before q closed is
  have live : LiveDex a dep.progId dex := (step.portfolios dex q is).elim (numbered.portfolios dex q) id
  have was : Closed a dex := by
    unfold Closed at closed ⊢
    rwa [step.keys dex live] at closed
  by_cases old : PortfolioOf a dep.progId dex q
  · exact before q was old
  rcases what with quiet | ⟨metas, sg, data, calls, inside, one⟩
  · exact absurd (quiet_noNew quiet is) old
  · obtain ⟨_, _, _, _, same, five, there, signed⟩ := newcomer reached one old is
    exact ⟨_, inside, _, _, _, _, same, five, there, signed was⟩

theorem everyPositionIsOfSomebodyLetIn : EveryPositionIsOfSomebodyLetIn := by
  intro dep dex first c history entry other fresh path closed
  have reached : Reached Percolator.Core.program dep c := ⟨entry, other, first, history, fresh, path⟩
  obtain ⟨⟨ps, once, are, -, counted⟩, -⟩ := countsAreExact dep c dex reached
  exact ⟨ps, once, fun p mem => ⟨are p mem,
    everybodyWasLetIn dep dex p first c history entry other fresh path closed (are p mem)⟩, counted⟩

/-! ### An example -/

open Percolator.Core.Audit.Cranks

/-- The DEX of `newCall` with byte 7 set. -/
def closedAccount : ChainAcct :=
  ⟨key 21, key 1, 7, ⟨⟨(List.range Rec.Dex.size.toNat).map fun i =>
    ([(0, 0x50), (1, 0x44), (2, 0x45), (3, 0x58), (7, 1)].lookup i).getD 0⟩⟩, false⟩

def closedChain : Chain where
  slot := 77
  accts := fun k => [closedAccount, blankAccount].find? (·.key == k)
  keysConsistent := fun k a found => beq_iff_eq.mp (by have := List.find?_some found; exact this)

/-- `newCall` in the closed DEX, signed by `sg`. -/
def closedCall (sg : List Pubkey) (fits : AgaveTxBounds closedChain newCall.metas sg newCall.ix) : NewPfl :=
  { newCall with c := closedChain, sg, fits }

private theorem fits_with : AgaveTxBounds closedChain newCall.metas [key 21, key 22, key 23] newCall.ix := by
  unfold AgaveTxBounds
  decide +kernel

private theorem fits_without : AgaveTxBounds closedChain newCall.metas [key 22, key 23] newCall.ix := by
  unfold AgaveTxBounds
  decide +kernel

theorem bothWays : BothWays := by
  refine ⟨closedCall _ fits_with, closedCall _ fits_without, by decide +kernel, (init_works _).mpr ?_,
    fun ok => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · unfold NewPfl.Allowed Attempt.Distinct IsRecord
    repeat' apply And.intro
    all_goals first
      | decide +kernel
      | exact rfl
      | exact List.mem_cons_self
      | exact List.mem_cons_of_mem _ List.mem_cons_self
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      | exact .inr List.mem_cons_self
  · have allowed := (init_works _).mp ok
    rcases allowed.2.2.2.2.2.2.2.2.2.2.2 with open_ | signed
    · exact absurd open_ (by decide +kernel)
    · have inside : key 21 ∈ [key 22, key 23] := signed
      exact absurd inside (by decide +kernel)

end Percolator.Core.Proofs.ClosedDex
