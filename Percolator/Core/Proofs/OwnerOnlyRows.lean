import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.OwnerOnlyStep
import Percolator.Core.Proofs.HistorySentences

/-! # `OwnerOnlyOpStep` for every row of the table, and sentence 3 of the never page -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.OwnerOnly

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions

/-- A portfolio is not an account of another size. -/
private theorem not_sized {c : Chain} {pid dex p k : Pubkey} {P : Prop} (is : PortfolioOf c pid dex p) (same : p = k)
    {n : Nat} (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Portfolio.accountSize.toNat) : P :=
  absurd ((same ▸ size).symm.trans is.2.1) other

/-- Nor one without the portfolio's marker. -/
private theorem not_blank {c : Chain} {pid dex p k : Pubkey} {P : Prop} (is : PortfolioOf c pid dex p) (same : p = k)
    (zero : byteArrayReadU32 (c.acctOrEmpty k).data 0 = 0) : P :=
  absurd ((same ▸ zero).symm.trans is.2.2.1) (by decide)

/-- More free money, and nothing else. -/
private theorem gains {pid dex p : Pubkey} {c c' : Chain} {amount : UInt64} {mark : UInt32}
    (was : PortfolioOf c pid dex p) (is : PortfolioOf c' pid dex p)
    (now : portfolioAt c' p = { portfolioAt c p with
      capital := (portfolioAt c p).capital + amount, bankrupt := mark })
    (fits : (portfolioAt c p).capital.toNat + amount.toNat < 2 ^ 64) : Mine pid dex p c c' := by
  refine ⟨is, ?_, .inr ?_⟩
  · unfold Sums OnlySums
    rw [now]
  · rw [owed_portfolio was, owed_portfolio is, now]
    dsimp only
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
    omega

/-! ### Rows that touch no portfolio -/

theorem initDex : OwnerOnlyOpStep IxOp.initDex :=
  of_handler Percolator.Core.itself fun d ok dex p _ is _ => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    rcases Proofs.InitDex.untouched call ok p with same | ⟨before, -⟩
    · exact .committed ok (.same is (congrArg (·.data) same) (congrArg (·.owner) same))
    · exact absurd is.2.1 before.not_record.2

open Percolator.Core.Audit.CreateMarket in
theorem createMarket : OwnerOnlyOpStep IxOp.createMarket :=
  of_handler Percolator.Core.itself fun d ok dex p _ is _ => by
    let call : Audit.CreateMarket.Call :=
      { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := (Proofs.CreateMarket.works call).mp ok
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call ok
    refine .of_keys is [call.dex.key, call.market.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same
    · exact not_sized is same isDex.2.2.1 (by decide)
    · exact not_blank is same unused.2.2.2

open Percolator.Core.Audit.Cranks in
theorem price : OwnerOnlyOpStep IxOp.updateOracle :=
  of_handler Percolator.Core.itself fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    obtain ⟨_, -, -, -, -, only⟩ := price_written call ok
    exact .of_keys is [call.mkt.key] only fun m =>
      not_sized is (List.mem_singleton.mp m) (price_checks call ok).2.2.2.2.2.1.2.2.1 (by decide)

open Percolator.Core.Audit.Cranks in
theorem windDown : OwnerOnlyOpStep IxOp.startWindDown :=
  of_handler Percolator.Core.itself fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    obtain ⟨-, account, after, only⟩ := windDown_effect call ok
    exact .of_keys is [call.mkt.key] only fun m =>
      not_sized is (List.mem_singleton.mp m) (account.2.2.symm.trans after.2.2.1) (by decide)

open Percolator.Core.Audit.Resolve in
theorem resolve : OwnerOnlyOpStep IxOp.resolveMarket :=
  of_handler Percolator.Core.itself fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    obtain ⟨-, -, -, only⟩ := resolve_effect call ok
    exact .of_keys is [call.mkt.key] only fun m =>
      not_sized is (List.mem_singleton.mp m) (resolve_onlyIf call ok).2.2.2.1.2.2.1 (by decide)

open Percolator.Core.Audit.Cranks in
theorem newPfl : OwnerOnlyOpStep IxOp.initPortfolio :=
  of_handler Percolator.Core.itself fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    obtain ⟨-, -, -, -, -, -, -, -, -, -, unused, -⟩ := (init_works call).mp ok
    obtain ⟨-, -, -, -, only⟩ := init_effect call ok
    exact .of_keys is [call.pfl.key] only fun m => not_blank is (List.mem_singleton.mp m) unused

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket : OwnerOnlyOpStep IxOp.closeMarket :=
  of_handler Percolator.Core.itself fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have old := (market_onlyIf call ok).2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := market_closed call ok
    refine .of_keys is [call.mkt.key, call.dest.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same
    · exact not_sized is same old.2.2.1 (by decide)
    · subst same
      exact .committed ok (.same is (congrArg (·.data) paid) (congrArg (·.owner) paid))

theorem potPayout (pot : Audit.PotPayout.Pot) :
    OwnerOnlyOpStep pot.op :=
  of_handler Percolator.Core.itself fun d ok dex p _ is _ => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have market := Audit.PotPayout.onlyIf.1 pot call ok
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call ok
    have moves := Audit.PotPayout.tokensArrive pot call ok
    refine .of_keys is [call.mkt.key, call.dest.key, call.vault.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same | same
    · exact not_sized is same market.2.2.2.2.2.2.2.1.2.2.1 (by decide)
    · exact not_sized is same moves.destination.2.1 (by decide)
    · exact not_sized is same moves.source.2.1 (by decide)

/-! ### Rows that the owner signs -/

theorem withdraw : OwnerOnlyOpStep IxOp.withdrawCollateral :=
  of_handler Percolator.Core.itself fun d ok dex p _ is unsigned => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have q := Proofs.Withdraw.did (d := call) ok
    refine .of_keys is [call.pfl.key, call.dest.key, call.vault.key] q.only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same | same
    · subst same
      have named : (portfolioAt d.c call.pfl.key).owner = call.owner.key := q.linked.ownerIs
      exact absurd (named ▸ q.signed) unsigned
    · exact not_sized is same q.paid.destination.2.1 (by decide)
    · exact not_sized is same q.paid.source.2.1 (by decide)

open Percolator.Core.Audit.OwnerOps in
/-- Only this names a matcher. -/
theorem matcher : OwnerOnlyOpStep IxOp.setPortfolioMatcher :=
  of_handler Percolator.Core.itself fun d ok dex p _ is unsigned => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    obtain ⟨-, -, -, -, signed, -, owner⟩ := matcher_onlyIf call ok
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call ok
    refine .of_keys is [call.pfl.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have named : (portfolioAt d.c call.pfl.key).owner = call.owner.key := owner
    exact absurd (named ▸ signed) unsigned

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio : OwnerOnlyOpStep IxOp.closeAccount :=
  of_handler Percolator.Core.itself fun d ok dex p _ is unsigned => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    obtain ⟨-, -, -, -, -, signed, -, owner, -⟩ := portfolio_onlyIf call ok
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call ok
    refine .of_keys is [call.pfl.key, call.owner.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same
    · subst same
      have named : (portfolioAt d.c call.pfl.key).owner = call.owner.key := owner
      exact absurd (named ▸ signed) unsigned
    · subst same
      exact .committed ok (.same is (congrArg (·.data) paid) (congrArg (·.owner) paid))

open Percolator.Core.Audit in
/-- Anybody closes a portfolio that a bankruptcy emptied: the one exception. -/
theorem closeEmptied : OwnerOnlyOpStep IxOp.closeEmptied := by
  intro dep dex p c c' metas sg data calls entry sane byte step is _
  refine Pays.of_call Percolator.Core.itself (Q := fun b => Gone c b p ∨ Mine dep.progId dex p c b) entry byte step
    (fun d ok pid same _ _ => ?_)
  obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
  have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
  let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was : PortfolioOf call.c call.pid dex p := by
    change PortfolioOf d.c d.pid dex p
    rw [pid, same]
    exact is
  obtain ⟨shut, paid, -, only⟩ := CloseEmptiedText.closed call done
  change Gone c d.committed p ∨ Mine dep.progId dex p c d.committed
  rw [← pid, ← same]
  by_cases mine : p = call.pfl.key
  · refine .inl ⟨?_, ?_⟩
    · obtain ⟨-, -, -, -, -, -, marked, capital, locked, mm, im, -⟩ := CloseEmptiedText.onlyIf call done
      rw [mine]
      exact ⟨marked, capital, locked, mm, im, CloseEmptiedText.positions_before call done⟩
    · rw [mine]
      exact shut.2.1
  refine .inr (.of_keys was [call.pfl.key, call.taker.key] only fun m => ?_)
  rcases List.mem_cons.mp m with same' | m
  · exact absurd same' mine
  · rw [List.mem_singleton.mp m] at was ⊢
    exact .committed ok (.same was (congrArg (·.data) paid) (congrArg (·.owner) paid))

/-! ### Rows that give a portfolio money -/

theorem deposit (kind : Audit.PayIn.Goal) :
    OwnerOnlyOpStep kind.op :=
  of_handler Percolator.Core.itself fun d ok dex p _ is _ => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    obtain ⟨-, -, -, -, -, -, -, takes, -, -, -, -, -, -, -, fits⟩ := Audit.PayIn.onlyIf.1 kind call ok
    obtain ⟨got, -, after, -⟩ := Audit.PayIn.goalGetsIt kind call ok
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call ok
    have moves := Audit.PayIn.tokensArrive kind call ok
    refine .of_keys is [call.goal.key, call.source.key, call.vault.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same | same
    · cases kind with
      | crossMarginBuffer => exact not_sized is same takes.1.2.2.1 (by decide)
      | bankruptcyBuffer => exact not_sized is same takes.1.2.2.1 (by decide)
      | portfolio =>
        subst same
        have now : portfolioAt d.after call.goal.key = { portfolioAt d.c call.goal.key with
            capital := (portfolioAt d.c call.goal.key).capital + call.amount, bankrupt := 0 } := got
        refine .committed ok (gains is ⟨after.1.2.1, after.1.2.2.1, after.1.2.2.2, ?_⟩ now fits)
        change (portfolioAt d.after call.goal.key).dex = dex
        rw [now]
        exact is.2.2.2
    · exact not_sized is same moves.source.2.1 (by decide)
    · exact not_sized is same moves.destination.2.1 (by decide)

open Percolator.Core.Audit.Resolve in
theorem claim : OwnerOnlyOpStep IxOp.claimResolved :=
  of_handler Percolator.Core.itself fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    obtain ⟨-, -, -, -, -, market, -, -, -, -, -, -, -, -, -, -, -, fits, -⟩ := claim_onlyIf call ok
    obtain ⟨got, -, -, -, -, -, -, after, only⟩ := claim_effect call ok
    refine .of_keys is [call.mkt.key, call.pfl.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same
    · exact not_sized is same market.2.2.1 (by decide)
    · subst same
      have now : portfolioAt d.after call.pfl.key = { portfolioAt d.c call.pfl.key with
          capital := (portfolioAt d.c call.pfl.key).capital + UInt64.ofNat call.pay } := got
      have fits : (portfolioAt d.c call.pfl.key).capital.toNat + call.pay < 2 ^ 64 := fits
      refine .committed ok (gains is ⟨after.2.1, after.2.2.1, after.2.2.2, ?_⟩ now ?_)
      · change (portfolioAt d.after call.pfl.key).dex = dex
        rw [now]
        exact is.2.2.2
      · rwa [UInt64.toNat_ofNat_of_lt' (show call.pay < 2 ^ 64 by omega)]

/-! ### Rows that move money between a portfolio and its markets, and no tokens -/

theorem portfolio {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    {dex p : Pubkey} (sane : Sane r.c r.pid dex) (is : PortfolioOf r.c r.pid dex p) :
    Mine r.pid dex p r.c r.committed := by
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have facts : PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      ∀ a ∈ r.markets, (r.c.acctOrEmpty a.key).data.size = Rec.Market.size.toNat := by
    rcases which with h | h
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := (·.c)) (mk := fun _ next => next)
          Impl.PortfolioProgram.refresh.wellFormed r
        (Proofs.PortfolioRan.refresh_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.1⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := fun _ => 0) (mk :=
          Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0)) Impl.PortfolioProgram.closeBroken.wellFormed r
        (Proofs.PortfolioRan.close_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.1⟩
  refine .of_keys (d := r) is (r.portfolio.key :: r.markets.map (·.key)) only fun m => ?_
  rcases List.mem_cons.mp m with same | listed
  rotate_left
  · obtain ⟨a, inside, same⟩ := List.mem_map.mp listed
    exact not_sized is same.symm (facts.2 a inside) (by decide)
  subst same
  obtain rfl : r.dex.key = dex := facts.1.2.2.2.symm.trans is.2.2.2
  have happ : r.Happened := ⟨ok, sane⟩
  have now := (Proofs.PortfolioSane.portfolio_iff which happ r.portfolio.key).mpr is
  have header : Sums (portfolioAt r.c r.portfolio.key) (portfolioAt r.after r.portfolio.key) :=
    (Proofs.PortfolioSane.headerStays r which happ).1
  refine .committed ok ⟨now, header, .inl fun v => ?_⟩
  rcases Proofs.PortfolioSane.kinds which happ v with same | ⟨l, inside, rfl⟩ | same
  · subst same
    exact fall_portfolio is now header
  · have was := ((sane.2.1 _ is).2.2.2 l inside).1
    have still := (Proofs.PortfolioSane.market_iff which happ l.market).mpr was
    refine fall_market (still.1.trans was.1.symm) ?_
    have sides := Proofs.PortfolioAgain.only_sides which happ inside
    unfold OnlyMoneyAndSides at sides
    rw [sides]
    rfl
  · exact fall_account same

theorem refresh : OwnerOnlyOpStep IxOp.refreshLeg :=
  of_handler Percolator.Core.itself fun d ok dex p sane is _ => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio r (.inl rfl) ok sane is

theorem liquidate : OwnerOnlyOpStep IxOp.liquidate :=
  of_handler Percolator.Core.itself fun d ok dex p sane is _ => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio r (.inr rfl) ok sane is

theorem clear : OwnerOnlyOpStep IxOp.clearDeadLeg :=
  of_handler Percolator.Core.itself fun d ok dex p sane is _ => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have isPfl := Proofs.ClearPosition.is_portfolio r ok
    have isMkt := (Proofs.ClearPosition.onlyIf.1 r ok).2.2.2.1
    refine .of_keys is [r.mkt.key, r.pfl.key] (Proofs.ClearPosition.only r ok) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same
    · exact not_sized is same isMkt.2.2.1 (by decide)
    subst same
    have sameDex : r.dex = dex := is.2.2.2
    have happened : r.Happened := ⟨ok, sameDex ▸ sane⟩
    have same : ∀ k, d.committed.acctOrEmpty k = r.after.acctOrEmpty k := Proofs.ClearPosition.committed_same r ok
    obtain ⟨⟨l, dead, mine, theirs⟩, market, portfolio, -, -, rest, -⟩ :=
      Proofs.ClearPosition.closesOnePosition r happened
    rw [sameDex] at portfolio
    have header : Sums (portfolioAt d.c r.pfl.key) (portfolioAt r.after r.pfl.key) := .of mine.2.1
    have none_ : NoFall d.c r.after := by
      intro v
      by_cases m : v = r.mkt.key
      · subst m
        have was : MarketOf d.c d.pid r.dex r.mkt.key := dead.2.1
        refine fall_market (market.1.trans was.1.symm) ?_
        have sides : marketAt r.after r.mkt.key = _ := theirs.1
        rw [sides]
        rfl
      by_cases p : v = r.pfl.key
      · subst p
        exact fall_portfolio is portfolio header
      exact fall_account (r.after_of_onlyChanges ok rest (by simp [m, p]))
    refine ⟨portfolio_same portfolio (congrArg (·.data) (same _)) (congrArg (·.owner) (same _)), ?_,
      .inl fun v => Nat.le_trans (none_ v) (fall_account (same v))⟩
    unfold portfolioAt at header ⊢
    rwa [same]

/-! ### Every row -/

/-- A new row of the table makes this fail until it has its own. -/
theorem ownerOnlyOpStep_all : ∀ op ∈ Percolator.Core.rows.map Prod.fst, OwnerOnlyOpStep op := by
  intro op listed
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact initDex
    | exact createMarket
    | exact price
    | exact newPfl
    | exact deposit .portfolio
    | exact withdraw
    | exact deposit .crossMarginBuffer
    | exact potPayout .crossMarginBuffer
    | exact refresh
    | exact TradeSignedAttempts.laterRows.ownerOnly
    | exact liquidate
    | exact clear
    | exact windDown
    | exact TakeoverAttempts.laterRows.ownerOnly
    | exact resolve
    | exact claim
    | exact closePortfolio
    | exact closeEmptied
    | exact potPayout .reward
    | exact matcher
    | exact TradeWithMatcherAttempts.laterRows.ownerOnly
    | exact deposit .bankruptcyBuffer
    | exact potPayout .bankruptcyBuffer
    | exact closeMarket

end Percolator.Core.Proofs.OwnerOnly

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

/-- **3. Only I take my money out, and only I name who may trade for me.** -/
theorem onlyMeTakesOutAndNamesAMatcher : Audit.Never.OnlyMeTakesOutAndNamesAMatcher :=
  OwnerOnly.onlyMe OwnerOnly.ownerOnlyOpStep_all

theorem opsPortfolio : OpsPortfolio := by
  intro dep c c' metas sg data calls reached numbered one d p is _ unsigned
  have mine := onlyMeTakesOutAndNamesAMatcher dep d p c c' _ ⟨reached, (numbered.portfolios d p is).1, one⟩ is
    fun _ _ _ _ same => by
      cases same
      exact unsigned
  refine mine.imp id fun mine => ?_
  have after := (saneOpStep_all _ dep c c' metas sg data calls reached numbered (reached_sane opsStep reached).2
    rfl one).2 d
  exact ⟨mine.1, after.2.2.2 p (.inr (.inr mine.1)), mine.2.1⟩

/-- **My portfolio stays mine**, over any history that I sign nothing in: the same owner, matcher and DEX. Unless a
    bankruptcy empties it on the way and somebody closes it. -/
theorem portfolioStays_ever {dep : Deployment} {dex p : Pubkey} {c c' : Chain} {es : List TxEntry}
    (reached : Reached Percolator.Core.program dep c) (is : PortfolioOf c dep.progId dex p)
    (path : HistoryPath (EntryStep dep) c es c')
    (unsigned : ∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (portfolioAt c p).owner ∉ sg) :
    (PortfolioOf c' dep.progId dex p ∧ OwnerOnly.Sums (portfolioAt c p) (portfolioAt c' p)) ∨
      ClosedOnTheWay dep c es p :=
  portfolio_stays_over_history opsStep opsPortfolio reached is
    (((reached_sane opsStep reached).2 dex).2.2.2 p (.inr (.inr is))) path unsigned

end Percolator.Core.Proofs.Never

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.OwnerOnly."
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Never.onlyMe"
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Never.portfolioStays"
