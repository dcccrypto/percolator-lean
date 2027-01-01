import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.MarketEach
import Percolator.Core.Proofs.MarketHistory
import Percolator.Core.Proofs.ExactEach

/-! # `MarketOpStep` for every row of the table -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.MarketEach

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

private theorem not_market {n : Nat} (size : n = 165 ∨ n = Rec.Dex.size.toNat ∨ n = Rec.Portfolio.accountSize.toNat ∨
    n = 0) : n ≠ Rec.Market.size.toNat := by
  rcases size with rfl | rfl | rfl | rfl <;> decide

/-- A token account has no market's length, whether the transaction removes it or not. -/
private theorem token_none {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {pid k : Pubkey} (before : (d.c.acctOrEmpty k).data.size = 165)
    (committed : (d.committed.acctOrEmpty k).data.size = 165) : Last d.c d.after pid k := by
  refine .none (not_market (.inl before)) (not_market ?_)
  rw [d.after_eq ok]
  cases get : d.committed.accts k with
  | none => exact .inr (.inr (.inr (by simp only [Chain.acctOrEmpty, removeEmptied, get]; rfl)))
  | some a =>
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k)
    · have removed_ : (removeEmptied d.c d.committed).accts k = Option.none := by
        simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
      exact .inr (.inr (.inr (by simp only [Chain.acctOrEmpty, removed_]; rfl)))
    · have found : (removeEmptied d.c d.committed).accts k = some a := by
        simp only [removeEmptied, get, gone, ↓reduceIte]
      refine .inl ?_
      simp only [Chain.acctOrEmpty, found]
      simpa only [Chain.acctOrEmpty, get] using committed

/-- A live record of a market's kind is a market of the DEX it names. -/
private theorem market_of {c : Chain} {pid k : Pubkey}
    (is : IsRecord (c.acctOrEmpty k) pid Rec.Market.size Rec.Market.marker) : MarketOf c pid (marketAt c k).dex k :=
  ⟨is.2.1, is.2.2.1, is.2.2.2, rfl⟩

/-- A payment changes a pot and nothing else of a market. -/
private theorem counters {c c' : Chain} {pid dex k : Pubkey} (statuses : Statuses c pid) (was : MarketOf c pid dex k)
    (owner : (c'.acctOrEmpty k).owner = pid) (size : (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (c'.acctOrEmpty k).data 0 = Rec.Market.marker) {p i r : UInt64}
    (now : marketAt c' k = { marketAt c k with bankruptcyBuffer := p, crossMarginBuffer := i, rewardAccrued := r }) :
    Last c c' pid k :=
  .market statuses was owner size marker (by rw [now]; rfl) (.inl (by rw [now]; exact ⟨rfl, rfl⟩))

theorem initDex_market : MarketOpStep IxOp.initDex :=
  of_each Percolator.Core.itself fun d ok _ statuses k => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done k with same | ⟨before, now⟩
    · exact .same statuses (congrArg (·.data) same) (congrArg (·.owner) same)
    · exact .none before.not_record.1 now.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_market : MarketOpStep IxOp.createMarket :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    have allowed := (Proofs.CreateMarket.works call).mp done
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := allowed
    obtain ⟨-, record, now⟩ := Proofs.CreateMarket.exactlyAsAsked call done
    obtain ⟨only, -, dexData, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine of_keys statuses [call.dex.key, call.market.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · have size : (call.after.acctOrEmpty call.dex.key).data.size = Rec.Dex.size.toNat :=
        dexData.2.2.trans isDex.2.2.1
      exact .none (not_market (.inr (.inl isDex.2.2.1))) (not_market (.inr (.inl size)))
    · refine .new (fun x is => ?_) ?_
      · have zero : (0 : UInt32) = Rec.Market.marker := unused.2.2.2.symm.trans is.2.2.1
        exact absurd zero (by decide)
      · change call.market.after.status = STATUS_ACTIVE
        rw [now]

open Percolator.Core.Audit.Cranks in
theorem price_market : MarketOpStep IxOp.updateOracle :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (price_checks call done).2.2.2.2.2.1
    obtain ⟨_, -, now, -, is, only⟩ := price_written call done
    refine of_keys statuses [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt call.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt call.c call.mkt.key = call.mkt.before := rfl
    refine .market (dex := call.mkt.before.dex) statuses ⟨old.2.1, old.2.2.1, old.2.2.2, rfl⟩ is.2.1 is.2.2.1 is.2.2.2
      ?_ (.inl ?_)
    · change OnlyMarketCounters (marketAt call.c call.mkt.key) (marketAt call.after call.mkt.key)
      rw [eq, before, now]
      rfl
    · change (marketAt call.after call.mkt.key).status = (marketAt call.c call.mkt.key).status ∧
        (marketAt call.after call.mkt.key).windDownSlot = (marketAt call.c call.mkt.key).windDownSlot
      rw [eq, before, now]
      exact ⟨rfl, rfl⟩

open Percolator.Core.Audit.Cranks in
theorem newPfl_market : MarketOpStep IxOp.initPortfolio :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, unused, -⟩ := (init_works call).mp done
    obtain ⟨-, -, record, -, only⟩ := init_effect call done
    refine of_keys statuses [call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    obtain rfl := List.mem_singleton.mp m
    refine ⟨fun x is => ?_, fun x is => absurd (record.2.2.1.symm.trans is.2.1) (by decide)⟩
    have zero : (0 : UInt32) = Rec.Market.marker := unused.symm.trans is.2.2.1
    exact absurd zero (by decide)

theorem deposit_market (kind : Audit.PayIn.Goal) :
    MarketOpStep kind.op :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨got, -, after, -⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    have moves := Audit.PayIn.tokensArrive kind call done
    refine of_keys statuses [call.goal.key, call.source.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · cases kind with
      | portfolio =>
        exact .none (not_market (.inr (.inr (.inl takes.1.2.2.1))))
          (not_market (.inr (.inr (.inl after.1.2.2.1))))
      | crossMarginBuffer =>
        have gained : marketAt call.after call.goal.key = { marketAt call.c call.goal.key with
            crossMarginBuffer := (marketAt call.c call.goal.key).crossMarginBuffer + call.amount } := got
        exact counters statuses (market_of takes.1) after.1.2.1 after.1.2.2.1 after.1.2.2.2 gained
      | bankruptcyBuffer =>
        have gained : marketAt call.after call.goal.key = { marketAt call.c call.goal.key with
            bankruptcyBuffer := (marketAt call.c call.goal.key).bankruptcyBuffer + call.amount } := got
        exact counters statuses (market_of takes.1) after.1.2.1 after.1.2.2.1 after.1.2.2.2 gained
    · exact token_none done moves.source.2.1 (moves.sourceBytes.2.1.trans moves.source.2.1)
    · exact token_none done moves.destination.2.1 (moves.destinationBytes.2.1.trans moves.destination.2.1)

open Percolator.Core.Audit.Withdraw in
theorem withdraw_market : MarketOpStep IxOp.withdrawCollateral :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have p := Proofs.Withdraw.did done
    have old := p.isPortfolio
    have new := p.pflAfter done
    refine of_keys statuses [call.pfl.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done p.only out) fun k m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · have size : call.pfl.new.data.size = Rec.Portfolio.accountSize.toNat := by
        rw [new]
        exact (Words.put_size _ _).trans old.2.2.1
      exact .none (not_market (.inr (.inr (.inl old.2.2.1)))) (not_market (.inr (.inr (.inl size))))
    · exact token_none done p.paid.destination.2.1 (p.paid.destinationBytes.2.1.trans p.paid.destination.2.1)
    · exact token_none done p.paid.source.2.1 (p.paid.sourceBytes.2.1.trans p.paid.source.2.1)

open Percolator.Core.Audit.PotPayout in
theorem potPayout_market (pot : Audit.PotPayout.Pot) : MarketOpStep pot.op :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, isMkt, -⟩ := Audit.PotPayout.onlyIf.1 pot call done
    obtain ⟨now, -, after⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := Audit.PotPayout.tokensArrive pot call done
    refine of_keys statuses [call.mkt.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · have moved : marketAt call.after call.mkt.key = pot.take (marketAt call.c call.mkt.key) call.amount := now
      cases pot
      all_goals exact counters statuses (market_of isMkt) after.2.1 after.2.2.1 after.2.2.2 moved
    · exact token_none done moves.destination.2.1 (moves.destinationBytes.2.1.trans moves.destination.2.1)
    · exact token_none done moves.source.2.1 (moves.sourceBytes.2.1.trans moves.source.2.1)

/-! ### The refresh and Op 12 -/

private theorem counters_of_money {a b : Rec.Market} (moved : OnlyMoneyMoved a b) : OnlyMarketCounters a b := by
  unfold OnlyMoneyMoved at moved
  unfold OnlyMarketCounters
  rw [moved]

private theorem counters_of_sides {a b : Rec.Market} (moved : OnlyMoneyAndSides a b) : OnlyMarketCounters a b := by
  unfold OnlyMoneyAndSides at moved
  unfold OnlyMarketCounters
  rw [moved]

/-- Both calls, as the promises speak of them. -/
theorem portfolio_last {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (sane : ∀ dex, Sane r.c r.pid dex) (statuses : Statuses r.c r.pid) : ∀ k, Last r.c r.after r.pid k := by
  have happ : r.Happened := ⟨ok, sane _⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  have isP := whole.2.1
  refine of_keys statuses (r.portfolio.key :: r.markets.map (·.key))
    (fun k out => r.after_of_onlyChanges ok only out) fun k m => ?_
  rcases List.mem_cons.mp m with first | listed
  · have after := (Proofs.PortfolioSane.portfolio_iff which happ r.portfolio.key).mpr isP
    rw [first]
    exact .none (not_market (.inr (.inr (.inl isP.2.1)))) (not_market (.inr (.inr (.inl after.2.1))))
  obtain ⟨l, inside, rfl⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
  have was : MarketOf r.c r.pid r.dex.key l.market := ((happ.2.2.1 _ isP).2.2.2 l inside).1
  have now := (Proofs.PortfolioSane.market_iff which happ l.market).mpr was
  have before : marketAt r.c l.market = r.m l := rfl
  by_cases goes : r.Goes l
  · have close : r.isClose := goes.elim And.left And.left
    obtain ⟨shape, -, status, date, -⟩ := Proofs.PortfolioMoney.othersInTheMarket r close happ l inside goes
    have young : (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l)) := by
      rcases goes with ⟨-, broke⟩ | ⟨-, thin, -⟩
      · exact Proofs.PortfolioMoney.closedAtAYoungPrice r close happ l inside broke
      · exact .inr thin.2.2.2.2
    refine .market statuses was now.1 now.2.1 now.2.2.1 (counters_of_sides shape) ?_
    change (marketAt r.after l.market).status = (r.m l).status ∨
      (marketAt r.after l.market).status = STATUS_WINDDOWN at status
    change (marketAt r.after l.market).windDownSlot = if (r.m l).status = STATUS_ACTIVE ∧
      (marketAt r.after l.market).status = STATUS_WINDDOWN then r.c.slot else (r.m l).windDownSlot at date
    change Dated r.c.slot (r.m l) (marketAt r.after l.market)
    have apart : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by decide
    by_cases kept : (marketAt r.after l.market).status = (r.m l).status
    · refine .inl ⟨kept, date.trans (ite_eq_right fun ⟨was, is⟩ => apart ?_)⟩
      exact was.symm.trans (kept.symm.trans is)
    · have down := status.resolve_left kept
      have active : (r.m l).status = STATUS_ACTIVE := by
        rcases young with w | a
        · exact absurd (down.trans w.symm) kept
        · exact a.1
      exact .inr (.inl ⟨active, down, date.trans (ite_eq_left ⟨active, down⟩)⟩)
  · have unbroke : ¬ r.Broke l := fun broke => goes (.inl ⟨which.resolve_left fun refresh =>
      Proofs.PortfolioMoney.brokeIsRefused r refresh happ l inside broke, broke⟩)
    have money := ((Proofs.PortfolioThen.positionsStay r which happ).1 l inside unbroke fun s => goes (.inr s)).1
    exact .market statuses was now.1 now.2.1 now.2.2.1 (counters_of_money money)
      (.inl ⟨congrArg (·.status) money, congrArg (·.windDownSlot) money⟩)

theorem refresh_market : MarketOpStep IxOp.refreshLeg :=
  of_each Percolator.Core.itself fun d ok sane statuses => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_last r (.inl rfl) ok sane statuses

theorem liquidate_market : MarketOpStep IxOp.liquidate :=
  of_each Percolator.Core.itself fun d ok sane statuses => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_last r (.inr rfl) ok sane statuses

/-! ### Clearing a dead position -/

theorem clear_market : MarketOpStep IxOp.clearDeadLeg :=
  of_attempts Percolator.Core.itself fun d ok sane statuses _ => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have happened : r.Happened := ⟨ok, sane _⟩
    have isPfl := Proofs.ClearPosition.is_portfolio r ok
    have same : ∀ k, d.committed.acctOrEmpty k = r.after.acctOrEmpty k := Proofs.ClearPosition.committed_same r ok
    obtain ⟨⟨l, only, -, others⟩, market, portfolio, -, -, rest, -⟩ :=
      Proofs.ClearPosition.closesOnePosition r happened
    obtain ⟨A, made⟩ : ∃ A, A = r.after := ⟨_, rfl⟩
    have market' : MarketOf A d.pid r.dex r.mkt.key := made ▸ market
    have portfolio' : PortfolioOf A d.pid r.dex r.pfl.key := made ▸ portfolio
    have shape' : marketAt A r.mkt.key = r.m' := by
      rw [made]
      rfl
    have each : ∀ k, Last d.c A d.pid k := by
      refine of_keys statuses [r.mkt.key, r.pfl.key] (fun k out => ?_) fun k m => ?_
      · rw [made]
        exact r.after_of_onlyChanges ok rest out
      rcases List.mem_cons.mp m with first | m
      · rw [first]
        have rules := others.1
        have before : marketAt d.c r.mkt.key = r.m := rfl
        refine .market statuses only.2.1 market'.1 market'.2.1 market'.2.2.1 ?_ (.inl ?_)
        · unfold OnlyMarketCounters
          rw [shape', before, rules]
        · rw [shape', before, rules]
          exact ⟨rfl, rfl⟩
      · rw [List.mem_singleton.mp m]
        exact .none (not_market (.inr (.inr (.inl isPfl.2.1))))
          (not_market (.inr (.inr (.inl portfolio'.2.1))))
    have both := markets_of each
    have eq : ∀ k, d.committed.acctOrEmpty k = A.acctOrEmpty k := fun k => made ▸ same k
    refine ⟨fun x k is => ?_, fun x k is => ?_, fun x k is new => ?_⟩
    rotate_left 2
    · have view : marketAt d.committed k = marketAt A k := by
        unfold marketAt
        rw [eq k]
      have there : MarketOf A d.pid x k := by
        unfold MarketOf marketAt at new ⊢
        rwa [← eq k]
      exact view ▸ both.dated x k is there
    · have res := both.stays x k is
      unfold MarketOf marketAt at res ⊢
      rw [eq k]
      exact res
    · have new : MarketOf A d.pid x k := by
        unfold MarketOf marketAt at is ⊢
        rw [← eq k]
        exact is
      have res := both.opens x k new
      unfold marketAt at res ⊢
      rw [eq k]
      exact res

/-! ### Wind down, resolve, claim -/

open Percolator.Core.Audit.Cranks in
theorem windDown_market : MarketOpStep IxOp.startWindDown :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have allowed := (windDown_works call).mp done
    have old := allowed.2.2.2.1
    have active := allowed.2.2.2.2.1
    obtain ⟨now, -, is, only⟩ := windDown_effect call done
    refine of_keys statuses [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt call.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt call.c call.mkt.key = call.mkt.before := rfl
    refine .market (dex := call.mkt.before.dex) statuses ⟨old.2.1, old.2.2.1, old.2.2.2, rfl⟩ is.2.1 is.2.2.1 is.2.2.2
      ?_ (.inr (.inl ⟨active, ?_⟩))
    · change OnlyMarketCounters (marketAt call.c call.mkt.key) (marketAt call.after call.mkt.key)
      rw [eq, before, now]
      rfl
    · change (marketAt call.after call.mkt.key).status = STATUS_WINDDOWN ∧
        (marketAt call.after call.mkt.key).windDownSlot = call.c.slot
      rw [eq, now]
      exact ⟨rfl, rfl⟩

open Percolator.Core.Audit.Resolve in
theorem resolve_market : MarketOpStep IxOp.resolveMarket :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, old, winding, -, -, -, -, -, later, -⟩ := resolve_onlyIf call done
    obtain ⟨now, -, is, only⟩ := resolve_effect call done
    refine of_keys statuses [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt call.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt call.c call.mkt.key = call.mkt.before := rfl
    have moved : OnlyMarketCounters call.mkt.before call.mkt.after ∧ call.mkt.after.status = STATUS_RESOLVED := by
      rw [now]
      unfold settled handOn ResolveCall.resolved
      split <;> (try split) <;> exact ⟨rfl, rfl⟩
    have was : MarketOf call.c call.pid call.mkt.before.dex call.mkt.key := ⟨old.2.1, old.2.2.1, old.2.2.2, rfl⟩
    exact .market statuses was is.2.1 is.2.2.1 is.2.2.2
      (show OnlyMarketCounters call.mkt.before call.mkt.after from moved.1) (.inr (.inr ⟨winding, moved.2, later⟩))

open Percolator.Core.Audit.Resolve in
theorem claim_market : MarketOpStep IxOp.claimResolved :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, oldM, oldP, -⟩ := claim_onlyIf call done
    obtain ⟨-, mktNow, -, -, -, -, mktRec, pflRec, only⟩ := claim_effect call done
    refine of_keys statuses [call.mkt.key, call.pfl.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      have eq : marketAt call.after call.mkt.key = call.mkt.after := rfl
      have before : marketAt call.c call.mkt.key = call.mkt.before := rfl
      have moved : OnlyMarketCounters call.mkt.before call.mkt.after ∧
          call.mkt.after.status = call.mkt.before.status ∧
          call.mkt.after.windDownSlot = call.mkt.before.windDownSlot := by
        rw [mktNow]
        unfold settled handOn ClaimCall.paid
        split <;> (try split) <;> exact ⟨rfl, rfl, rfl⟩
      have was : MarketOf call.c call.pid call.mkt.before.dex call.mkt.key := ⟨oldM.2.1, oldM.2.2.1, oldM.2.2.2, rfl⟩
      exact .market statuses was mktRec.2.1 mktRec.2.2.1 mktRec.2.2.2
        (show OnlyMarketCounters call.mkt.before call.mkt.after from moved.1)
        (.inl moved.2)
    · rw [List.mem_singleton.mp m]
      exact .none (not_market (.inr (.inr (.inl oldP.2.2.1)))) (not_market (.inr (.inr (.inl pflRec.2.2.1))))

/-! ### A portfolio's matcher, and the two closes -/

open Percolator.Core.Audit.OwnerOps in
theorem matcher_market : MarketOpStep IxOp.setPortfolioMatcher :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, -, -, is, only⟩ := matcher_effect call done
    refine of_keys statuses [call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    obtain rfl := List.mem_singleton.mp m
    exact .none (not_market (.inr (.inr (.inl old.2.2.1)))) (not_market (.inr (.inr (.inl is.2.2.1))))

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_market : MarketOpStep IxOp.closeAccount :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (portfolio_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨closed, paid, -, only⟩ := portfolio_closed call done
    refine of_keys statuses [call.pfl.key, call.owner.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      have size := (gone call done _ closed.2.1 closed.2.2).1
      exact .none (not_market (.inr (.inr (.inl old.2.2.1)))) (not_market (.inr (.inr (.inr size))))
    · rw [List.mem_singleton.mp m]
      exact .same statuses (congrArg (·.data) paid) (congrArg (·.owner) paid)

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied_market : MarketOpStep IxOp.closeEmptied :=
  of_each Percolator.Core.itself fun d ok _ statuses => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (CloseEmptiedText.onlyIf call done).2.2.2.2.2.1
    obtain ⟨shut, paid, -, only⟩ := CloseEmptiedText.closed call done
    refine of_keys statuses [call.pfl.key, call.taker.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      have size := (gone call done _ shut.2.1 shut.2.2).1
      exact .none (not_market (.inr (.inr (.inl old.2.2.1)))) (not_market (.inr (.inr (.inr size))))
    · rw [List.mem_singleton.mp m]
      exact .same statuses (congrArg (·.data) paid) (congrArg (·.owner) paid)

/-- The one that takes a market away, and only one that has ended. -/
theorem closeMarket_market : MarketOpStep IxOp.closeMarket :=
  of_attempts Percolator.Core.itself fun d ok sane statuses _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ :=
      d.ran_routed Audit.OwnerOps.routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Audit.OwnerOps.CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, at_, resolved, -, legs, gains, pool, ins, buf, reward, -⟩ :=
      Audit.OwnerOps.market_onlyIf call done
    obtain ⟨closed, moved, total, only⟩ := Audit.OwnerOps.market_closed call done
    have paid := And.intro moved total
    have size : (d.committed.acctOrEmpty call.mkt.key).data.size = 0 := closed.2.1
    have other : ∀ k, k ≠ call.mkt.key → (d.committed.acctOrEmpty k).data = (d.c.acctOrEmpty k).data ∧
        (d.committed.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner := by
      intro k ne
      by_cases dest : k = call.dest.key
      · have is : MarketOf call.c call.pid call.mkt.before.dex call.mkt.key := ⟨at_.2.1, at_.2.2.1, at_.2.2.2, rfl⟩
        have lives : (d.c.acctOrEmpty call.mkt.key).lamports ≠ 0 := (sane _).2.2.2 _ (.inr (.inl is))
        have left : (d.after.acctOrEmpty call.dest.key).lamports ≠ 0 := fun none => by
          have sum : (d.after.acctOrEmpty call.dest.key).lamports.toNat =
              (d.c.acctOrEmpty call.dest.key).lamports.toNat + (d.c.acctOrEmpty call.mkt.key).lamports.toNat :=
            paid.2
          rw [none] at sum
          refine lives (UInt64.toNat_inj.mp ?_)
          change _ = 0
          change 0 = _ at sum
          omega
        have eq : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := dest ▸ d.after_survivor ok left
        have same : d.after.acctOrEmpty k =
            { d.c.acctOrEmpty k with lamports := (d.after.acctOrEmpty k).lamports } := dest ▸ paid.1
        rw [← eq, same]
        exact ⟨rfl, rfl⟩
      · have eq : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := only k (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨ne, dest⟩)
        exact ⟨congrArg (·.data) eq, congrArg (·.owner) eq⟩
    refine ⟨fun x k is => ?_, fun x k is => ?_, fun x k _ new => ?_⟩
    rotate_left 2
    · have mine : k ≠ call.mkt.key := fun mine => by
        rw [mine] at new
        exact absurd (size.symm.trans new.2.1) (by decide)
      have same : marketAt d.committed k = marketAt d.c k := by
        unfold marketAt
        rw [(other k mine).1]
      exact .inl (same ▸ ⟨rfl, rfl⟩)
    · by_cases mine : k = call.mkt.key
      · rw [mine]
        exact .inr ⟨⟨resolved, legs, gains, pool, ins, buf, reward⟩, size⟩
      · obtain ⟨data, owner⟩ := other k mine
        obtain ⟨still, rules, up, most, -⟩ := (Last.same (c' := d.committed) statuses data owner).1 x is
        exact .inl ⟨still, rules, up, most⟩
    · by_cases mine : k = call.mkt.key
      · rw [mine] at is
        exact absurd (size.symm.trans is.2.1) (by decide)
      · obtain ⟨data, owner⟩ := other k mine
        refine .inl ?_
        unfold MarketOf marketAt at is ⊢
        rwa [data, owner] at is

end Percolator.Core.Proofs.MarketEach

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.MarketEach."
