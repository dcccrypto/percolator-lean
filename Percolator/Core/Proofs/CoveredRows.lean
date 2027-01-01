import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.CoveredStays
import Percolator.Core.Proofs.MarketRows
import Percolator.Core.Proofs.GrowthRows

/-!
# Headline 1a: what is covered is not taken, for every row of the table

Without my signature, a row leaves my positions as they are, or (refresh, mode 0, clearing, claim) keeps each one that
is live: in an active market and worth contracts. A new row makes `coveredSteps` fail until it has its own.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Covered

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline (booked sided NoGainWaits marginNow worthNow money result)
open Percolator.Core.Proofs.Never

/-! ### Rows that change no portfolio -/

theorem initDex_quiet : QuietStep IxOp.initDex :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done p with same | ⟨before, -⟩
    · exact .account same
    · exact absurd is.2.1 before.not_record.2⟩

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_quiet : QuietStep IxOp.createMarket :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    have allowed := (Proofs.CreateMarket.works call).mp done
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine of_keys [call.dex.key, call.market.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    obtain ⟨-, -, -, -, -, -, isDex, -, blank, -⟩ := allowed
    rcases m with here | here
    · exact absurd here (not_size is isDex.2.2.1 sizes.2.2)
    · refine absurd here (not_blank is fun marker => ?_)
      exact absurd (marker.symm.trans blank.2.2.2) (by decide)⟩

open Percolator.Core.Audit.Cranks in
theorem price_quiet : QuietStep IxOp.updateOracle :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := (price_checks call done).2.2.2.2.2.1
    obtain ⟨_, -, -, -, -, only⟩ := price_written call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is market.2.2.1 sizes.2.1)⟩

open Percolator.Core.Audit.Cranks in
theorem windDown_quiet : QuietStep IxOp.startWindDown :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := ((windDown_works call).mp done).2.2.2.1
    obtain ⟨-, -, -, only⟩ := windDown_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is market.2.2.1 sizes.2.1)⟩

open Percolator.Core.Audit.Resolve in
theorem resolve_quiet : QuietStep IxOp.resolveMarket :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := (resolve_onlyIf call done).2.2.2.1
    obtain ⟨-, -, -, only⟩ := resolve_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is market.2.2.1 sizes.2.1)⟩

/-! ### Payments -/

theorem deposit_quiet (kind : Audit.PayIn.Goal) : QuietStep kind.op :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨-, -, -, legs⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    have moves := Audit.PayIn.tokensArrive kind call done
    refine of_keys [call.goal.key, call.source.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · cases kind with
      | portfolio =>
        rw [here]
        exact .places fun j within => legs rfl j within
      | crossMarginBuffer => exact absurd here (not_size is takes.1.2.2.1 sizes.2.1)
      | bankruptcyBuffer => exact absurd here (not_size is takes.1.2.2.1 sizes.2.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)⟩

open Percolator.Core.Audit.Withdraw in
theorem withdraw_quiet : QuietStep IxOp.withdrawCollateral :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have q := Proofs.Withdraw.did done
    obtain ⟨-, -, legs, -⟩ := Proofs.Withdraw.yourFreeMoneyPays call done
    refine of_keys [call.pfl.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done q.only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · rw [here]
      exact .places fun j within => legs j within
    · exact absurd here (not_size is q.paid.destination.2.1 sizes.1)
    · exact absurd here (not_size is q.paid.source.2.1 sizes.1)⟩

open Percolator.Core.Audit.PotPayout in
theorem potPayout_quiet (pot : Audit.PotPayout.Pot) : QuietStep pot.op :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    have market := (Audit.PotPayout.onlyIf.1 pot call done).2.2.2.2.2.2.2.1
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := Audit.PotPayout.tokensArrive pot call done
    refine of_keys [call.mkt.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · exact absurd here (not_size is market.2.2.1 sizes.2.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)⟩

/-! ### A new portfolio, a matcher and the two closes -/

open Percolator.Core.Audit.Cranks in
theorem newPfl_quiet : QuietStep IxOp.initPortfolio :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have blank : byteArrayReadU32 call.pfl.old.data 0 = 0 :=
      ((init_works call).mp done).2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine of_keys [call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    refine absurd (List.mem_singleton.mp m) (not_blank is ?_)
    exact fun marker => absurd (marker.symm.trans blank) (by decide)⟩

open Percolator.Core.Audit.OwnerOps in
theorem matcher_quiet : QuietStep IxOp.setPortfolioMatcher :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, places, -, -, only⟩ := matcher_effect call done
    refine of_keys [call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    rw [List.mem_singleton.mp m]
    exact .places fun j within => places j within⟩

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_quiet : QuietStep IxOp.closeAccount :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is unsigned => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have allowed := portfolio_onlyIf call done
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine of_keys [call.pfl.key, call.owner.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · obtain ⟨-, -, -, -, -, signed, -, owns, -⟩ := allowed
      refine absurd ?_ unsigned
      rw [here]
      change call.pfl.before.owner ∈ call.sg
      rw [owns]
      exact signed
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)⟩

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied_quiet : QuietStep IxOp.closeEmptied :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨shut, paid, -, only⟩ := CloseEmptiedText.closed call done
    refine of_keys [call.pfl.key, call.taker.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · rw [here]
      refine .same ((CloseEmptiedText.positions_empty ?_).trans (CloseEmptiedText.positions_before call done).symm)
      exact (gone call done _ shut.2.1 shut.2.2).1
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)⟩

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_quiet : QuietStep IxOp.closeMarket :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := (market_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := market_closed call done
    refine of_keys [call.mkt.key, call.dest.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · exact absurd here (not_size is market.2.2.1 sizes.2.1)
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)⟩

/-! ### Clearing a dead position, and a claim -/

theorem clear_quiet : QuietStep IxOp.clearDeadLeg :=
  ⟨_, Percolator.Core.itself, fun d ok dex p sane is _ => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have isMkt := (Proofs.ClearPosition.onlyIf.1 r ok).2.2.2.1
    refine of_keys [r.mkt.key, r.pfl.key]
      (fun k out => r.after_of_onlyChanges ok (Proofs.ClearPosition.only r ok) out) fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · exact absurd first (not_size is isMkt.2.2.1 sizes.2.1)
    rw [List.mem_singleton.mp m] at is ⊢
    have sameDex : r.dex = dex := is.2.2.2
    obtain ⟨⟨gone, dead, free, -⟩, -⟩ := Proofs.ClearPosition.closesOnePosition r ⟨ok, sameDex ▸ sane⟩
    intro l listed active live
    obtain ⟨member, -⟩ := List.mem_filter.mp listed
    refine ⟨l, (free.2.2 l).mpr (.inl ⟨member, fun id => ?_⟩), rfl, rfl, rfl⟩
    obtain ⟨-, -, held, at_, -, -, state⟩ := dead
    obtain rfl : l = gone := one_of (sane.2.1 _ is).2.2.1 member held id
    have market : marketAt d.c l.market = r.m := by
      rw [at_]
      rfl
    rw [market] at active live
    rcases state with down | ⟨-, none_⟩
    · exact absurd (active.symm.trans down) (by decide)
    · exact live none_⟩

open Percolator.Core.Audit.Resolve in
theorem claim_quiet : QuietStep IxOp.claimResolved :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, market, -, -, resolved, -, -, at_, -⟩ := claim_onlyIf call done
    obtain ⟨-, -, -, others, -, -, -, -, only⟩ := claim_effect call done
    refine of_keys [call.mkt.key, call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · exact absurd first (not_size is market.2.2.1 sizes.2.1)
    rw [List.mem_singleton.mp m]
    intro l listed active _
    obtain ⟨member, -⟩ := List.mem_filter.mp listed
    unfold positions at member ⊢
    obtain ⟨has, used⟩ := List.mem_filter.mp member
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
    refine ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, within, ?_⟩, used⟩, rfl, rfl, rfl⟩
    refine others j (List.mem_range.mp within) fun claimed => ?_
    have here : (positionIn (d.c.acctOrEmpty call.pfl.key).data j).market = call.mkt.key := by
      rw [claimed]
      exact at_
    rw [here] at active
    exact absurd (active.symm.trans resolved) (by decide)⟩

/-! ### Refresh and mode 0 -/

theorem refresh_covered : CoveredStep IxOp.refreshLeg :=
  ⟨_, Percolator.Core.itself, fun d ok dex p sane is _ free covered => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_stays r (.inl rfl) ok sane is free covered⟩

theorem liquidate_covered : CoveredStep IxOp.liquidate :=
  ⟨_, Percolator.Core.itself, fun d ok dex p sane is _ free covered => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_stays r (.inr rfl) ok sane is free covered⟩

/-! ### Every row -/

/-- All rows but the refresh, mode 0, the trades and the takeover. -/
theorem quietSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, op ≠ IxOp.refreshLeg → op ≠ IxOp.liquidate →
    op ≠ IxOp.trade → op ≠ IxOp.tradeWithMatcher → op ≠ IxOp.takeover → QuietStep op := by
  intro op listed a b c d e
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact absurd rfl a
    | exact absurd rfl b
    | exact absurd rfl c
    | exact absurd rfl d
    | exact absurd rfl e
    | exact initDex_quiet
    | exact createMarket_quiet
    | exact price_quiet
    | exact newPfl_quiet
    | exact deposit_quiet .portfolio
    | exact withdraw_quiet
    | exact deposit_quiet .crossMarginBuffer
    | exact potPayout_quiet .crossMarginBuffer
    | exact clear_quiet
    | exact windDown_quiet
    | exact resolve_quiet
    | exact claim_quiet
    | exact closePortfolio_quiet
    | exact closeEmptied_quiet
    | exact potPayout_quiet .reward
    | exact matcher_quiet
    | exact deposit_quiet .bankruptcyBuffer
    | exact potPayout_quiet .bankruptcyBuffer
    | exact closeMarket_quiet

/-- A new row of the table makes this fail until it has its own. -/
theorem coveredSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, CoveredStep op := by
  intro op listed
  by_cases refresh : op = IxOp.refreshLeg
  · exact refresh ▸ refresh_covered
  by_cases close : op = IxOp.liquidate
  · exact close ▸ liquidate_covered
  by_cases trade : op = IxOp.trade
  · exact trade ▸ ⟨_, Percolator.Core.itself, TradeSignedAttempts.laterRows.covered⟩
  by_cases matched : op = IxOp.tradeWithMatcher
  · exact matched ▸ ⟨_, Percolator.Core.itself, TradeWithMatcherAttempts.laterRows.covered⟩
  by_cases takeover : op = IxOp.takeover
  · exact takeover ▸ ⟨_, Percolator.Core.itself, TakeoverAttempts.laterRows.covered⟩
  obtain ⟨run, routed, each⟩ := quietSteps op listed refresh close trade matched takeover
  exact ⟨run, routed, fun d ok dex p sane is stranger _ _ => each d ok dex p sane is stranger.1⟩

/-- 1a for one step of the chain. The portfolio may have a matcher, unless the step is Op 23. -/
theorem covered_step (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (data : ByteArray) (calls : List CpiCall) (entry : dep.entrypoint = Percolator.Core.program)
    (sane : Sane c dep.progId dex) (step : EntryStep dep c (.ours metas sg data calls) c')
    (is : PortfolioOf c dep.progId dex p) (unsigned : (portfolioAt c p).owner ∉ sg)
    (alone : byteArrayRead data 0 = IxOp.tradeWithMatcher → (portfolioAt c p).matcherCtx = Pubkey.zero)
    (free : NoGainWaits c p) (covered : (marginNow c p : Int) ≤ worthNow c p) : Stays c c' p := by
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  obtain ⟨long, listed⟩ := Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran
  obtain ⟨run, routed, each⟩ := coveredSteps _ listed
  cases step with
  | ours policy signed _ unlinked done recorded accepted =>
    rename_i cpi linked returns post _
    let d : Attempt run (byteArrayRead data 0) 0 :=
      ⟨c, dep.progId, sg, data, metas, cpi, linked, returns, Nat.zero_le _, bounds, ⟨long, rfl⟩, policy, unlinked⟩
    have ok : d.ok := ⟨post, (routed _ _ _ _ _ d.start d.fits rfl long rfl).symm.trans (entry ▸ done), accepted⟩
    have after : d.committed = commitIx c metas sg post := by
      unfold Attempt.committed
      rw [d.result_of_run ((routed _ _ _ _ _ d.start d.fits rfl long rfl).symm.trans (entry ▸ done))
        accepted]
    have stays := each d ok dex p sane is ⟨unsigned, alone⟩ free covered
    intro l listed_ active live
    obtain ⟨l', now, same⟩ := stays l listed_ active live
    -- the transaction removes no account that still holds a position
    have eq : d.after.acctOrEmpty p = d.committed.acctOrEmpty p := by
      rcases InitDex.emptied d.c d.committed p with e | empty
      · rw [d.after_eq ok]
        exact e
      · rw [← d.after_eq ok] at empty
        rw [positions_empty empty] at now
        exact absurd now List.not_mem_nil
    refine ⟨l', ?_, same⟩
    rw [← after]
    unfold positions at now ⊢
    rw [← eq]
    exact now

/-- **Headline 1a**, for the table as it is. -/
theorem nobodyTakesWhatIsCovered : Audit.Headline.NobodyTakesWhatIsCovered := by
  intro dep dex p c c' metas sg ⟨entry, sane, unsigned, data, calls, step, alone⟩ is free covered
  exact covered_step dep dex p c c' metas sg data calls entry sane step is unsigned alone free covered

end Percolator.Core.Proofs.Covered
