import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.CoveredStays
import Percolator.Core.Proofs.MarketRows
import Percolator.Core.Proofs.GrowthRows

/-!
# Headline 1a: what is covered is not taken, for every row of the table

Without my signature, a row leaves my positions as they are, or (refresh, mode 0, clearing, claim) keeps each one that
is live: in an active market and worth contracts. Clearing also takes one that is alone under its floor. A new row makes `coveredSteps` fail until it has its own.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Covered

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline (booked sided NoGainWaits marginNow worthNow money result)
open Percolator.Core.Proofs.Never

/-! ### Rows that change no portfolio -/

theorem initDex_covered : CoveredStep IxOp.initDex :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done p with same | ⟨before, -⟩
    · exact .account same
    · exact absurd is.2.1 before.not_record.2⟩

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_covered : CoveredStep IxOp.createMarket :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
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
theorem price_covered : CoveredStep IxOp.updateOracle :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := ((price_works call).mp done).2.2.2.2.2.1
    obtain ⟨-, -, -, only⟩ := price_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is market.2.2.1 sizes.2.1)⟩

open Percolator.Core.Audit.Cranks in
theorem windDown_covered : CoveredStep IxOp.startWindDown :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := ((windDown_works call).mp done).2.2.2.1
    obtain ⟨-, -, -, only⟩ := windDown_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is market.2.2.1 sizes.2.1)⟩

open Percolator.Core.Audit.Resolve in
theorem resolve_covered : CoveredStep IxOp.resolveMarket :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := (resolve_onlyIf call done).2.2.2.1
    obtain ⟨-, -, -, only⟩ := resolve_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is market.2.2.1 sizes.2.1)⟩

/-! ### Payments -/

theorem deposit_covered (kind : Audit.PayIn.Goal) : CoveredStep kind.op :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨-, -, -, legs⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    obtain ⟨-, -, -, moves⟩ := Audit.PayIn.tokensArrive kind call done
    refine of_keys [call.goal.key, call.source.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · cases kind with
      | portfolio =>
        rw [here]
        exact .places fun j within => legs rfl j within
      | insurance => exact absurd here (not_size is takes.1.2.2.1 sizes.2.1)
      | buffer => exact absurd here (not_size is takes.1.2.2.1 sizes.2.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)⟩

open Percolator.Core.Audit.Withdraw in
theorem withdraw_covered : CoveredStep IxOp.withdrawCollateral :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have q := Proofs.Withdraw.did done
    obtain ⟨-, -, legs⟩ := Proofs.Withdraw.yourFreeMoneyPays call done
    refine of_keys [call.pfl.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done q.only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · rw [here]
      exact .places fun j within => legs j within
    · exact absurd here (not_size is q.paid.destination.2.1 sizes.1)
    · exact absurd here (not_size is q.paid.source.2.1 sizes.1)⟩

open Percolator.Core.Audit.PotPayout in
theorem potPayout_covered (pot : Audit.PotPayout.Pot) : CoveredStep pot.op :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    have market := (Audit.PotPayout.onlyIf.1 pot call done).2.2.2.2.2.2.2.1
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := (Audit.PotPayout.tokensArrive pot call done).2.2
    refine of_keys [call.mkt.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · exact absurd here (not_size is market.2.2.1 sizes.2.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)⟩

open Percolator.Core.Audit.ClaimReward in
theorem claimReward_covered : CoveredStep IxOp.claimReward :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
    let call : Audit.ClaimReward.Call := { d with enough := Nat.le_of_eq (Audit.ClaimReward.exactCount d ok).symm }
    have done : call.ok := ok
    have market := (Audit.ClaimReward.onlyIf.1 call done).2.2.2.2.2.2.2.1
    obtain ⟨only, -⟩ := Audit.ClaimReward.nothingElseChanges call done
    have moves := (Audit.ClaimReward.tokensArrive call done).2.2
    refine of_keys [call.mkt.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · exact absurd here (not_size is market.2.2.1 sizes.2.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)⟩

/-! ### A new portfolio, a matcher and the two closes -/

open Percolator.Core.Audit.Cranks in
theorem newPfl_covered : CoveredStep IxOp.initPortfolio :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have blank : byteArrayReadU32 call.pfl.old.data 0 = 0 :=
      ((init_works call).mp done).2.2.2.2.2.2.2.2.2.2
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine of_keys [call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    refine absurd (List.mem_singleton.mp m) (not_blank is ?_)
    exact fun marker => absurd (marker.symm.trans blank) (by decide)⟩

open Percolator.Core.Audit.OwnerOps in
theorem matcher_covered : CoveredStep IxOp.setPortfolioMatcher :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, places, -, -, only⟩ := matcher_effect call done
    refine of_keys [call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    rw [List.mem_singleton.mp m]
    exact .places fun j within => places j within⟩

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_covered : CoveredStep IxOp.closeAccount :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is ⟨unsigned, _⟩ _ _ => by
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

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_covered : CoveredStep IxOp.closeMarket :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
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

theorem refresh_covered : CoveredStep IxOp.refreshLeg :=
  ⟨_, Percolator.Core.itself, fun d ok dex p sane is _ free covered => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_stays r (.inl rfl) ok sane is free covered⟩

theorem liquidate_covered : CoveredStep IxOp.liquidate :=
  ⟨_, Percolator.Core.itself, fun d ok dex p sane is _ free covered => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_stays r (.inr rfl) ok sane is free covered⟩

/-! ### Clearing a position that is dead or under its floor, and a claim -/

theorem clear_covered : CoveredBut IxOp.clearDeadLeg :=
  ⟨_, Percolator.Core.itself, fun d ok dex p sane is _ _ _ => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have isMkt := (Proofs.ClearPosition.onlyIf.1 r ok).2.2.2.1
    by_cases m : p ∈ [r.mkt.key, r.pfl.key]
    case neg =>
      exact fun l listed active live _ =>
        Stays.account (r.after_of_onlyChanges ok (Proofs.ClearPosition.only r ok) m) l listed active live
    rcases List.mem_cons.mp m with first | m
    · exact absurd first (not_size is isMkt.2.2.1 sizes.2.1)
    rw [List.mem_singleton.mp m] at is ⊢
    have sameDex : r.dex = dex := is.2.2.2
    obtain ⟨⟨gone, dead, free, -⟩, -⟩ := Proofs.ClearPosition.closesOnePosition r ⟨ok, sameDex ▸ sane⟩
    intro l listed active live above
    obtain ⟨member, -⟩ := List.mem_filter.mp listed
    refine ⟨l, (free.2.2 l).mpr (.inl ⟨member, fun id => ?_⟩), rfl, rfl, rfl⟩
    obtain ⟨-, -, held, at_, -, settled, state⟩ := dead
    obtain rfl : l = gone := one_of (sane.2.1 _ is).2.2.1 member held id
    have market : marketAt d.c l.market = r.m := by
      rw [at_]
      rfl
    unfold Headline.AloneUnderFloor at above
    rw [market] at active live above
    rcases state with down | ⟨-, none_ | ⟨low, -⟩⟩
    · exact absurd (active.symm.trans down) (by decide)
    · exact live none_
    · exact above ⟨settled, low⟩⟩

open Percolator.Core.Audit.Resolve in
theorem claim_covered : CoveredStep IxOp.claimResolved :=
  ⟨_, Percolator.Core.itself, fun d ok dex p _ is _ _ _ => by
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

/-! ### Every row -/

/-- A row that needs no exception. -/
theorem CoveredStep.but {op : UInt8} (all : CoveredStep op) : CoveredBut op := by
  obtain ⟨run, routes, each⟩ := all
  exact ⟨run, routes, fun d ok dex p sane is alone free covered l listed active live _ =>
    each d ok dex p sane is alone free covered l listed active live⟩

/-- A new row of the table makes this fail until it has its own. -/
theorem coveredSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, CoveredBut op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact clear_covered
    | refine CoveredStep.but ?_
  all_goals first
    | exact initDex_covered
    | exact createMarket_covered
    | exact price_covered
    | exact newPfl_covered
    | exact deposit_covered .portfolio
    | exact withdraw_covered
    | exact deposit_covered .insurance
    | exact potPayout_covered .insurance
    | exact refresh_covered
    | exact ⟨_, Percolator.Core.itself, TradeSignedAttempts.laterRows.covered⟩
    | exact liquidate_covered
    | exact windDown_covered
    | exact ⟨_, Percolator.Core.itself, TakeoverAttempts.laterRows.covered⟩
    | exact resolve_covered
    | exact claim_covered
    | exact closePortfolio_covered
    | exact claimReward_covered
    | exact matcher_covered
    | exact ⟨_, Percolator.Core.itself, TradeWithMatcherAttempts.laterRows.covered⟩
    | exact deposit_covered .buffer
    | exact potPayout_covered .buffer
    | exact closeMarket_covered

/-- **Headline 1a**, for the table as it is. -/
theorem nobodyTakesWhatIsCovered : Audit.Headline.NobodyTakesWhatIsCovered := by
  intro dep dex p c c' metas sg call is unsigned alone free covered
  obtain ⟨entry, sane, data, calls, step⟩ := call
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  obtain ⟨long, listed⟩ := Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran
  obtain ⟨run, routed, each⟩ := coveredSteps _ listed
  cases step with
  | ours policy signed _ unlinked done recorded =>
    rename_i cpi linked returns post _
    let d : Attempt run (byteArrayRead data 0) 0 :=
      ⟨c, dep.progId, sg, data, metas, cpi, linked, returns, Nat.zero_le _, bounds, ⟨long, rfl⟩, policy, unlinked⟩
    have ok : d.ok := ⟨post, (routed _ _ _ _ _ d.start d.fits rfl long rfl).symm.trans (entry ▸ done)⟩
    have after : d.committed = commitIx c metas sg post := by
      unfold Attempt.committed
      rw [(routed _ _ _ _ _ d.start d.fits rfl long rfl).symm.trans (entry ▸ done)]
    have stays := each d ok dex p sane is ⟨unsigned, alone⟩ free covered
    intro l listed_ active live above
    obtain ⟨l', now, same⟩ := stays l listed_ active live above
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

end Percolator.Core.Proofs.Covered
