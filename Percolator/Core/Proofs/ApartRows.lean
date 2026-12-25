import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.ApartStep
import Percolator.Core.Proofs.MarketRows

/-! # `ApartOpStep` for every row of the table, and the two sentences -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Apart

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never Percolator.Core.Proofs.Booked

private theorem sizes : Rec.Dex.size.toNat ≠ 165 ∧ Rec.Market.size.toNat ≠ 165 ∧
    Rec.Portfolio.accountSize.toNat ≠ 165 := by decide

/-- A market of `x`, before and after. -/
private theorem market {x k : Pubkey} {c c' : Chain} (was : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (is : (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat) (dex : (marketAt c k).dex = x)
    (dex' : (marketAt c' k).dex = x) : Kind x c c' k :=
  .inr ⟨was ▸ sizes.2.1, .market was dex, .market is dex'⟩

private theorem portfolio {x k : Pubkey} {c c' : Chain}
    (was : (c.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat)
    (is : (c'.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat) (dex : (portfolioAt c k).dex = x)
    (dex' : (portfolioAt c' k).dex = x) : Kind x c c' k :=
  .inr ⟨was ▸ sizes.2.2, .portfolio was dex, .portfolio is dex'⟩

/-! ### New accounts -/

theorem initDex : ApartOpStep IxOp.initDex :=
  of_attempts Percolator.Core.itself fun dep run g => by
    let d : Audit.InitDex.Call := { run with enough := Nat.le_of_eq (Proofs.InitDex.exact_count run g.ok).symm }
    have ok : d.ok := g.ok
    obtain ⟨made, -, -⟩ := Proofs.InitDex.vaultIsNew d ok
    obtain ⟨-, isNew, -⟩ := Proofs.InitDex.dexAsAsked d ok
    obtain ⟨-, -, -, -, size, -⟩ := Proofs.InitDex.dexWritten d ok
    have there : d.committed.acctOrEmpty d.dex.key = d.after.acctOrEmpty d.dex.key := (d.after_survivor ok isNew.1).symm
    have each : ∀ k, Kind d.dex.key d.c d.committed k := by
      refine kinds [d.dex.key, d.payer.key, d.vault.key] (Proofs.InitDex.nothingElse d ok).1 fun k m => ?_
      by_cases isDex : k = d.dex.key
      · subst isDex
        refine .inr ⟨size ▸ sizes.1, .blank (Proofs.InitDex.wasBlank d ok), .dex ?_⟩
        rw [there]
        exact isNew.2.2.1
      by_cases payer : k = d.payer.key
      · subst payer
        exact .inl ⟨by rw [made.payerKept], by rw [made.payerKept]⟩
      have vault : k = d.vault.key := by simpa [isDex, payer] using m
      subst vault
      have none_ : (d.c.acctOrEmpty d.vault.key).data.size = 0 := made.unused.2
      refine .inr ⟨none_ ▸ by decide, .none (.inr none_), .none (.inl ?_)⟩
      have now := made.there
      unfold Chain.acctOrEmpty
      rw [now]
      rfl
    exact row_of_kinds g.money (of_kinds each).1 (of_kinds (pid := dep.progId) each).2

open Percolator.Core.Audit.CreateMarket in
theorem createMarket : ApartOpStep IxOp.createMarket :=
  of_each Percolator.Core.itself fun d ok _ => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := (Proofs.CreateMarket.works call).mp done
    obtain ⟨-, record, now⟩ := Proofs.CreateMarket.exactlyAsAsked call done
    obtain ⟨only, -, dexData, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine of_kinds (x := call.dex.key) (kinds [call.dex.key, call.market.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact .inr ⟨isDex.2.2.1 ▸ sizes.1, .dex isDex.2.2.1, .dex (dexData.2.2.trans isDex.2.2.1)⟩
    · refine .inr ⟨unused.2.2.1 ▸ sizes.2.1, .blank unused.2.2.2, .market record.2.2.1 ?_⟩
      change call.market.after.dex = call.dex.key
      rw [now]

open Percolator.Core.Audit.Cranks in
theorem newPfl : ApartOpStep IxOp.initPortfolio :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, size, unused, -⟩ := (init_works call).mp done
    obtain ⟨now, -, record, -, only⟩ := init_effect call done
    refine of_kinds (x := call.dex.key) (kinds [call.pfl.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_)
    obtain rfl := List.mem_singleton.mp m
    refine .inr ⟨size ▸ sizes.2.2, .blank unused, .portfolio record.2.2.1 ?_⟩
    change call.pfl.after.dex = call.dex.key
    rw [now]

/-! ### One market, or one portfolio -/

open Percolator.Core.Audit.Cranks in
theorem price : ApartOpStep IxOp.updateOracle :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := ((price_works call).mp done).2.2.2.2.2.1
    obtain ⟨now, -, is, only⟩ := price_effect call done
    refine of_kinds (x := call.mkt.before.dex) (kinds [call.mkt.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_)
    obtain rfl := List.mem_singleton.mp m
    exact market old.2.2.1 is.2.2.1 rfl (congrArg (·.dex) now)

open Percolator.Core.Audit.Cranks in
theorem windDown : ApartOpStep IxOp.startWindDown :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := ((windDown_works call).mp done).2.2.2.1
    obtain ⟨now, -, is, only⟩ := windDown_effect call done
    refine of_kinds (x := call.mkt.before.dex) (kinds [call.mkt.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_)
    obtain rfl := List.mem_singleton.mp m
    exact market old.2.2.1 is.2.2.1 rfl (congrArg (·.dex) now)

open Percolator.Core.Audit.Resolve in
private theorem handOn_dex (m : Rec.Market) : (settled m).dex = m.dex := by
  unfold settled handOn
  simp only [apply_ite Rec.Market.dex, ite_self]

open Percolator.Core.Audit.Resolve in
theorem resolve : ApartOpStep IxOp.resolveMarket :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (resolve_onlyIf call done).2.2.2.1
    obtain ⟨now, -, is, only⟩ := resolve_effect call done
    refine of_kinds (x := call.mkt.before.dex) (kinds [call.mkt.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_)
    obtain rfl := List.mem_singleton.mp m
    exact market old.2.2.1 is.2.2.1 rfl ((congrArg (·.dex) now).trans (handOn_dex _))

open Percolator.Core.Audit.Resolve in
theorem claim : ApartOpStep IxOp.claimResolved :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, oldM, oldP, home, -⟩ := claim_onlyIf call done
    obtain ⟨pflNow, mktNow, -, -, -, -, mktRec, pflRec, only⟩ := claim_effect call done
    refine of_kinds (x := call.mkt.before.dex) (kinds [call.mkt.key, call.pfl.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact market oldM.2.2.1 mktRec.2.2.1 rfl ((congrArg (·.dex) mktNow).trans (handOn_dex _))
    · exact portfolio oldP.2.2.1 pflRec.2.2.1 home ((congrArg (·.dex) pflNow).trans home)

open Percolator.Core.Audit.OwnerOps in
theorem matcher : ApartOpStep IxOp.setPortfolioMatcher :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨now, -, -, is, only⟩ := matcher_effect call done
    refine of_kinds (x := call.pfl.before.dex) (kinds [call.pfl.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_)
    obtain rfl := List.mem_singleton.mp m
    exact portfolio old.2.2.1 is.2.2.1 rfl (congrArg (·.dex) now)

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio : ApartOpStep IxOp.closeAccount :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (portfolio_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨closed, paid, -, only⟩ := portfolio_closed call done
    refine of_kinds (x := call.pfl.before.dex) (kinds [call.pfl.key, call.owner.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact .inr ⟨old.2.2.1 ▸ sizes.2.2, .portfolio old.2.2.1 rfl,
        .none (.inr (gone call done _ closed.2.1 closed.2.2).1)⟩
    · exact .inl ⟨congrArg (·.data) paid, congrArg (·.owner) paid⟩

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket : ApartOpStep IxOp.closeMarket :=
  of_each Percolator.Core.itself fun d ok _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (market_onlyIf call done).2.2.2.2.2.1
    obtain ⟨closed, paid, -, only⟩ := market_closed call done
    refine of_kinds (x := call.mkt.before.dex) (kinds [call.mkt.key, call.dest.key]
      (fun k out => call.after_of_onlyChanges done only out) fun k m => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact .inr ⟨old.2.2.1 ▸ sizes.2.1, .market old.2.2.1 rfl,
        .none (.inr (gone call done _ closed.2.1 closed.2.2).1)⟩
    · exact .inl ⟨congrArg (·.data) paid, congrArg (·.owner) paid⟩

/-! ### A portfolio and its markets -/

theorem portfolio_kinds {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (sane : ∀ dex, Sane r.c r.pid dex) : ∀ k, Kind r.dex.key r.c r.after k := by
  have happ : r.Happened := ⟨ok, sane _⟩
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  have isP := whole.2.1
  refine kinds (r.portfolio.key :: r.markets.map (·.key))
    (fun k out => r.after_of_onlyChanges ok only out) fun k m => ?_
  rcases List.mem_cons.mp m with rfl | listed
  · have now := (Proofs.PortfolioSane.portfolio_iff which happ r.portfolio.key).mpr isP
    exact portfolio isP.2.1 now.2.1 isP.2.2.2 now.2.2.2
  · obtain ⟨l, inside, rfl⟩ := List.mem_map.mp (whole.2.2.1.mem_iff.mp listed)
    have was : MarketOf r.c r.pid r.dex.key l.market := ((happ.2.2.1 _ isP).2.2.2 l inside).1
    have now := (Proofs.PortfolioSane.market_iff which happ l.market).mpr was
    exact market was.2.1 now.2.1 was.2.2.2 now.2.2.2

theorem refresh : ApartOpStep IxOp.refreshLeg :=
  of_each Percolator.Core.itself fun d ok sane => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact of_kinds (portfolio_kinds r (.inl rfl) ok sane)

theorem liquidate : ApartOpStep IxOp.liquidate :=
  of_each Percolator.Core.itself fun d ok sane => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact of_kinds (portfolio_kinds r (.inr rfl) ok sane)

theorem clear : ApartOpStep IxOp.clearDeadLeg :=
  of_attempts Percolator.Core.itself fun dep d g => by
    have sane := g.sane
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d g.ok).symm }
    have happened : r.Happened := ⟨g.ok, sane _⟩
    have isPfl := Proofs.ClearPosition.is_portfolio r g.ok
    have same : ∀ k, d.committed.acctOrEmpty k = r.after.acctOrEmpty k := Proofs.ClearPosition.committed_same r g.ok
    obtain ⟨⟨l, only, -⟩, -, isMkt, isPfl', -, -, rest, -⟩ := Proofs.ClearPosition.closesOnePosition r happened
    have each : ∀ k, Kind r.dex d.c d.committed k := by
      refine kinds [r.mkt.key, r.pfl.key] rest fun k m => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · refine market only.2.1.2.1 (same r.mkt.key ▸ isMkt.2.1) only.2.1.2.2.2 ?_
        unfold marketAt
        rw [same]
        exact isMkt.2.2.2
      · refine portfolio isPfl.2.1 (same r.pfl.key ▸ isPfl'.2.1) isPfl.2.2.2 ?_
        unfold portfolioAt
        rw [same]
        exact isPfl'.2.2.2
    exact row_of_kinds g.money (of_kinds each).1 (of_kinds (pid := dep.progId) each).2

/-! ### Payments -/

theorem deposit (kind : Audit.PayIn.Goal) :
    ApartOpStep kind.op :=
  of_attempts Percolator.Core.itself fun dep d g => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d g.ok).symm }
    have done : call.ok := g.ok
    obtain ⟨-, -, -, -, -, -, -, takes, -, vaultIs, -⟩ := Audit.PayIn.allowedOfOk kind call done
    obtain ⟨-, -, taken, -⟩ := Audit.PayIn.goalGetsIt kind call done
    have only := (Audit.PayIn.nothingElseChanges kind call done).1
    have moved := (Audit.PayIn.tokensArrive kind call done).2.2.2
    obtain ⟨was, dexOld, -⟩ := (Audit.PayIn.takes_iff ..).mp takes
    obtain ⟨now, dexNew, -⟩ := (Audit.PayIn.takes_iff ..).mp taken
    have there : call.committed.acctOrEmpty call.goal.key = call.after.acctOrEmpty call.goal.key :=
      (call.after_survivor done now.1).symm
    have home : Home call.dex.key call.c call.goal.key ∧ Home call.dex.key call.after call.goal.key := by
      cases kind
      · exact ⟨.portfolio was.2.2.1 dexOld, .portfolio now.2.2.1 dexNew⟩
      all_goals exact ⟨.market was.2.2.1 dexOld, .market now.2.2.1 dexNew⟩
    exact row_of_payment (record := call.goal.key) moved only home.1 (home.2.of_eq there) (falls_never moved vaultIs)

/-- The account in position `i` of a call. -/
private theorem listed {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) {R : Type}
    (i : Fin n) (read : ByteArray → R) : (d.account i read).key ∈ d.metas.map (·.key) :=
  List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩

private theorem taken {a b : UInt64} (enough : b ≤ a) : a.toNat - (a - b).toNat = b.toNat := by
  have := UInt64.le_iff_toNat_le.mp enough
  rw [UInt64.toNat_sub_of_le _ _ enough]
  omega

private theorem signed_market {c c' : Chain} {pid x k : Pubkey} {sg : List Pubkey} (is : MarketOf c pid x k)
    {amount : UInt64}
    (paid : ((marketNow c k).insuranceAuth ∈ sg ∧
        amount.toNat ≤ (marketNow c k).insurance.toNat - (marketNow c' k).insurance.toNat) ∨
      ((marketNow c k).bufferAuth ∈ sg ∧
        amount.toNat ≤ (marketNow c k).buffer.toNat - (marketNow c' k).buffer.toNat) ∨
      ((marketNow c k).rewardRecipient ∈ sg ∧
        amount.toNat ≤ (marketNow c k).rewardAccrued.toNat - (marketNow c' k).rewardAccrued.toNat)) :
    amount.toNat ≤ signedAway c c' pid x sg k := by
  have no : ¬ PortfolioOf c pid x k := fun p => absurd (is.2.1.symm.trans p.2.1) (by decide)
  unfold signedAway
  rw [ite_eq_right no, ite_eq_left is]
  rcases paid with ⟨signs, enough⟩ | ⟨signs, enough⟩ | ⟨signs, enough⟩
  all_goals
    simp only [signs, ↓reduceIte]
    omega

theorem potPayout (pot : Audit.PotPayout.Pot) :
    ApartOpStep pot.op :=
  of_attempts Percolator.Core.itself fun dep d g => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d g.ok).symm }
    have done : call.ok := g.ok
    obtain ⟨-, -, -, -, -, -, -, isMkt, mine, key, signs, -, vaultIs, -, -, -, -, -, enough⟩ :=
      Audit.PotPayout.onlyIf.1 pot call done
    have moved := (Audit.PotPayout.tokensArrive pot call done).2.2
    have only := (Audit.PotPayout.nothingElseChanges pot call done).1
    obtain ⟨pays, -, is⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    have there : call.committed.acctOrEmpty call.mkt.key = call.after.acctOrEmpty call.mkt.key :=
      (call.after_survivor done is.1).symm
    have dexNew : call.mkt.after.dex = call.dex.key := by
      rw [pays]
      cases pot
      all_goals exact mine
    have now : marketNow call.committed call.mkt.key = pot.take call.mkt.before call.amount := by
      unfold marketNow
      rw [there]
      exact pays
    have old : MarketOf call.c dep.progId call.dex.key call.mkt.key :=
      ⟨isMkt.2.1.trans g.pid, isMkt.2.2.1, isMkt.2.2.2, mine⟩
    have after : Home call.dex.key call.after call.mkt.key := .market is.2.2.1 dexNew
    change RowStep dep call.metas call.sg call.c call.committed
    refine row_of_payment (x := call.dex.key) (record := call.mkt.key) moved (fun k out => only k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
        exact ⟨out.1, out.2.2, out.2.1⟩)) (.market isMkt.2.2.1 mine) (after.of_eq there)
      (falls_by moved vaultIs (listed call _ _) (signed_market old ?_))
    have mayTake : pot.key call.mkt.before ∈ call.sg := by
      rw [key]
      exact signs
    rw [now]
    cases pot
    · exact .inl ⟨mayTake, Nat.le_of_eq (taken enough).symm⟩
    · exact .inr (.inl ⟨mayTake, Nat.le_of_eq (taken enough).symm⟩)

theorem claimReward : ApartOpStep IxOp.claimReward :=
  of_attempts Percolator.Core.itself fun dep d g => by
    let call : Audit.ClaimReward.Call := { d with enough := Nat.le_of_eq (Audit.ClaimReward.exactCount d g.ok).symm }
    have done : call.ok := g.ok
    obtain ⟨-, -, -, -, -, -, -, isMkt, mine, key, signs, -, vaultIs, -, -, -, -, -, enough⟩ :=
      Audit.ClaimReward.onlyIf.1 call done
    have moved := (Audit.ClaimReward.tokensArrive call done).2.2
    have only := (Audit.ClaimReward.nothingElseChanges call done).1
    obtain ⟨pays, -, is⟩ := Audit.ClaimReward.onlyTheRewardPays call done
    have there : call.committed.acctOrEmpty call.mkt.key = call.after.acctOrEmpty call.mkt.key :=
      (call.after_survivor done is.1).symm
    have now : marketNow call.committed call.mkt.key =
        { call.mkt.before with rewardAccrued := call.mkt.before.rewardAccrued - call.amount } := by
      unfold marketNow
      rw [there]
      exact pays
    have old : MarketOf call.c dep.progId call.dex.key call.mkt.key :=
      ⟨isMkt.2.1.trans g.pid, isMkt.2.2.1, isMkt.2.2.2, mine⟩
    have after : Home call.dex.key call.after call.mkt.key := .market is.2.2.1 ((congrArg (·.dex) pays).trans mine)
    change RowStep dep call.metas call.sg call.c call.committed
    refine row_of_payment (x := call.dex.key) (record := call.mkt.key) moved (fun k out => only k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
        exact ⟨out.1, out.2.2, out.2.1⟩)) (.market isMkt.2.2.1 mine) (after.of_eq there)
      (falls_by moved vaultIs (listed call _ _) (signed_market old ?_))
    rw [now]
    exact .inr (.inr ⟨key ▸ signs, Nat.le_of_eq (taken enough).symm⟩)

theorem withdraw : ApartOpStep IxOp.withdrawCollateral :=
  of_attempts Percolator.Core.itself fun dep d g => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d g.ok }
    have done : call.ok := g.ok
    have p := Proofs.Withdraw.did done
    obtain ⟨pays, stays, -⟩ := Proofs.Withdraw.yourFreeMoneyPays call done
    have was := p.isPortfolio
    have live : (call.after.acctOrEmpty call.pfl.key).lamports ≠ 0 := by
      change call.pfl.new.lamports ≠ 0
      rw [stays.2.1]
      exact stays.1
    have there : call.committed.acctOrEmpty call.pfl.key = call.after.acctOrEmpty call.pfl.key :=
      (call.after_survivor done live).symm
    have dexNew : call.pfl.after.dex = call.dex.key := (congrArg (·.dex) pays).trans p.linked.dexIs
    have old : PortfolioOf call.c dep.progId call.dex.key call.pfl.key :=
      ⟨was.2.1.trans g.pid, was.2.2.1, was.2.2.2, p.linked.dexIs⟩
    have after : Home call.dex.key call.after call.pfl.key := .portfolio (stays.2.2.trans was.2.2.1) dexNew
    change RowStep dep call.metas call.sg call.c call.committed
    refine row_of_payment (x := call.dex.key) (record := call.pfl.key) p.paid (fun k out => p.only k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
        exact ⟨out.1, out.2.2, out.2.1⟩)) (.portfolio was.2.2.1 p.linked.dexIs) (after.of_eq there)
      (falls_by (record := call.pfl.key) p.paid p.linked.vaultIs.symm (listed call _ _) ?_)
    have now : PortfolioOf call.committed dep.progId call.dex.key call.pfl.key := by
      have owner : call.pfl.new.owner = call.pid := by
        rw [stays.2.1]
        exact was.2.1
      unfold PortfolioOf portfolioAt
      rw [there]
      exact ⟨owner.trans g.pid, stays.2.2.trans was.2.2.1,
        Proofs.Withdraw.capital_marker (p.pflAfter done) was.2.2.2, dexNew⟩
    have signs : (portfolioNow call.c call.pfl.key).owner ∈ call.sg := by
      have owner : (portfolioNow call.c call.pfl.key).owner = call.owner.key := p.linked.ownerIs
      exact owner ▸ p.signed
    have less : portfolioAt call.committed call.pfl.key =
        { call.pfl.before with capital := call.pfl.before.capital - call.amount } := by
      unfold portfolioAt
      rw [there]
      exact pays
    change call.amount.toNat ≤ _
    unfold signedAway
    rw [ite_eq_left old, ite_eq_left signs, owedBy_portfolio old, owedBy_portfolio now, ite_eq_left rfl,
      ite_eq_left rfl, less]
    have away := taken p.amounts.1
    change call.amount.toNat ≤ call.pfl.before.capital.toNat + call.pfl.before.totalLockedMm.toNat -
      ((call.pfl.before.capital - call.amount).toNat + call.pfl.before.totalLockedMm.toNat)
    omega

/-! ### Every row, and every first byte -/

/-- A new row of the table makes this fail until it has its own. -/
theorem apartOpStep_all : ∀ op ∈ Percolator.Core.rows.map Prod.fst, ApartOpStep op := by
  intro op listed
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact initDex
    | exact createMarket
    | exact price
    | exact newPfl
    | exact deposit .portfolio
    | exact withdraw
    | exact deposit .insurance
    | exact potPayout .insurance
    | exact refresh
    | exact TradeSignedAttempts.laterRows.apart
    | exact liquidate
    | exact clear
    | exact windDown
    | exact TakeoverAttempts.laterRows.apart
    | exact resolve
    | exact claim
    | exact closePortfolio
    | exact claimReward
    | exact matcher
    | exact TradeWithMatcherAttempts.laterRows.apart
    | exact deposit .buffer
    | exact potPayout .buffer
    | exact closeMarket

end Percolator.Core.Proofs.Apart

namespace Percolator.Core.Proofs.Never

/-- **Two DEXes have nothing to do with each other.** -/
theorem dexesAreApart : Audit.Never.DexesAreApart := Apart.dexesAreApart Apart.apartOpStep_all

/-- **A vault falls only by what signers took out.** -/
theorem vaultFallsOnlyForSigners : Audit.Never.VaultFallsOnlyForSigners :=
  Apart.vaultFallsOnlyForSigners Apart.apartOpStep_all

end Percolator.Core.Proofs.Never

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Apart."
