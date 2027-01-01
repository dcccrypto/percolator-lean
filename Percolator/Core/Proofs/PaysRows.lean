import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.PaysStep
import Percolator.Core.Proofs.MarketRows
import Percolator.Core.Proofs.PortfolioRan
import Percolator.Core.Proofs.ClearPositionFacts
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.PortfolioSteps

/-! # Every row of the table pays only its own (`PaysOpStep`) -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Pays

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- What a market holds. -/
def pots (m : Rec.Market) : Nat :=
  m.realizedPool.toNat + m.crossMarginBuffer.toNat + m.rewardAccrued.toNat + m.bankruptcyBuffer.toNat

theorem owed_market {c : Chain} {pid dex k : Pubkey} (is : MarketOf c pid dex k) :
    owedBy c pid dex k = pots (marketAt c k) := by
  unfold owedBy pots
  simp only [ite_eq_left is]

/-- The data and the owner decide what an account records. -/
theorem owed_same {c c' : Chain} {pid dex k : Pubkey} (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner) : owedBy c' pid dex k = owedBy c pid dex k := by
  have market : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  have portfolio : portfolioAt c' k = portfolioAt c k := by
    unfold portfolioAt
    rw [data]
  have isM : MarketOf c' pid dex k = MarketOf c pid dex k := by
    unfold MarketOf
    rw [market, data, owner]
  have isP : PortfolioOf c' pid dex k = PortfolioOf c pid dex k := by
    unfold PortfolioOf
    rw [portfolio, data, owner]
  unfold owedBy
  simp only [market, portfolio, isM, isP]

/-- A market that keeps its kind and its DEX, and holds no less. -/
theorem owed_le {c c' : Chain} {pid dex k : Pubkey} (was : MarketOf c pid dex k)
    (owner : (c'.acctOrEmpty k).owner = pid) (size : (c'.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (c'.acctOrEmpty k).data 0 = Rec.Market.marker)
    (dex' : (marketAt c' k).dex = (marketAt c k).dex) (more : pots (marketAt c k) ≤ pots (marketAt c' k)) :
    owedBy c pid dex k ≤ owedBy c' pid dex k := by
  rw [owed_market was, owed_market (c := c') ⟨owner, size, marker, dex'.trans was.2.2.2⟩]
  exact more

private theorem no_market {c : Chain} {pid dex k : Pubkey} (is : MarketOf c pid dex k) {n : Nat}
    (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Market.size.toNat) : False :=
  other (size.symm.trans is.2.1)

/-- A market that the instruction leaves at its place with no less money. -/
private theorem kept_le {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {dex k : Pubkey} (was : MarketOf d.c d.pid dex k) (owner : (d.after.acctOrEmpty k).owner = d.pid)
    (size : (d.after.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (d.after.acctOrEmpty k).data 0 = Rec.Market.marker)
    (dex' : (marketAt d.after k).dex = (marketAt d.c k).dex)
    (more : pots (marketAt d.c k) ≤ pots (marketAt d.after k)) :
    owedBy d.c d.pid dex k ≤ owedBy d.committed d.pid dex k := by
  have eq := committed_after ok (k := k) (by rw [size]; decide)
  refine Nat.le_trans (owed_le was owner size marker dex' more) (Nat.le_of_eq ?_)
  exact owed_same (by rw [eq]) (by rw [eq])

/-- Only the accounts in `keys` change, and each market among them is paid for or holds no less. -/
private theorem of_keys {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n}
    {dex k : Pubkey} (keys : List Pubkey) (rest : d.OnlyChanges keys)
    (falls : owedBy d.committed d.pid dex k < owedBy d.c d.pid dex k)
    (each : k ∈ keys → owedBy d.c d.pid dex k ≤ owedBy d.committed d.pid dex k ∨
      Payee d.c d.pid dex k d.metas d.sg) : Payee d.c d.pid dex k d.metas d.sg := by
  by_cases mine : k ∈ keys
  · exact (each mine).elim (fun le => absurd falls (Nat.not_lt.mpr le)) id
  · have eq : d.committed.acctOrEmpty k = d.c.acctOrEmpty k := rest k mine
    have kept := owed_same (c := d.c) (c' := d.committed) (pid := d.pid) (dex := dex) (k := k) (by rw [eq])
      (by rw [eq])
    omega

/-! ### Rows that move no market's money down -/

theorem initDex_pays : PaysOpStep IxOp.initDex :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done k with same | ⟨before, -⟩
    · have data : (d.after.acctOrEmpty k).data = (d.c.acctOrEmpty k).data := congrArg (·.data) same
      have eq := committed_after ok (k := k) (by rw [data, is.2.1]; decide)
      have owner : (d.after.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner := congrArg (·.owner) same
      have kept := owed_same (c := d.c) (c' := d.committed) (pid := d.pid) (dex := dex) (k := k)
        (by rw [eq, data]) (by rw [eq, owner])
      omega
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_pays : PaysOpStep IxOp.createMarket :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := (Proofs.CreateMarket.works call).mp done
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine of_keys (d := d) [call.dex.key, call.market.key] only falls fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact (no_market is isDex.2.2.1 (by decide)).elim
    · have zero : (0 : UInt32) = Rec.Market.marker := unused.2.2.2.symm.trans is.2.2.1
      exact absurd zero (by decide)

open Percolator.Core.Audit.Cranks in
theorem price_pays : PaysOpStep IxOp.updateOracle :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨_, -, now, -, after, only⟩ := price_written call done
    refine of_keys (d := d) [call.mkt.key] only falls fun m => .inl ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
    refine kept_le ok is after.2.1 after.2.2.1 after.2.2.2 ?_ (Nat.le_of_eq ?_) <;> rw [eq, before, now]
    all_goals rfl

open Percolator.Core.Audit.Cranks in
theorem windDown_pays : PaysOpStep IxOp.startWindDown :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, after, only⟩ := windDown_effect call done
    refine of_keys (d := d) [call.mkt.key] only falls fun m => .inl ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
    refine kept_le ok is after.2.1 after.2.2.1 after.2.2.2 ?_ (Nat.le_of_eq ?_) <;> rw [eq, before, now]
    rfl

open Percolator.Core.Audit.Resolve in
theorem resolve_pays : PaysOpStep IxOp.resolveMarket :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have room := (resolve_onlyIf call done).2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨now, -, after, only⟩ := resolve_effect call done
    refine of_keys (d := d) [call.mkt.key] only falls fun m => .inl ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
    have moved : call.mkt.after.dex = call.mkt.before.dex := by
      rw [now]
      unfold settled handOn ResolveCall.resolved
      split <;> (try split) <;> rfl
    refine kept_le ok is after.2.1 after.2.2.1 after.2.2.2 (by rw [eq, before]; exact moved) (Nat.le_of_eq ?_)
    rw [eq, before, now]
    exact (settled_sum call.resolved room).symm

open Percolator.Core.Audit.Resolve in
theorem claim_pays : PaysOpStep IxOp.claimResolved :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, sameDex, -, within, active, market, -⟩ := claim_onlyIf call done
    obtain ⟨-, -, -, -, -, -, -, -, only⟩ := claim_effect call done
    refine of_keys (d := d) [call.mkt.key, call.pfl.key] only falls fun m => .inr ?_
    rcases List.mem_cons.mp m with first | m
    · -- the gain of a position of the portfolio in the call
      have mktDex : call.mkt.before.dex = dex := by
        rw [first] at is
        exact is.2.2.2
      have held : call.mkt.key ∈ marketKeys d.c call.pfl.key := by
        refine List.mem_map.mpr ⟨call.leg, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨call.index, ?_, rfl⟩, ?_⟩, market⟩
        · exact List.mem_range.mpr within
        · exact decide_eq_true active
      have second : 1 < d.metas.length := by
        rw [count]
        decide
      have isP : PortfolioOf d.c d.pid dex call.pfl.key :=
        ⟨oldP.2.1, oldP.2.2.1, oldP.2.2.2, sameDex.trans mktDex⟩
      exact .inl ⟨d.metas[1], List.getElem_mem second, isP, first ▸ held⟩
    · rw [List.mem_singleton.mp m] at is
      exact (no_market is oldP.2.2.1 (by decide)).elim

/-! ### Calls about portfolios only -/

open Percolator.Core.Audit.Cranks in
theorem newPfl_pays : PaysOpStep IxOp.initPortfolio :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, unused, -⟩ := (init_works call).mp done
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine of_keys (d := d) [call.pfl.key] only falls fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have zero : (0 : UInt32) = Rec.Market.marker := unused.symm.trans is.2.2.1
    exact absurd zero (by decide)

open Percolator.Core.Audit.OwnerOps in
theorem matcher_pays : PaysOpStep IxOp.setPortfolioMatcher :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call done
    refine of_keys (d := d) [call.pfl.key] only falls fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    exact (no_market is old.2.2.1 (by decide)).elim

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_pays : PaysOpStep IxOp.closeAccount :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (portfolio_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine of_keys (d := d) [call.pfl.key, call.owner.key] only falls fun m => .inl ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first] at is
      exact (no_market is old.2.2.1 (by decide)).elim
    · rw [List.mem_singleton.mp m] at is ⊢
      have data : (d.after.acctOrEmpty call.owner.key).data = (d.c.acctOrEmpty call.owner.key).data :=
        congrArg (·.data) paid
      have eq := committed_after ok (k := call.owner.key) (by rw [data, is.2.1]; decide)
      have owner : (d.after.acctOrEmpty call.owner.key).owner = (d.c.acctOrEmpty call.owner.key).owner :=
        congrArg (·.owner) paid
      exact Nat.le_of_eq (owed_same (c := d.c) (by rw [eq, data]) (by rw [eq, owner])).symm

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied_pays : PaysOpStep IxOp.closeEmptied :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (CloseEmptiedText.onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := CloseEmptiedText.closed call done
    refine of_keys (d := d) [call.pfl.key, call.taker.key] only falls fun m => .inl ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first] at is
      exact (no_market is old.2.2.1 (by decide)).elim
    · rw [List.mem_singleton.mp m] at is ⊢
      have data : (d.after.acctOrEmpty call.taker.key).data = (d.c.acctOrEmpty call.taker.key).data :=
        congrArg (·.data) paid
      have eq := committed_after ok (k := call.taker.key) (by rw [data, is.2.1]; decide)
      have owner : (d.after.acctOrEmpty call.taker.key).owner = (d.c.acctOrEmpty call.taker.key).owner :=
        congrArg (·.owner) paid
      exact Nat.le_of_eq (owed_same (c := d.c) (by rw [eq, data]) (by rw [eq, owner])).symm

open Percolator.Core.Audit.OwnerOps in
/-- Only a market with nothing in it closes. -/
theorem closeMarket_pays : PaysOpStep IxOp.closeMarket :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, pool, ins, buf, reward, -⟩ := market_onlyIf call done
    obtain ⟨-, paid, -, only⟩ := market_closed call done
    refine of_keys (d := d) [call.mkt.key, call.dest.key] only falls fun m => .inl ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first] at is ⊢
      rw [owed_market is]
      have p : (marketAt d.c call.mkt.key).realizedPool = 0 := pool
      have i : (marketAt d.c call.mkt.key).crossMarginBuffer = 0 := ins
      have b : (marketAt d.c call.mkt.key).bankruptcyBuffer = 0 := buf
      have r : (marketAt d.c call.mkt.key).rewardAccrued = 0 := reward
      unfold pots
      rw [p, i, b, r]
      exact Nat.zero_le _
    · rw [List.mem_singleton.mp m] at is ⊢
      have data : (d.after.acctOrEmpty call.dest.key).data = (d.c.acctOrEmpty call.dest.key).data :=
        congrArg (·.data) paid
      have eq := committed_after ok (k := call.dest.key) (by rw [data, is.2.1]; decide)
      have owner : (d.after.acctOrEmpty call.dest.key).owner = (d.c.acctOrEmpty call.dest.key).owner :=
        congrArg (·.owner) paid
      exact Nat.le_of_eq (owed_same (c := d.c) (by rw [eq, data]) (by rw [eq, owner])).symm

/-! ### Clearing a dead position -/

theorem clear_pays : PaysOpStep IxOp.clearDeadLeg :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have isPfl := Proofs.ClearPosition.is_portfolio r ok
    refine of_keys (d := d) [r.mkt.key, r.pfl.key] (Proofs.ClearPosition.only r ok) falls fun m => .inl ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first] at is ⊢
      have same : d.committed.acctOrEmpty r.mkt.key = r.after.acctOrEmpty r.mkt.key :=
        Proofs.ClearPosition.committed_same r ok _
      obtain ⟨market, counts⟩ := Proofs.ClearPosition.market_after r ok
      rw [owed_same (c := r.after) (c' := d.committed) (congrArg (·.data) same) (congrArg (·.owner) same)]
      refine owed_le is market.1 market.2.1 market.2.2.1 (market.2.2.2.trans rfl) (Nat.le_of_eq ?_)
      change _ = pots r.m'
      rw [counts]
      rfl
    · rw [List.mem_singleton.mp m] at is
      exact (no_market is isPfl.2.1 (by decide)).elim

/-! ### Payments -/

theorem deposit_pays (kind : Audit.PayIn.Goal) : PaysOpStep kind.op :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    have allowed := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨-, -, -, -, -, -, -, takes, -, -, -, -, -, -, -, fits⟩ := allowed
    obtain ⟨got, -, after, -⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    have moves := Audit.PayIn.tokensArrive kind call done
    refine of_keys (d := d) [call.goal.key, call.source.key, call.vault.key] only falls fun m => .inl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | rfl | rfl
    · rw [first] at is ⊢
      cases kind with
      | portfolio => exact (no_market is takes.1.2.2.1 (by decide)).elim
      | crossMarginBuffer =>
        have gained : marketAt d.after call.goal.key = { marketAt d.c call.goal.key with
            crossMarginBuffer := (marketAt d.c call.goal.key).crossMarginBuffer + call.amount } := got
        have room : (marketAt d.c call.goal.key).crossMarginBuffer.toNat + call.amount.toNat < 2 ^ 64 := fits
        refine kept_le ok is after.1.2.1 after.1.2.2.1 after.1.2.2.2 (by rw [gained]) ?_
        rw [gained]
        unfold pots
        dsimp only
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt room]
        omega
      | bankruptcyBuffer =>
        have gained : marketAt d.after call.goal.key = { marketAt d.c call.goal.key with
            bankruptcyBuffer := (marketAt d.c call.goal.key).bankruptcyBuffer + call.amount } := got
        have room : (marketAt d.c call.goal.key).bankruptcyBuffer.toNat + call.amount.toNat < 2 ^ 64 := fits
        refine kept_le ok is after.1.2.1 after.1.2.2.1 after.1.2.2.2 (by rw [gained]) ?_
        rw [gained]
        unfold pots
        dsimp only
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt room]
        omega
    · exact (no_market is moves.source.2.1 (by decide)).elim
    · exact (no_market is moves.destination.2.1 (by decide)).elim

open Percolator.Core.Audit.Withdraw in
theorem withdraw_pays : PaysOpStep IxOp.withdrawCollateral :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have p := Proofs.Withdraw.did done
    refine of_keys (d := d) [call.pfl.key, call.dest.key, call.vault.key] p.only falls fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact (no_market is p.isPortfolio.2.2.1 (by decide)).elim
    · exact (no_market is p.paid.destination.2.1 (by decide)).elim
    · exact (no_market is p.paid.source.2.1 (by decide)).elim

open Percolator.Core.Audit.PotPayout in
theorem potPayout_pays (pot : Audit.PotPayout.Pot) : PaysOpStep pot.op :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, key, signed, -⟩ := Audit.PotPayout.onlyIf.1 pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := Audit.PotPayout.tokensArrive pot call done
    refine of_keys (d := d) [call.mkt.key, call.dest.key, call.vault.key] only falls fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | rfl | rfl
    · refine .inr ?_
      rw [first]
      cases pot with
      | crossMarginBuffer =>
        have named : (marketAt d.c call.mkt.key).crossMarginBufferAuth = call.auth.key := key
        refine .inr (.inl ?_)
        rw [named]
        exact signed
      | bankruptcyBuffer =>
        have named : (marketAt d.c call.mkt.key).bankruptcyBufferAuth = call.auth.key := key
        refine .inr (.inr (.inl ?_))
        rw [named]
        exact signed
      | reward =>
        have named : (marketAt d.c call.mkt.key).rewardRecipient = call.auth.key := key
        refine .inr (.inr (.inr ?_))
        rw [named]
        exact signed
    · exact (no_market is moves.destination.2.1 (by decide)).elim
    · exact (no_market is moves.source.2.1 (by decide)).elim

/-! ### The refresh and mode 0: whatever moves in a market is for the portfolio in the call -/

/-- A market that the call was given is one of a position of its portfolio. The DEX of the portfolio is the
    market's, so the sanity of that DEX is all that is needed. -/
theorem portfolio_payee {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (dex k : Pubkey) (sane : Sane r.c r.pid dex) (is : MarketOf r.c r.pid dex k)
    (falls : owedBy r.committed r.pid dex k < owedBy r.c r.pid dex k) :
    Payee r.c r.pid dex k r.metas r.sg := by
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have facts : PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      ∀ a ∈ r.markets, (marketAt r.c a.key).dex = r.dex.key := by
    rcases which with h | h
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := (·.c)) (mk := fun _ next => next)
          Impl.PortfolioProgram.refresh.wellFormed r
        (Proofs.PortfolioRan.refresh_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.2.2⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := fun _ => 0) (mk :=
          Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0)) Impl.PortfolioProgram.closeBroken.wellFormed r
        (Proofs.PortfolioRan.close_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.2.2⟩
  refine of_keys (d := r) (r.portfolio.key :: r.markets.map (·.key)) only falls fun m => .inr ?_
  rcases List.mem_cons.mp m with first | listed
  · rw [first] at is
    exact (no_market is facts.1.2.1 (by decide)).elim
  obtain ⟨a, inside, rfl⟩ := List.mem_map.mp listed
  have same : r.dex.key = dex := (facts.2 a inside).symm.trans is.2.2.2
  have happ : r.Happened := ⟨ok, same ▸ sane⟩
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  have held : a.key ∈ marketKeys r.c r.portfolio.key := whole.2.2.1.mem_iff.mp listed
  have long : 1 < r.metas.length := by
    exact Nat.lt_of_lt_of_le (show 1 < PortfolioText.Accounts.count by decide) r.enough
  exact .inl ⟨r.metas[1], List.getElem_mem long, same ▸ facts.1, held⟩

theorem refresh_pays : PaysOpStep IxOp.refreshLeg :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_payee r (.inl rfl) ok dex k sane is falls

theorem liquidate_pays : PaysOpStep IxOp.liquidate :=
  of_handler Percolator.Core.itself fun d ok dex k sane is falls => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_payee r (.inr rfl) ok dex k sane is falls

end Percolator.Core.Proofs.Pays

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Pays."
