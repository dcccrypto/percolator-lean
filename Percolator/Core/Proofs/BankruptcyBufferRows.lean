import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.BankruptcyBufferStep
import Percolator.Core.Proofs.CrossMarginTotalRows

/-! # `BankruptcyBufferOpStep` for every row of the table, and 4a of the headline page -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.BankruptcyBuffer

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions

private theorem no_market {c : Chain} {pid dex k : Pubkey} {P : Prop} (is : MarketOf c pid dex k) {n : Nat}
    (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Market.size.toNat) : P :=
  absurd (size.symm.trans is.2.1) other

/-! ### Rows that leave the bankruptcy buffer of the market they write -/

open Percolator.Core.Audit.Cranks in
theorem price : BankruptcyBufferOpStep IxOp.updateOracle :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨_, -, now, -, -, only⟩ := price_written call done
    refine .of_keys (d := d) [call.mkt.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
    refine .committed ok (.of_le (Nat.le_of_eq ?_))
    rw [eq, before, now]
    rfl

open Percolator.Core.Audit.Cranks in
theorem windDown : BankruptcyBufferOpStep IxOp.startWindDown :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := windDown_effect call done
    refine .of_keys (d := d) [call.mkt.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = call.mkt.after := rfl
    have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
    refine .committed ok (.of_le (Nat.le_of_eq ?_))
    rw [eq, before, now]

/-! ### Resolving and claiming: a bankruptcy buffer without a key goes home, one with a key stays -/

open Percolator.Core.Audit.Resolve in
/-- What `settled` does to a resolved market: the status stays, and so does a bankruptcy buffer with a key. -/
private theorem settled_bankruptcyBuffer (m : Rec.Market) (resolved : m.status = STATUS_RESOLVED) :
    (settled m).status = STATUS_RESOLVED ∧ (m.bankruptcyBufferAuth ≠ Pubkey.zero →
        (settled m).bankruptcyBuffer = m.bankruptcyBuffer) := by
  unfold settled handOn looseToCrossMarginBuffer looseBankruptcyBuffer
  refine ⟨?_, fun key => ?_⟩
  · split
    · split <;> exact resolved
    · exact resolved
  · rw [ite_eq_right key]
    split
    · split <;> exact UInt64.sub_zero _
    · rfl

open Percolator.Core.Audit.Resolve in
private theorem of_settled {c c' : Chain} {pid dex k : Pubkey} {metas : List TxAccMeta} {m : Rec.Market}
    (now : marketAt c' k = settled m) (resolved : m.status = STATUS_RESOLVED)
    (bankruptcyBuffer : m.bankruptcyBuffer = (marketAt c k).bankruptcyBuffer) (auth : m.bankruptcyBufferAuth =
        (marketAt c k).bankruptcyBufferAuth) :
    Falls c c' pid dex k metas := by
  have s := settled_bankruptcyBuffer m resolved
  by_cases noKey : (marketAt c k).bankruptcyBufferAuth = Pubkey.zero
  · exact .home (now ▸ s.1) noKey
  · refine .of_le (Nat.le_of_eq ?_)
    rw [now, s.2 (auth ▸ noKey), bankruptcyBuffer]

open Percolator.Core.Audit.Resolve in
theorem resolve : BankruptcyBufferOpStep IxOp.resolveMarket :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨now, -, -, only⟩ := resolve_effect call done
    refine .of_keys (d := d) [call.mkt.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have eq : marketAt d.after call.mkt.key = settled call.resolved := now
    exact .committed ok (of_settled eq rfl rfl rfl)

open Percolator.Core.Audit.Resolve in
theorem claim : BankruptcyBufferOpStep IxOp.claimResolved :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, -, resolved, -⟩ := claim_onlyIf call done
    obtain ⟨-, now, -, -, -, -, -, -, only⟩ := claim_effect call done
    refine .of_keys (d := d) [call.mkt.key, call.pfl.key] only fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      have eq : marketAt d.after call.mkt.key = settled call.paid := now
      exact .committed ok (of_settled eq resolved rfl rfl)
    · rw [List.mem_singleton.mp m] at is
      exact no_market is oldP.2.2.1 (by decide)

/-! ### Calls about portfolios only -/

open Percolator.Core.Audit.Cranks in
theorem newPfl : BankruptcyBufferOpStep IxOp.initPortfolio :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, unused, -⟩ := (init_works call).mp done
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine .of_keys (d := d) [call.pfl.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    have zero : (0 : UInt32) = Rec.Market.marker := unused.symm.trans is.2.2.1
    exact absurd zero (by decide)

open Percolator.Core.Audit.OwnerOps in
theorem matcher : BankruptcyBufferOpStep IxOp.setPortfolioMatcher :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call done
    refine .of_keys (d := d) [call.pfl.key] only fun m => ?_
    obtain rfl := List.mem_singleton.mp m
    exact no_market is old.2.2.1 (by decide)

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio : BankruptcyBufferOpStep IxOp.closeAccount :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (portfolio_onlyIf call done).2.2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine .of_keys (d := d) [call.pfl.key, call.owner.key] only fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first] at is
      exact no_market is old.2.2.1 (by decide)
    · rw [List.mem_singleton.mp m]
      exact .committed ok (.data (congrArg (·.data) paid))

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied : BankruptcyBufferOpStep IxOp.closeEmptied :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (CloseEmptiedText.onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := CloseEmptiedText.closed call done
    refine .of_keys (d := d) [call.pfl.key, call.taker.key] only fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first] at is
      exact no_market is old.2.2.1 (by decide)
    · rw [List.mem_singleton.mp m]
      exact .committed ok (.data (congrArg (·.data) paid))

/-! ### Payments -/

theorem deposit (kind : Audit.PayIn.Goal) :
    BankruptcyBufferOpStep kind.op :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    have allowed := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨-, -, -, -, -, -, -, takes, -, -, -, -, -, -, -, fits⟩ := allowed
    obtain ⟨got, -, -, -⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    have moves := Audit.PayIn.tokensArrive kind call done
    refine .of_keys (d := d) [call.goal.key, call.source.key, call.vault.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | rfl | rfl
    · rw [first] at is ⊢
      cases kind with
      | portfolio => exact no_market is takes.1.2.2.1 (by decide)
      | crossMarginBuffer =>
        have gained : marketAt d.after call.goal.key = { marketAt d.c call.goal.key with
            crossMarginBuffer := (marketAt d.c call.goal.key).crossMarginBuffer + call.amount } := got
        exact .committed ok (.of_le (by rw [gained]; exact Nat.le_refl _))
      | bankruptcyBuffer =>
        have gained : marketAt d.after call.goal.key = { marketAt d.c call.goal.key with
            bankruptcyBuffer := (marketAt d.c call.goal.key).bankruptcyBuffer + call.amount } := got
        have room : (marketAt d.c call.goal.key).bankruptcyBuffer.toNat + call.amount.toNat < 2 ^ 64 := fits
        refine .committed ok (.of_le ?_)
        rw [gained]
        dsimp only
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt room]
        omega
    · exact no_market is moves.source.2.1 (by decide)
    · exact no_market is moves.destination.2.1 (by decide)

theorem withdraw : BankruptcyBufferOpStep IxOp.withdrawCollateral :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have p := Proofs.Withdraw.did (d := call) ok
    refine .of_keys (d := d) [call.pfl.key, call.dest.key, call.vault.key] p.only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact no_market is p.isPortfolio.2.2.1 (by decide)
    · exact no_market is p.paid.destination.2.1 (by decide)
    · exact no_market is p.paid.source.2.1 (by decide)

open Percolator.Core.Audit.PotPayout in
/-- Only the bankruptcy buffer's key takes from a bankruptcy buffer. -/
theorem potPayout (pot : Audit.PotPayout.Pot) :
    BankruptcyBufferOpStep pot.op :=
  of_handler Percolator.Core.itself fun d ok dex k sane is unsigned => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, key, signed, -⟩ := Audit.PotPayout.onlyIf.1 pot call done
    obtain ⟨moneyAfter, -, after⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := Audit.PotPayout.tokensArrive pot call done
    refine .of_keys (d := d) [call.mkt.key, call.dest.key, call.vault.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | rfl | rfl
    · rw [first] at unsigned ⊢
      cases pot with
      | bankruptcyBuffer =>
        have named : (marketAt d.c call.mkt.key).bankruptcyBufferAuth = call.auth.key := key
        rcases unsigned with unsigned | other
        · exact absurd (named ▸ signed) unsigned
        · exact absurd rfl other
      | _ =>
        have now : marketAt d.after call.mkt.key = call.mkt.after := rfl
        have before : marketAt d.c call.mkt.key = call.mkt.before := rfl
        refine .committed ok (.of_le (Nat.le_of_eq ?_))
        rw [now, before, moneyAfter]
        rfl
    · exact no_market is moves.destination.2.1 (by decide)
    · exact no_market is moves.source.2.1 (by decide)

/-! ### Rows that touch no market -/

theorem initDex : BankruptcyBufferOpStep IxOp.initDex :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    rcases Proofs.InitDex.untouched call ok k with same | ⟨before, -⟩
    · exact .committed ok (.data (congrArg (·.data) same))
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket : BankruptcyBufferOpStep IxOp.createMarket :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    let call : Audit.CreateMarket.Call :=
      { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := (Proofs.CreateMarket.works call).mp ok
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call ok
    refine .of_keys (d := d) [call.dex.key, call.market.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact no_market is isDex.2.2.1 (by decide)
    · exact absurd (unused.2.2.2.symm.trans is.2.2.1) (by decide)

open Percolator.Core.Audit.OwnerOps in
/-- Only a market with an empty bankruptcy buffer closes. -/
theorem closeMarket : BankruptcyBufferOpStep IxOp.closeMarket :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, buf, -⟩ := market_onlyIf call done
    obtain ⟨-, paid, -, only⟩ := market_closed call done
    refine .of_keys (d := d) [call.mkt.key, call.dest.key] only fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · rw [first]
      have b : (marketAt d.c call.mkt.key).bankruptcyBuffer = 0 := buf
      exact .of_le (by rw [b]; exact Nat.zero_le _)
    · rw [List.mem_singleton.mp m]
      exact .committed ok (.data (congrArg (·.data) paid))

/-! ### The refresh and Op 12 -/

theorem refresh : BankruptcyBufferOpStep IxOp.refreshLeg :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio r (.inl rfl) ok sane is (.inl rfl)

theorem liquidate : BankruptcyBufferOpStep IxOp.liquidate :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio r (.inr rfl) ok sane is (.inr rfl)

/-! ### Clearing a dead position -/

/-- It writes the sides of the market and the count of positions, not its money. -/
theorem clear : BankruptcyBufferOpStep IxOp.clearDeadLeg :=
  of_handler Percolator.Core.itself fun d ok dex k sane is _ => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have isPfl := Proofs.ClearPosition.is_portfolio r ok
    refine .of_keys (d := d) [r.mkt.key, r.pfl.key] (Proofs.ClearPosition.only r ok) fun m => ?_
    rcases List.mem_cons.mp m with rfl | m
    · have now : marketAt d.committed r.mkt.key = r.m' :=
        congrArg (fun a : ChainAcct => Rec.Market.readBytes a.data) (Proofs.ClearPosition.committed_same r ok r.mkt.key)
      refine .of_le ?_
      rw [now, (Proofs.ClearPosition.market_after r ok).2]
      exact Nat.le_refl _
    · rw [List.mem_singleton.mp m] at is
      exact no_market is isPfl.2.1 (by decide)

/-! ### Every row -/

/-- A new row of the table makes this fail until it has its own. -/
theorem bankruptcyBufferOpStep_all : ∀ op ∈ Percolator.Core.rows.map Prod.fst, BankruptcyBufferOpStep op := by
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
    | exact TradeSignedAttempts.laterRows.bankruptcyBuffer
    | exact liquidate
    | exact clear
    | exact windDown
    | exact TakeoverAttempts.laterRows.bankruptcyBuffer
    | exact resolve
    | exact claim
    | exact closePortfolio
    | exact closeEmptied
    | exact potPayout .reward
    | exact matcher
    | exact TradeWithMatcherAttempts.laterRows.bankruptcyBuffer
    | exact deposit .bankruptcyBuffer
    | exact potPayout .bankruptcyBuffer
    | exact closeMarket

/-- **4a of the headline page**, for the table as it is. -/
theorem bankruptcyBufferPaysOnlyPriceRisk_holds : Audit.Headline.BankruptcyBufferPaysOnlyPriceRisk :=
  bankruptcyBufferPaysOnlyPriceRisk bankruptcyBufferOpStep_all

end Percolator.Core.Proofs.BankruptcyBuffer

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.BankruptcyBuffer."
