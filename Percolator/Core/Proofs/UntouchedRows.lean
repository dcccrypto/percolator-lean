import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.UntouchedStep
import Percolator.Core.Proofs.PaysRows
import Percolator.Core.Proofs.PortfolioSteps
import Percolator.Core.Proofs.PortfolioTotals
import Percolator.Core.Proofs.PortfolioThen

/-!
# `Untouched`, row by row
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Untouch

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A portfolio is not an account of another size. -/
private theorem not_sized {c : Chain} {pid dex p k : Pubkey} (is : PortfolioOf c pid dex p) (same : p = k) {n : Nat}
    (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ 904) : False := by
  rw [← same, is.2.1] at size
  exact other (size.symm.trans rfl)

/-- A portfolio that the instruction leaves with its data. -/
private theorem after_same {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {dex p : Pubkey} (is : PortfolioOf d.c d.pid dex p)
    (data : (d.after.acctOrEmpty p).data = (d.c.acctOrEmpty p).data) : Left d.c d.committed p := by
  have eq := Pays.committed_after ok (k := p) (by rw [data, is.2.1]; decide)
  exact same_data (by rw [eq, data])

/-- Only the accounts in `keys` change, and `p` is left if it is one of them. -/
private theorem of_keys {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {p : Pubkey}
    (keys : List Pubkey) (rest : d.OnlyChanges keys) (each : p ∈ keys → Left d.c d.committed p) :
    Left d.c d.committed p := by
  by_cases mine : p ∈ keys
  · exact each mine
  · have eq : d.committed.acctOrEmpty p = d.c.acctOrEmpty p := rest p mine
    exact same_data (by rw [eq])

theorem initDex_same : SameOpStep IxOp.initDex :=
  same_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done p with same | ⟨before, -⟩
    · exact after_same ok is (congrArg (·.data) same)
    · exact absurd is.2.1 before.not_record.2

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_same : SameOpStep IxOp.createMarket :=
  same_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := (Proofs.CreateMarket.works call).mp done
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine of_keys (d := d) [call.dex.key, call.market.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same
    · exact (not_sized is same isDex.2.2.1 (by decide)).elim
    · have marker : byteArrayReadU32 (d.c.acctOrEmpty p).data 0 = 0 := same ▸ unused.2.2.2
      exact absurd (marker.symm.trans is.2.2.1) (by decide)

open Percolator.Core.Audit.Cranks in
theorem price_same : SameOpStep IxOp.updateOracle :=
  same_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨_, -, -, -, after, only⟩ := price_written call done
    refine of_keys (d := d) [call.mkt.key] only fun m => ?_
    exact (not_sized is (List.mem_singleton.mp m) (price_checks call done).2.2.2.2.2.1.2.2.1 (by decide)).elim

open Percolator.Core.Audit.Cranks in
theorem windDown_same : SameOpStep IxOp.startWindDown :=
  same_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, after, only⟩ := windDown_effect call done
    refine of_keys (d := d) [call.mkt.key] only fun m => ?_
    exact (not_sized is (List.mem_singleton.mp m) ((windDown_works call).mp done).2.2.2.1.2.2.1 (by decide)).elim

open Percolator.Core.Audit.Resolve in
theorem resolve_same : SameOpStep IxOp.resolveMarket :=
  same_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, after, only⟩ := resolve_effect call done
    refine of_keys (d := d) [call.mkt.key] only fun m => ?_
    exact (not_sized is (List.mem_singleton.mp m) (resolve_onlyIf call done).2.2.2.1.2.2.1 (by decide)).elim

open Percolator.Core.Audit.Resolve in
theorem claim_left : UntouchedOpStep IxOp.claimResolved :=
  of_handler Percolator.Core.itself fun d ok dex p sane is stranger => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, -, -, within, active, market, -⟩ := claim_onlyIf call done
    obtain ⟨-, -, -, -, -, -, -, -, only⟩ := claim_effect call done
    refine of_keys (d := d) [call.mkt.key, call.pfl.key] only fun m => ?_
    rcases List.mem_cons.mp m with same | m
    · have : (d.c.acctOrEmpty call.mkt.key).data.size = Rec.Market.size.toNat :=
        (claim_onlyIf call done).2.2.2.2.2.1.2.2.1
      exact (not_sized is same this (by decide)).elim
    · -- the call names the market of a position of `p`
      rw [List.mem_singleton.mp m] at stranger
      have held : call.mkt.key ∈ marketKeys d.c call.pfl.key := by
        refine List.mem_map.mpr ⟨call.leg, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨call.index, ?_, rfl⟩, ?_⟩, market⟩
        · exact List.mem_range.mpr within
        · exact decide_eq_true active
      have long : 0 < d.metas.length := by
        rw [count]
        decide
      exact absurd (show d.metas[0].key = call.mkt.key from rfl)
        (stranger.2.2 _ held d.metas[0] (List.getElem_mem long))

open Percolator.Core.Audit.Cranks in
theorem newPfl_same : SameOpStep IxOp.initPortfolio :=
  same_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, unused, -⟩ := (init_works call).mp done
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine of_keys (d := d) [call.pfl.key] only fun m => ?_
    have marker : byteArrayReadU32 (d.c.acctOrEmpty p).data 0 = 0 := List.mem_singleton.mp m ▸ unused
    exact absurd (marker.symm.trans is.2.2.1) (by decide)

open Percolator.Core.Audit.OwnerOps in
theorem matcher_left : UntouchedOpStep IxOp.setPortfolioMatcher :=
  of_handler Percolator.Core.itself fun d ok dex p sane is stranger => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, signed, -, owner⟩ := matcher_onlyIf call done
    obtain ⟨-, -, -, -, only⟩ := matcher_effect call done
    refine of_keys (d := d) [call.pfl.key] only fun m => ?_
    rw [List.mem_singleton.mp m] at stranger
    have named : (portfolioAt d.c call.pfl.key).owner = call.owner.key := owner
    exact absurd (named ▸ signed) stranger.1

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_left : UntouchedOpStep IxOp.closeAccount :=
  of_handler Percolator.Core.itself fun d ok dex p sane is stranger => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, signed, -, owner, -⟩ := portfolio_onlyIf call done
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine of_keys (d := d) [call.pfl.key, call.owner.key] only fun m => ?_
    rcases List.mem_cons.mp m with same | m
    · rw [same] at stranger
      have named : (portfolioAt d.c call.pfl.key).owner = call.owner.key := owner
      exact absurd (named ▸ signed) stranger.1
    · rw [List.mem_singleton.mp m] at is ⊢
      exact after_same ok is (congrArg (·.data) paid)

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied_left : UntouchedOpStep IxOp.closeEmptied :=
  of_handler Percolator.Core.itself fun d ok dex p sane is _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨shut, paid, -, only⟩ := CloseEmptiedText.closed call done
    refine of_keys (d := d) [call.pfl.key, call.taker.key] only fun m => ?_
    rcases List.mem_cons.mp m with same | m
    · rw [same]
      have size : (d.committed.acctOrEmpty call.pfl.key).data.size = 0 := shut.2.1
      obtain ⟨-, -, -, -, -, -, -, capital, locked, -⟩ := CloseEmptiedText.onlyIf call done
      refine ⟨(CloseEmptiedText.positions_empty size).trans (CloseEmptiedText.positions_before call done).symm, ?_⟩
      have zero : money d.c call.pfl.key = 0 := by
        change call.pfl.before.capital.toNat + call.pfl.before.totalLockedMm.toNat = 0
        rw [capital, locked]
        rfl
      rw [zero]
      exact Nat.zero_le _
    · rw [List.mem_singleton.mp m] at is ⊢
      exact after_same ok is (congrArg (·.data) paid)

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_same : SameOpStep IxOp.closeMarket :=
  same_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, paid, -, only⟩ := market_closed call done
    refine of_keys (d := d) [call.mkt.key, call.dest.key] only fun m => ?_
    rcases List.mem_cons.mp m with same | m
    · have : (d.c.acctOrEmpty call.mkt.key).data.size = Rec.Market.size.toNat :=
        (market_onlyIf call done).2.2.2.2.2.1.2.2.1
      exact (not_sized is same this (by decide)).elim
    · rw [List.mem_singleton.mp m] at is ⊢
      exact after_same ok is (congrArg (·.data) paid)

theorem clear_left : UntouchedOpStep IxOp.clearDeadLeg :=
  of_handler Percolator.Core.itself fun d ok dex p sane is stranger => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have isPfl := Proofs.ClearPosition.is_portfolio r ok
    have isMkt := (Proofs.ClearPosition.onlyIf.1 r ok).2.2.2.1
    refine of_keys (d := d) [r.mkt.key, r.pfl.key] (Proofs.ClearPosition.only r ok) fun m => ?_
    rcases List.mem_cons.mp m with same | m
    · exact (not_sized is same isMkt.2.2.1 (by decide)).elim
    rw [List.mem_singleton.mp m] at is stranger ⊢
    have sameDex : r.dex = dex := is.2.2.2
    obtain ⟨i, l, n', f⟩ := Proofs.ClearPosition.facts r ⟨ok, sameDex ▸ sane⟩
    have held : r.mkt.key ∈ marketKeys d.c r.pfl.key := by
      refine List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr f.small, f.here⟩, ?_⟩,
        f.market⟩
      exact decide_eq_true f.used
    exact absurd rfl (stranger.2.2 _ held _ (List.getElem_mem _))

open Percolator.Core.Audit.Withdraw in
theorem withdraw_left : UntouchedOpStep IxOp.withdrawCollateral :=
  of_handler Percolator.Core.itself fun d ok dex p sane is stranger => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have q := Proofs.Withdraw.did done
    refine of_keys (d := d) [call.pfl.key, call.dest.key, call.vault.key] q.only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same | same
    · rw [same] at stranger
      have named : (portfolioAt d.c call.pfl.key).owner = call.owner.key := q.linked.ownerIs
      exact absurd (named ▸ q.signed) stranger.1
    · exact (not_sized is same q.paid.destination.2.1 (by decide)).elim
    · exact (not_sized is same q.paid.source.2.1 (by decide)).elim

theorem deposit_same (kind : Audit.PayIn.Goal) : SameOpStep kind.op :=
  same_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    have allowed := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨-, -, -, -, -, -, -, takes, -, -, -, -, -, -, -, fits⟩ := allowed
    obtain ⟨got, -, after, same_places⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    have moves := Audit.PayIn.tokensArrive kind call done
    refine of_keys (d := d) [call.goal.key, call.source.key, call.vault.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with first | same | same
    · cases kind with
      | crossMarginBuffer => exact (not_sized is first takes.1.2.2.1 (by decide)).elim
      | bankruptcyBuffer => exact (not_sized is first takes.1.2.2.1 (by decide)).elim
      | portfolio =>
        rw [first] at is ⊢
        have gained : portfolioAt d.after call.goal.key = { portfolioAt d.c call.goal.key with
            capital := (portfolioAt d.c call.goal.key).capital + call.amount, bankrupt := 0 } := got
        have room : (portfolioAt d.c call.goal.key).capital.toNat + call.amount.toNat < 2 ^ 64 := fits
        have size : (d.after.acctOrEmpty call.goal.key).data.size = 904 := after.1.2.2.1
        have eq := Pays.committed_after ok (k := call.goal.key) (by rw [size]; decide)
        have held : positions d.after call.goal.key = positions d.c call.goal.key := by
          unfold positions
          exact congrArg _ (List.map_congr_left fun j mem => same_places rfl j (List.mem_range.mp mem))
        refine ⟨?_, ?_⟩
        · unfold positions at held ⊢
          rw [eq]
          exact held
        · have paid : money d.committed call.goal.key = money d.after call.goal.key := by
            unfold money portfolioAt
            rw [eq]
          rw [paid]
          unfold money
          rw [gained]
          dsimp only
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt room]
          omega
    · exact (not_sized is same moves.source.2.1 (by decide)).elim
    · exact (not_sized is same moves.destination.2.1 (by decide)).elim

open Percolator.Core.Audit.PotPayout in
theorem potPayout_same (pot : Audit.PotPayout.Pot) : SameOpStep pot.op :=
  same_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    have market := (Audit.PotPayout.onlyIf.1 pot call done)
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := Audit.PotPayout.tokensArrive pot call done
    refine of_keys (d := d) [call.mkt.key, call.dest.key, call.vault.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with same | same | same
    · have : (d.c.acctOrEmpty call.mkt.key).data.size = Rec.Market.size.toNat := market.2.2.2.2.2.2.2.1.2.2.1
      exact (not_sized is same this (by decide)).elim
    · exact (not_sized is same moves.destination.2.1 (by decide)).elim
    · exact (not_sized is same moves.source.2.1 (by decide)).elim

/-! ### The refresh and mode 0 -/

/-- With no position before or after, the walk leaves the portfolio's money. -/
private theorem only_capital (mine mine' : List Rec.Leg) (result : Rec.Leg → Int) (missing forfeit : Rec.Leg → Nat)
    (h h' : Rec.Portfolio) (none : mine = []) (none' : mine' = [])
    (books : (h'.capital.toNat + h'.totalLockedMm.toNat + PortfolioText.Call.sum (·.posPnl.toNat) mine' : Int) +
        PortfolioText.Call.sum forfeit mine =
      (h.capital.toNat + h.totalLockedMm.toNat + PortfolioText.Call.sum (·.posPnl.toNat) mine : Int) +
        (mine.map result).sum + PortfolioText.Call.sum missing mine) :
    h'.capital.toNat + h'.totalLockedMm.toNat = h.capital.toNat + h.totalLockedMm.toNat := by
  subst none none'
  simp only [PortfolioText.Call.sum, List.map_nil, List.sum_nil] at books
  omega

private theorem of_after {c mid c' : Chain} {p : Pubkey} (eq : c'.acctOrEmpty p = mid.acctOrEmpty p)
    (held : positions mid p = positions c p) (paid : money c p ≤ money mid p) : Left c c' p := by
  have data : (c'.acctOrEmpty p).data = (mid.acctOrEmpty p).data := by rw [eq]
  have same := same_data (c := mid) (c' := c') data
  exact ⟨same.1.trans held, Nat.le_trans paid same.2⟩

theorem portfolio_left {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (dex p : Pubkey) (sane : Sane r.c r.pid dex) (is : PortfolioOf r.c r.pid dex p) (stranger : Stranger op r.c p
    r.metas r.sg) :
    Left r.c r.committed p := by
  obtain ⟨only, data, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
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
  refine of_keys (d := r) (r.portfolio.key :: r.markets.map (·.key)) only fun m => ?_
  rcases List.mem_cons.mp m with first | listed
  rotate_left
  · obtain ⟨a, inside, same⟩ := List.mem_map.mp listed
    exact (not_sized is same.symm (facts.2 a inside) (by decide)).elim
  rw [first] at is stranger ⊢
  have same : r.dex.key = dex := facts.1.2.2.2.symm.trans is.2.2.2
  have happ : r.Happened := ⟨ok, same ▸ sane⟩
  have whole := Proofs.PortfolioRan.wholePortfolio r which happ
  have empty : marketKeys r.c r.portfolio.key = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun k held => ?_
    have listed : k ∈ r.markets.map (·.key) := whole.2.2.1.mem_iff.mpr held
    obtain ⟨a, inside, rfl⟩ := List.mem_map.mp listed
    obtain ⟨meta_, mem, rfl⟩ := List.mem_map.mp inside
    exact stranger.2.2 _ held meta_ (List.mem_of_mem_drop mem) rfl
  unfold marketKeys at empty
  have none := List.map_eq_nil_iff.mp empty
  have none' : positions r.after r.portfolio.key = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun l' member => ?_
    have stays := (Proofs.PortfolioThen.positionsStay r which happ).2 l'
    unfold PortfolioText.Call.mine' PortfolioText.Call.mine at stays
    obtain ⟨l, inside, -⟩ := stays member
    rw [none] at inside
    exact List.not_mem_nil inside
  have books := Proofs.PortfolioThen.booksOnlyTheResults r which happ
  dsimp only at books
  unfold PortfolioText.Call.mine' PortfolioText.Call.mine at books
  have kept := only_capital _ _ r.result r.missing r.forfeit r.h r.h' none none' books
  have now : (r.after.acctOrEmpty r.portfolio.key).data.size = 904 := data.2.2.trans facts.1.2.1
  have eq := Pays.committed_after ok (k := r.portfolio.key) (by rw [now]; decide)
  refine of_after (mid := r.after) eq ?_ ?_
  · rw [none, none']
  · exact Nat.le_of_eq kept.symm

theorem refresh_left : UntouchedOpStep IxOp.refreshLeg :=
  of_handler Percolator.Core.itself fun d ok dex p sane is stranger => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_left r (.inl rfl) ok dex p sane is stranger

theorem liquidate_left : UntouchedOpStep IxOp.liquidate :=
  of_handler Percolator.Core.itself fun d ok dex p sane is stranger => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_left r (.inr rfl) ok dex p sane is stranger

end Percolator.Core.Proofs.Untouch

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Untouch."
