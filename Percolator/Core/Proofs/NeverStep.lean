import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.Kept
import Percolator.Core.Proofs.History
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.Claim
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.PortfolioSane
import Percolator.Core.Proofs.ClearPositionSane

/-!
# What each operation does to the records

One lemma for each finished operation, over its own call: it keeps `Kept` (see `Kept.lean`).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit.Never Percolator.Core.Audit.Resolve
open Percolator.Core.Audit (MarketOf Fits PortfolioAt MarketAt dexAt marketAt portfolioAt)
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler

/-! ### One lemma per operation -/

private theorem handed (m : Rec.Market) (key : m.crossMarginBufferAuth ≠ Pubkey.zero) (room : Room m) :
    (Audit.Resolve.handOn m).crossMarginBuffer.toNat =
      m.crossMarginBuffer.toNat + m.realizedPool.toNat + (looseToCrossMarginBuffer m).toNat ∧
    (Audit.Resolve.handOn m).crossMarginLent = m.crossMarginLent := by
  unfold Room at room
  rw [ite_eq_left key] at room
  unfold Fits at room
  unfold Audit.Resolve.handOn
  rw [ite_eq_left key]
  refine ⟨?_, rfl⟩
  change (m.crossMarginBuffer + (m.realizedPool + looseToCrossMarginBuffer m)).toNat = _
  have sum := room.1
  rw [UInt64.toNat_add, UInt64.toNat_add, Nat.add_mod_mod, ← Nat.add_assoc, Nat.mod_eq_of_lt sum]

/-- A step that ends a market's claims does not lower its cross-margin buffer. -/
private theorem crossMarginBuffer_settled (m : Rec.Market) (key : m.crossMarginBufferAuth ≠ Pubkey.zero)
    (room : m.totalPosPnl = 0 → Room m) :
    m.crossMarginBuffer.toNat ≤ (settled m).crossMarginBuffer.toNat ∧
        (settled m).crossMarginLent = m.crossMarginLent := by
  unfold settled
  split
  · rename_i none
    obtain ⟨sum, lent⟩ := handed m key (room none)
    exact ⟨by omega, lent⟩
  · exact ⟨Nat.le_refl _, rfl⟩

theorem resolve_kept (d : ResolveCall) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨_, _, _, was, winding, _, _, _, _, _, _, room⟩ := resolve_onlyIf d ok
  obtain ⟨after, _, is, only⟩ := resolve_effect d ok
  by_cases mine : k = d.mkt.key
  · subst mine
    refine .market was is rfl ?_ ?money
    case money =>
      intro _
      have resolved : d.mkt.after.status = STATUS_RESOLVED := by
        rw [after]
        unfold settled Audit.Resolve.handOn ResolveCall.resolved
        split
        · split <;> rfl
        · rfl
      refine ⟨fun open_ => absurd resolved open_, fun _ key => ?_⟩
      · change d.mkt.before.crossMarginBuffer.toNat ≤ d.mkt.after.crossMarginBuffer.toNat
        rw [after]
        exact (crossMarginBuffer_settled d.resolved key room).1
    change OnlyMarketCounters d.mkt.before d.mkt.after
    rw [after]
    unfold settled Audit.Resolve.handOn ResolveCall.resolved
    split
    · split <;> rfl
    · rfl
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

/-- Op 17. -/
theorem claim_kept (d : ClaimCall) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨_, _, _, _, _, was, pflWas, same, resolved, _, _, _, _, _, _, _, _, _, room⟩ := claim_onlyIf d ok
  obtain ⟨pflAfter, after, _, _, _, _, is, pflIs, only⟩ := claim_effect d ok
  by_cases mkt : k = d.mkt.key
  · subst mkt
    refine .market was is rfl ?_ ?money
    case money =>
      intro _
      have still : d.mkt.after.status = STATUS_RESOLVED := by
        rw [after]
        unfold settled Audit.Resolve.handOn ClaimCall.paid
        split
        · split
          · exact resolved
          · exact resolved
        · exact resolved
      refine ⟨fun open_ => absurd still open_, fun _ key => ?_⟩
      change d.mkt.before.crossMarginBuffer.toNat ≤ d.mkt.after.crossMarginBuffer.toNat
      rw [after]
      exact (crossMarginBuffer_settled d.paid key room).1
    change OnlyMarketCounters d.mkt.before d.mkt.after
    rw [after]
    unfold settled Audit.Resolve.handOn ClaimCall.paid
    split
    · split <;> rfl
    · rfl
  by_cases pfl : k = d.pfl.key
  · subst pfl
    refine .portfolio pflWas pflIs same ?_
    change d.pfl.after.dex = d.mkt.before.dex
    rw [pflAfter]
    exact same
  exact .same (d.after_of_onlyChanges ok only (by simp [mkt, pfl]))

/-- Op 5. -/
theorem newPfl_kept (d : Audit.Cranks.NewPfl) (ok : d.ok) : Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, -, -, -, -, lives, owned, size, unused, -⟩ := (Audit.Cranks.init_works d).mp ok
  obtain ⟨now, -, record, data, only⟩ := Audit.Cranks.init_effect d ok
  by_cases mine : k = d.pfl.key
  · subst mine
    refine .opened owned size unused record ?_
    change d.pfl.after.dex = d.dex.key
    rw [now]
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

/-- A token account of a payment, after it: still one, and it lost tokens only as `spent` says. -/
theorem paid_token {pid dex vault k src dst auth mint : Pubkey} {sg : List Pubkey} {c c' : Chain}
    {amount : UInt64} (moved : Transferred c c' mint src dst auth amount) (which : k = src ∨ k = dst)
    (may : k = src → k = vault ∨ ∃ s ∈ sg, MaySpend (c.acctOrEmpty k) s) :
    Changed pid dex sg vault k (c.acctOrEmpty k) (c'.acctOrEmpty k) := by
  rcases which with rfl | rfl
  · have was := moved.source
    have same := moved.sourceBytes
    exact .token ⟨was.1, was.2.1⟩ ⟨same.1.trans was.1, same.2.1.trans was.2.1⟩ fun _ => may rfl
  · have was := moved.destination
    have same := moved.destinationBytes
    refine .token ⟨was.1, was.2.1⟩ ⟨same.1.trans was.1, same.2.1.trans was.2.1⟩ fun fell => ?_
    have more := moved.arrived
    omega

/-- Ops 6, 8 and 24. -/
theorem payIn_kept {kind : Audit.PayIn.Goal} (d : Audit.PayIn.Call kind) (ok : d.ok) :
    Kept d.pid d.dex.key d.sg d.c d.committed := by
  intro k
  have allowed := Audit.PayIn.onlyIf.1 kind d ok
  obtain ⟨-, distinct, -, -, -, -, isDex, takes, signed, vaultIs, -, -, -, -, -, room⟩ := allowed
  obtain ⟨got, data, after, -⟩ := Audit.PayIn.goalGetsIt kind d ok
  obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind d ok
  have moves := Audit.PayIn.tokensArrive kind d ok
  have moved := moves
  by_cases goal : k = d.goal.key
  · subst goal
    rw [← d.after_survivor ok (show (d.after.acctOrEmpty d.goal.key).lamports ≠ 0 by cases kind <;> exact after.1.1)]
    cases kind with
    | portfolio =>
      refine .portfolio takes.1 after.1 takes.2 ?_
      have gained : Rec.Portfolio.readBytes d.goal.new.data = { Rec.Portfolio.readBytes d.goal.old.data with
          bankrupt := 0,
          capital := (Rec.Portfolio.readBytes d.goal.old.data).capital + d.amount } := got
      have dexSame : (Rec.Portfolio.readBytes d.goal.new.data).dex = (Rec.Portfolio.readBytes d.goal.old.data).dex := by
        rw [gained]
      exact dexSame.trans takes.2
    | crossMarginBuffer =>
      have gained : Rec.Market.readBytes d.goal.new.data = { Rec.Market.readBytes d.goal.old.data with
          crossMarginBuffer := (Rec.Market.readBytes d.goal.old.data).crossMarginBuffer + d.amount } := got
      have rules : OnlyMarketCounters (Rec.Market.readBytes d.goal.old.data)
          (Rec.Market.readBytes d.goal.new.data) := by
        unfold OnlyMarketCounters
        rw [gained]
      have held : (Rec.Market.readBytes d.goal.old.data).crossMarginBuffer.toNat + d.amount.toNat < 2 ^ 64 := room
      have more : (Rec.Market.readBytes d.goal.old.data).crossMarginBuffer.toNat ≤
          (Rec.Market.readBytes d.goal.new.data).crossMarginBuffer.toNat := by
        rw [gained]
        change _ ≤ (_ + d.amount).toNat
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt held]
        exact Nat.le_add_right ..
      have lent : (Rec.Market.readBytes d.goal.new.data).crossMarginLent =
          (Rec.Market.readBytes d.goal.old.data).crossMarginLent := by rw [gained]
      refine .market takes.1 after.1 takes.2.1 rules (crossMarginBuffer_more more lent)
    | bankruptcyBuffer =>
      have gained : Rec.Market.readBytes d.goal.new.data = { Rec.Market.readBytes d.goal.old.data with
          bankruptcyBuffer := (Rec.Market.readBytes d.goal.old.data).bankruptcyBuffer + d.amount } := got
      have rules : OnlyMarketCounters (Rec.Market.readBytes d.goal.old.data)
          (Rec.Market.readBytes d.goal.new.data) := by
        unfold OnlyMarketCounters
        rw [gained]
      have same : (Rec.Market.readBytes d.goal.new.data).crossMarginBuffer =
          (Rec.Market.readBytes d.goal.old.data).crossMarginBuffer ∧
          (Rec.Market.readBytes d.goal.new.data).crossMarginLent =
              (Rec.Market.readBytes d.goal.old.data).crossMarginLent := by
        rw [gained]
        exact ⟨rfl, rfl⟩
      have more := Nat.le_of_eq (congrArg UInt64.toNat same.1.symm)
      have lent := same.2
      refine .market takes.1 after.1 takes.2.1 rules (crossMarginBuffer_more more lent)
  by_cases source : k = d.source.key
  · subst source
    refine paid_token moved (.inl rfl) (fun _ => .inr ⟨d.payer.key, signed, ?_⟩)
    exact moved.allowed.imp_right fun d => ⟨d.1, d.2.1⟩
  by_cases vault : k = d.vault.key
  · subst vault
    exact paid_token moved (.inr rfl) (fun same => absurd same source)
  exact .same (only k (by simp [goal, source, vault]))

/-- Ops 9, 25 and 21. -/
theorem potPayout_kept {pot : Audit.PotPayout.Pot} (d : Audit.PotPayout.Call pot) (ok : d.ok) :
    Kept d.pid d.dex.key d.sg d.c d.committed := by
  intro k
  have allowed := Audit.PotPayout.onlyIf.1 pot d ok
  obtain ⟨-, distinct, -, -, -, -, isDex, isMkt, mine, key, signed, named, vaultIs, -⟩ := allowed
  obtain ⟨moneyAfter, data, after⟩ := Audit.PotPayout.onlyThisPotPays pot d ok
  obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot d ok
  have moved := Audit.PotPayout.tokensArrive pot d ok
  by_cases mkt : k = d.mkt.key
  · subst mkt
    rw [← show d.after.acctOrEmpty d.mkt.key = d.committed.acctOrEmpty d.mkt.key from d.after_survivor ok after.1]
    have same : OnlyMarketCounters d.mkt.before d.mkt.after := by
      unfold OnlyMarketCounters
      rw [moneyAfter]
      cases pot <;> rfl
    refine .market isMkt after mine same ?_
    cases pot with
    | crossMarginBuffer =>
      intro unsigned
      have stranger : d.mkt.before.crossMarginBufferAuth ∉ d.sg := unsigned named
      have auth : d.mkt.before.crossMarginBufferAuth = d.auth.key := key
      have inside : d.auth.key ∈ d.sg := signed
      exact absurd (auth ▸ inside) stranger
    | _ =>
      have kept : d.mkt.after.crossMarginBuffer = d.mkt.before.crossMarginBuffer ∧
          d.mkt.after.crossMarginLent = d.mkt.before.crossMarginLent := by
        rw [moneyAfter]
        exact ⟨rfl, rfl⟩
      exact crossMarginBuffer_more (Nat.le_of_eq (congrArg UInt64.toNat kept.1.symm)) kept.2
  by_cases vault : k = d.vault.key
  · subst vault
    exact paid_token moved (.inl rfl) (fun _ => .inl vaultIs)
  by_cases dest : k = d.dest.key
  · subst dest
    exact paid_token moved (.inr rfl) (fun same => absurd same vault)
  exact .same (only k (by simp [mkt, vault, dest]))

/-- Op 14. -/
theorem windDown_kept (d : Audit.Cranks.WindDown) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, was, -⟩ := (Audit.Cranks.windDown_works d).mp ok
  obtain ⟨now, data, is, only⟩ := Audit.Cranks.windDown_effect d ok
  by_cases mine : k = d.mkt.key
  · subst mine
    have rules : OnlyMarketCounters d.mkt.before d.mkt.after := by
      unfold OnlyMarketCounters
      rw [now]
    have kept : d.mkt.after.crossMarginBuffer = d.mkt.before.crossMarginBuffer ∧
        d.mkt.after.crossMarginLent = d.mkt.before.crossMarginLent := by
      rw [now]
      exact ⟨rfl, rfl⟩
    exact .market was is rfl rules (crossMarginBuffer_more (Nat.le_of_eq (congrArg UInt64.toNat kept.1.symm)) kept.2)
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

private theorem sides_keep_rules {a b : Rec.Market} (h : Audit.Positions.OnlyMoneyAndSides a b) :
    OnlyMarketCounters a b := by
  unfold Audit.Positions.OnlyMoneyAndSides at h
  unfold OnlyMarketCounters
  cases a
  cases b
  simp only [Rec.Market.mk.injEq] at h ⊢
  simp_all

/-- Refresh and mode 0 of the liquidation. -/
theorem portfolio_kept {op : UInt8} (r : Audit.PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose)
    (h : r.Happened) (funded : ∀ k ∈ r.portfolio.key :: r.markets.map (·.key), (r.c.acctOrEmpty k).lamports ≠ 0) :
    Kept r.pid r.dex.key r.sg r.c r.after := by
  intro k
  have isP := PortfolioThen.is_portfolio which h
  rcases PortfolioSane.kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · have after := (PortfolioSane.portfolio_iff which h r.portfolio.key).mpr isP
    obtain ⟨-, mine, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
    have lives := funded r.portfolio.key (List.mem_cons_self ..)
    have still : (r.after.acctOrEmpty r.portfolio.key).lamports ≠ 0 := by
      change r.portfolio.new.lamports ≠ 0
      rw [mine.2.1]
      exact lives
    exact .portfolio ⟨lives, isP.1, isP.2.1, isP.2.2.1⟩ ⟨still, after.1, after.2.1, after.2.2.1⟩
      isP.2.2.2 after.2.2.2
  · have isM := ((h.2.2.1 _ isP).2.2.2 l m).1
    have after := (PortfolioSane.market_iff which h l.market).mpr isM
    obtain ⟨-, -, lamports⟩ := PortfolioSane.market_account which h m
    have listed : l.market ∈ r.markets.map (·.key) := by
      obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
      exact perm.mem_iff.mpr (List.mem_map.mpr ⟨l, m, rfl⟩)
    have lives := funded l.market (List.mem_cons_of_mem _ listed)
    refine .market ⟨lives, isM.1, isM.2.1, isM.2.2.1⟩ ⟨by rwa [lamports], after.1, after.2.1, after.2.2.1⟩
      isM.2.2.2 (sides_keep_rules (PortfolioAgain.only_sides which h m)) ?_
    · intro _
      have books := PortfolioMoney.marketMoney r which h l m
      obtain ⟨-, crossMarginBuffer, lent, -⟩ := books
      refine ⟨fun _ => ?_, fun now _ => ?_⟩
      · change (r.m l).crossMarginBuffer.toNat + (r.m l).crossMarginLent.toNat ≤
          (Audit.marketAt r.after l.market).crossMarginBuffer.toNat + (Audit.marketAt r.after
              l.market).crossMarginLent.toNat
        omega
      · -- a resolved market pays no gain here, so it lends nothing
        have idle : (r.m l).status ≠ STATUS_ACTIVE := by
          intro active
          rcases (PortfolioSane.rules which h isM).2 with same | winding
          · exact absurd ((active.symm.trans same.symm).trans now) (by decide)
          · exact absurd (winding.symm.trans now) (by decide)
        have none_ : r.paid l = 0 := ite_eq_left fun a => idle a
        rw [none_] at crossMarginBuffer
        change (r.m l).crossMarginBuffer.toNat ≤ (Audit.marketAt r.after l.market).crossMarginBuffer.toNat
        omega
  · exact .same same

/-- Op 13. -/
theorem clear_kept (r : Audit.ClearPosition.Call) (h : r.Happened) : Kept r.pid r.dex r.sg r.c r.after := by
  intro k
  obtain ⟨⟨l, only, free, others⟩, market, portfolio, -, -, rest, after⟩ := ClearPosition.closesOnePosition r h
  have wasMarket : MarketOf r.c r.pid r.dex r.mkt.key := only.2.1
  have ours := ClearPosition.is_portfolio r h.1
  have funded := h.2.2.2.2
  by_cases mkt : k = r.mkt.key
  · subst mkt
    have lives := funded _ (.inr (.inl wasMarket))
    have moved : Audit.marketAt r.after r.mkt.key = { Audit.marketAt r.c r.mkt.key with
        oiLong := (Audit.marketAt r.after r.mkt.key).oiLong,
        oiShort := (Audit.marketAt r.after r.mkt.key).oiShort,
        rawBasisLong := (Audit.marketAt r.after r.mkt.key).rawBasisLong,
        rawBasisShort := (Audit.marketAt r.after r.mkt.key).rawBasisShort,
        activeLegs := (Audit.marketAt r.after r.mkt.key).activeLegs } := others.1
    refine .market ⟨lives, wasMarket.1, wasMarket.2.1, wasMarket.2.2.1⟩
      ⟨after.2.2.2 _ (.inr (.inl market)), market.1, market.2.1, market.2.2.1⟩ wasMarket.2.2.2 (sides_keep_rules ?_) ?_
    · change Audit.Positions.OnlyMoneyAndSides (Audit.marketAt r.c r.mkt.key) (Audit.marketAt r.after r.mkt.key)
      unfold Audit.Positions.OnlyMoneyAndSides
      rw [moved]
    · change Audit.Headline.CrossMarginBufferStays r.sg (Audit.marketAt r.c r.mkt.key) (Audit.marketAt r.after
        r.mkt.key)
      rw [moved]
      exact crossMarginBuffer_more (Nat.le_refl _) rfl
  by_cases pfl : k = r.pfl.key
  · subst pfl
    have lives := funded _ (.inr (.inr ours))
    exact .portfolio ⟨lives, ours.1, ours.2.1, ours.2.2.1⟩
      ⟨after.2.2.2 _ (.inr (.inr portfolio)), portfolio.1, portfolio.2.1, portfolio.2.2.1⟩
      ours.2.2.2 portfolio.2.2.2
  exact .same (r.after_of_onlyChanges h.1 rest (by simp [mkt, pfl]))

/-- Op 22. -/
theorem matcher_kept (d : Audit.OwnerOps.Matcher) (ok : d.ok) : Kept d.pid d.pfl.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, -, -, was, -⟩ := Audit.OwnerOps.matcher_onlyIf d ok
  obtain ⟨now, -, -, is, only⟩ := Audit.OwnerOps.matcher_effect d ok
  by_cases mine : k = d.pfl.key
  · subst mine
    refine .portfolio was is rfl ?_
    change d.pfl.after.dex = d.pfl.before.dex
    rw [now]
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

/-- Op 19. -/
theorem closePortfolio_kept (d : Audit.OwnerOps.ClosePfl) (ok : d.ok) :
    Kept d.pid d.pfl.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, -, -, -, was, -⟩ := Audit.OwnerOps.portfolio_onlyIf d ok
  obtain ⟨closed, paid, sum, only⟩ := Audit.OwnerOps.portfolio_closed d ok
  by_cases mine : k = d.pfl.key
  · subst mine
    exact .closedPortfolio was rfl (Audit.OwnerOps.gone d ok _ closed.2.1 closed.2.2).1
  by_cases owner : k = d.owner.key
  · subst owner
    exact .paid paid (sum ▸ Nat.le_add_right ..)
  exact .same (d.after_of_onlyChanges ok only (by simp [mine, owner]))

/-- Op 27. -/
theorem closeEmptied_kept (d : Audit.CloseEmptiedText.Call) (ok : d.ok) :
    Kept d.pid d.pfl.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, -, -, was, -⟩ := Audit.CloseEmptiedText.onlyIf d ok
  obtain ⟨closed, paid, sum, only⟩ := Audit.CloseEmptiedText.closed d ok
  by_cases mine : k = d.pfl.key
  · subst mine
    exact .closedPortfolio was rfl (Audit.OwnerOps.gone d ok _ closed.2.1 closed.2.2).1
  by_cases taker : k = d.taker.key
  · subst taker
    exact .paid paid (sum ▸ Nat.le_add_right ..)
  exact .same (d.after_of_onlyChanges ok only (by simp [mine, taker]))

/-- Op 26. `lent` is what `Sane` should say of every resolved market. The handler does not read it. -/
theorem closeMarket_kept (d : Audit.OwnerOps.CloseMkt) (ok : d.ok) (lent : d.mkt.before.crossMarginLent = 0) :
    Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, -, -, was, -, -, -, -, -, empty, -⟩ := Audit.OwnerOps.market_onlyIf d ok
  obtain ⟨closed, paid, sum, only⟩ := Audit.OwnerOps.market_closed d ok
  by_cases mine : k = d.mkt.key
  · subst mine
    have size := (Audit.OwnerOps.gone d ok _ closed.2.1 closed.2.2).1
    refine .closedMarket was rfl size ?_
    have data : (d.after.acctOrEmpty d.mkt.key).data = ByteArray.empty := ByteArray.size_eq_zero_iff.mp size
    rw [data]
    have none : Audit.Headline.crossMarginTotal (Rec.Market.readBytes d.mkt.old.data) = 0 := by
      change d.mkt.before.crossMarginBuffer.toNat + d.mkt.before.crossMarginLent.toNat = 0
      rw [empty, lent]
      rfl
    exact crossMarginBuffer_open (Nat.le_trans (Nat.le_of_eq none) (Nat.zero_le _)) (by decide)
  by_cases dest : k = d.dest.key
  · subst dest
    exact .paid paid (sum ▸ Nat.le_add_right ..)
  exact .same (d.after_of_onlyChanges ok only (by simp [mine, dest]))

/-! ### Closed records leave nothing behind -/

theorem closePortfolio_noRemains (d : Audit.OwnerOps.ClosePfl) (ok : d.ok) : NoRemains d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, was, -⟩ := Audit.OwnerOps.portfolio_onlyIf d ok
  obtain ⟨closed, -, sum, only⟩ := Audit.OwnerOps.portfolio_closed d ok
  have funded : (d.c.acctOrEmpty d.pfl.key).lamports ≠ 0 := was.1
  refine noRemains_of d ok only fun k member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .inr closed.2.1
  · refine .inl fun zero => funded (UInt64.toNat_inj.mp ?_)
    rw [zero] at sum
    change 0 = _ at sum
    change _ = 0
    omega

theorem closeEmptied_noRemains (d : Audit.CloseEmptiedText.Call) (ok : d.ok) : NoRemains d.c d.committed := by
  obtain ⟨-, -, -, -, -, was, -⟩ := Audit.CloseEmptiedText.onlyIf d ok
  obtain ⟨closed, -, sum, only⟩ := Audit.CloseEmptiedText.closed d ok
  have funded : (d.c.acctOrEmpty d.pfl.key).lamports ≠ 0 := was.1
  refine noRemains_of d ok only fun k member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .inr closed.2.1
  · refine .inl fun zero => funded (UInt64.toNat_inj.mp ?_)
    rw [zero] at sum
    change 0 = _ at sum
    change _ = 0
    omega

theorem closeMarket_noRemains (d : Audit.OwnerOps.CloseMkt) (ok : d.ok) : NoRemains d.c d.committed := by
  obtain ⟨-, -, -, -, -, was, -⟩ := Audit.OwnerOps.market_onlyIf d ok
  obtain ⟨closed, -, sum, only⟩ := Audit.OwnerOps.market_closed d ok
  have funded : (d.c.acctOrEmpty d.mkt.key).lamports ≠ 0 := was.1
  refine noRemains_of d ok only fun k member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .inr closed.2.1
  · refine .inl fun zero => funded (UInt64.toNat_inj.mp ?_)
    rw [zero] at sum
    change 0 = _ at sum
    change _ = 0
    omega

end Percolator.Core.Proofs.Never
