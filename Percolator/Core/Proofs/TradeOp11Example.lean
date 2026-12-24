import Percolator.Core.Proofs.TradeOp11Chain
import Percolator.Core.Proofs.SaneStep

/-!
# Op 11: the sentences are about something

The one call of `TradeOp11Chain` succeeds, on a chain where what is always true holds, and shows each sentence of
`PromisesNV`.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp11.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.TradeExamples

open LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open Percolator.Core.Impl.Trade (call)
open Percolator.Core.Audit.TradeText
open LeanSVM.Verify.OfferCall.OfferCall Percolator.Core.Proofs.KernelRecords

/-! ### What is always true holds -/

theorem isMarket {k : Pubkey} (h : MarketOf chain (key 1) (key 10) k) : k ∈ [key 11, key 12, key 13] := by
  obtain ⟨a, mem, rfl⟩ := listed h.1
  have all : ∀ a ∈ accounts, MarketOf chain (key 1) (key 10) a.key → a.key ∈ [key 11, key 12, key 13] := by
    kernel_facts
  exact all a mem h

theorem isPortfolio {k : Pubkey} (h : PortfolioOf chain (key 1) (key 10) k) : k = key 20 ∨ k = key 21 := by
  obtain ⟨a, mem, rfl⟩ := listed h.1
  have all : ∀ a ∈ accounts, PortfolioOf chain (key 1) (key 10) a.key → a.key = key 20 ∨ a.key = key 21 := by
    kernel_facts
  exact all a mem h

theorem sums : ∀ k ∈ [key 11, key 12, key 13], let m := marketAt chain k
    heldIn chain [key 20, key 21] k (Positions.units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
    heldIn chain [key 20, key 21] k (Positions.units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
    heldIn chain [key 20, key 21] k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn chain [key 20, key 21] k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  kernel_facts

theorem totals : ∀ p ∈ [key 20, key 21], SumsExact (chain.acctOrEmpty p).data := by
  kernel_facts

theorem free : ∀ p ∈ [key 20, key 21], ∀ j < 8, (positionIn (chain.acctOrEmpty p).data j).active = 0 →
    positionIn (chain.acctOrEmpty p).data j = noPosition := by kernel_facts

theorem once : ∀ p ∈ [key 20, key 21], ((positions chain p).map (·.marketId)).Nodup := by kernel_facts

theorem real : ∀ p ∈ [key 20, key 21], ∀ l ∈ positions chain p,
    MarketOf chain (key 1) (key 10) l.market ∧ l.marketId = (marketAt chain l.market).marketId ∧
    (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧ (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
    (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
    (l.side ≠ SIDE_FLAT → (marketAt chain l.market).status ≠ STATUS_RESOLVED) ∧
    l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by kernel_facts

theorem limits : ∀ k ∈ [key 11, key 12, key 13], Limits (marketAt chain k) := by
  kernel_facts [Limits]

theorem held : ∀ k ∈ [key 10, key 11, key 12, key 13, key 20, key 21], (chain.acctOrEmpty k).lamports ≠ 0 := by
  decide +kernel

theorem sane : Sane chain (key 1) (key 10) :=
  sane_of (fun _ => isMarket) (fun _ => isPortfolio) sums totals free once real limits held

/-- A sum over some keys is at most the sum over a list that has all keys where `f` is not 0. -/
theorem sum_le {f : Pubkey → Nat} : ∀ {all ks : List Pubkey}, ks.Nodup → (∀ k ∈ ks, k ∉ all → f k = 0) →
    (ks.map f).sum ≤ (all.map f).sum
  | [], ks, _, out => by
    rw [List.map_congr_left fun k m => out k m List.not_mem_nil]
    clear out
    induction ks with
    | nil => exact Nat.le_refl _
    | cons k ks ih => simpa using ih (List.nodup_cons.mp ‹_›).2
  | a :: all, ks, once, out => by
    have rest := sum_le (all := all) (once.erase a) fun k m no => out k (List.mem_of_mem_erase m) fun here => by
      rcases List.mem_cons.mp here with rfl | here
      · exact once.not_mem_erase m
      · exact no here
    have first := Percolator.Core.Proofs.SaneStep.sum_erase f a ks
    rw [List.map_cons, List.sum_cons]
    omega

/-- The vault holds what the records owe. -/
theorem covered : VaultCovers chain (key 1) (key 10) (key 14) := by
  intro ks once
  refine Nat.le_trans (sum_le (all := [key 11, key 12, key 13, key 20, key 21]) once fun k _ no => ?_) (by
    decide +kernel)
  unfold owedBy
  rw [ite_eq_right fun is => no (List.mem_append_left [key 20, key 21] (isMarket is)), ite_eq_right fun is => no ?_]
  rcases isPortfolio is with rfl | rfl
  all_goals decide

theorem happened : trade.Happened := ⟨ok, sane, by unfold NotATokenProgram; decide +kernel⟩

/-! ### The chain after -/

theorem after_data (t : Call) (hc : t.c = chain) (hm : t.metas = metas) (hs : t.sg = signers) (hi : t.ix = data)
    (hp : t.pid = key 1) (ok : t.ok) {o : List (Pubkey × ByteArray)} {b}
    (before : OfferCall.before call inputs chain.slot = .ok b) (after : OfferCall.after call inputs inputs b () = .ok o)
    (keys : o.map Prod.fst = [key 11, key 12, key 20, key 21]) (k : Pubkey) :
    (t.after.acctOrEmpty k).data = ((afterOf o).acctOrEmpty k).data := by
  obtain ⟨st, post, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, run, committed, calls⟩ :=
    Attempt.ran_routed (d := t) Percolator.Core.routes_trade ok
  obtain ⟨_, b', out, before', _, after', replied⟩ := Percolator.Core.Impl.Trade.ran chain t.committed metas
    signers data (key 1) t.calls st.cpiHandler (by rw [← hc, ← hm, ← hs, ← hi]; exact t.fits) (by decide)
    (by rw [← hc, ← hm, ← hs, ← hi, ← hp]
        exact ⟨st, post, rfl, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, run, committed, calls⟩)
  have : b = b' := Except.ok.inj (before.symm.trans before')
  subst this
  have : o = out := Except.ok.inj (after.symm.trans after')
  subst this
  rw [t.after_eq ok, hc]
  change ((removeEmptied chain t.committed).acctOrEmpty k).data = _
  refine data_after accounts replied (fun _ => rfl) (by rw [keys]; decide +kernel) (fun j mem => ?_)
    (fun _ => Nat.le_add_right _ _) (fun _ => .inr (by simp [SameAcct])) k
  rw [keys] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, by decide⟩

/-! ### The sentences are about something -/

/-- Exactly the initial margins are there in cash, and a gain is unpaid. -/
theorem exact_ : cash trade.after (key 20) = TradeText.initialMargins trade.after (key 20) ∧
    cash trade.after (key 20) < equity trade.after (key 20) := by
  obtain ⟨o, b, before, after, keys, less⟩ := checked
  have same : ∀ k, (trade.after.acctOrEmpty k).data = ((afterOf o).acctOrEmpty k).data := fun k => by
    rw [after_data trade rfl rfl rfl rfl rfl ok before after keys]
  have money : cash trade.after (key 20) = cash (afterOf o) (key 20) := by
    simp only [cash, portfolioAt, same]
  have margins : TradeText.initialMargins trade.after (key 20) = TradeText.initialMargins (afterOf o) (key 20) := by
    simp only [TradeText.initialMargins, Positions.positions, marketAt, same]
  have all : equity trade.after (key 20) = equity (afterOf o) (key 20) := by
    simp only [equity, cash, portfolioAt, Positions.positions, same]
  rw [money, margins, all]
  exact less

theorem parts : ∀ part ∈ [Fill.bothOpen, Fill.bothClose, Fill.handedOver], ∃ f ∈ trade.fills,
    0 < part f trade.c ∧ f.price ≠ 0 ∧ f.price ≠ f.mark trade.c ∧ 0 < (f.m trade.c).tradeFeeBps := by
  intro part hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  all_goals kernel_facts [Fill.bothClose, Fill.bothOpen, Fill.handedOver, Fill.mark, Fill.m, position, legsIn]

theorem onlyReduces : ∃ f ∈ trade.fills, f.buyerOnlyReduces := by decide +kernel

theorem twoMarkets : 2 ≤ trade.fills.length := by decide +kernel

theorem opens : ∃ f ∈ trade.fills, 0 < f.adds trade.c trade.buyer.key := by
  kernel_facts [Fill.adds, Fill.bothClose, Fill.bothOpen, Fill.handedOver, position, legsIn]

end Percolator.Core.Audit.TradeOp11.Example
