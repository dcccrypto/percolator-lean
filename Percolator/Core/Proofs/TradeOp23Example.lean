import Percolator.Core.Proofs.TradeOp11Example
import Percolator.Core.Proofs.TradeOp23Chain
import Percolator.Core.Proofs.TradeWithMatcherRun
import Percolator.Core.Proofs.SaneStep

/-!
# Op 23: the sentences are about something

The one call of `TradeOp23Chain` succeeds, on a chain where what is always true holds. `TradeOp23Answered` puts
`PromisesNV` together.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeOp23.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs

open LeanSVM.Verify.Query LeanSVM.Verify.OfferCall LeanSVM.Verify.VerifiedHandler
open Percolator.Core.Impl.TradeWithMatcher (call)
open Percolator.Core.Audit.TradeText
open Percolator.Core.Proofs.TradeExamples (key mem_of_lookup)
open LeanSVM.Verify.OfferCall.OfferCall Percolator.Core.Proofs.KernelRecords

/-! ### What is always true holds -/

/-- The accounts of the program. -/
def ours : List Pubkey := key 10 :: key 50 :: key 51 :: marketKeys

theorem of_owner {k : Pubkey} (h : (chain.acctOrEmpty k).owner = key 1) : k ∈ ours := by
  have all : ∀ a ∈ accountsWith old, a.owner = key 1 → a.key ∈ ours := by decide +kernel
  have found_is : chain.accts k = (accountsWith old).find? (fun a => a.key == k) := rfl
  cases e : chain.accts k with
  | none =>
    simp only [Chain.acctOrEmpty, e] at h
    exact absurd h (by decide)
  | some a =>
    simp only [Chain.acctOrEmpty, e] at h
    have found := found_is.symm.trans e
    have same : a.key = k := eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) found)
    exact same ▸ all a (List.mem_of_find?_eq_some found) h

theorem isMarket {k : Pubkey} (h : MarketOf chain (key 1) (key 10) k) : k ∈ marketKeys :=
  (by decide +kernel : ∀ k ∈ ours, (chain.acctOrEmpty k).data.size = Rec.Market.size.toNat → k ∈ marketKeys)
    k (of_owner h.1) h.2.1

theorem isPortfolio {k : Pubkey} (h : PortfolioOf chain (key 1) (key 10) k) : k ∈ [key 50, key 51] :=
  (by decide +kernel : ∀ k ∈ ours, (chain.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat →
    k ∈ [key 50, key 51]) k (of_owner h.1) h.2.1

/-- What some portfolios hold is at most what all of them hold. -/
theorem fewer {f : Pubkey → Nat} : ∀ {all ps : List Pubkey}, ps.Nodup → (∀ p ∈ ps, p ∈ all) →
    (ps.map f).sum ≤ (all.map f).sum
  | [], [], _, _ => Nat.le_refl _
  | [], p :: _, _, are => absurd (are p List.mem_cons_self) List.not_mem_nil
  | a :: all, ps, once, are => by
    have rest := fewer (f := f) (all := all) (once.erase a) fun p mem => by
      have parts := (List.Nodup.mem_erase_iff once).mp mem
      exact (List.mem_cons.mp (are p parts.2)).resolve_left parts.1
    have first := Percolator.Core.Proofs.SaneStep.sum_erase f a ps
    rw [List.map_cons, List.sum_cons]
    omega

theorem sums : ∀ k ∈ marketKeys,
    heldIn chain [key 50, key 51] k (Positions.units SIDE_LONG) ≤ (marketAt chain k).rawBasisLong.toNat ∧
    heldIn chain [key 50, key 51] k (Positions.units SIDE_SHORT) ≤ (marketAt chain k).rawBasisShort.toNat ∧
    heldIn chain [key 50, key 51] k (·.posPnl.toNat) ≤ (marketAt chain k).totalPosPnl.toNat ∧
    heldIn chain [key 50, key 51] k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤
      (marketAt chain k).activeLegs.toNat := by
  kernel_facts

theorem totals : ∀ p ∈ [key 50, key 51], SumsExact (chain.acctOrEmpty p).data := by
  kernel_facts

theorem free : ∀ p ∈ [key 50, key 51], ∀ j < 8, (positionIn (chain.acctOrEmpty p).data j).active = 0 →
    positionIn (chain.acctOrEmpty p).data j = noPosition := by kernel_facts

theorem once : ∀ p ∈ [key 50, key 51], ((positions chain p).map (·.marketId)).Nodup := by kernel_facts

theorem real : ∀ p ∈ [key 50, key 51], ∀ l ∈ positions chain p,
    MarketOf chain (key 1) (key 10) l.market ∧ l.marketId = (marketAt chain l.market).marketId ∧
    (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧ (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
    (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
    (l.side ≠ SIDE_FLAT → (marketAt chain l.market).status ≠ STATUS_RESOLVED) ∧
    l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 := by kernel_facts

theorem limits : ∀ k ∈ marketKeys, Limits (marketAt chain k) := by
  kernel_facts [Limits]

theorem sane : Sane chain (key 1) (key 10) := by
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => limits k (isMarket hk), fun k hk => ?_⟩
  · have are := fun p h => isPortfolio (all p h)
    obtain ⟨a, b, c, d⟩ := sums k (isMarket hk)
    exact ⟨Nat.le_trans (fewer once are) a, Nat.le_trans (fewer once are) b, Nat.le_trans (fewer once are) c,
      Nat.le_trans (fewer once are) d⟩
  · have mem := isPortfolio hp
    exact ⟨totals p mem, free p mem, once p mem, real p mem⟩
  · have held : ∀ k ∈ key 10 :: (marketKeys ++ [key 50, key 51]), (chain.acctOrEmpty k).lamports ≠ 0 := by
      decide +kernel
    refine held k (List.mem_cons.mpr ?_)
    exact hk.imp (·.1) fun is => List.mem_append.mpr (is.imp isMarket isPortfolio)

theorem happened : trade.Happened := ⟨ok, sane, by unfold NotATokenProgram; decide +kernel⟩

/-! ### The chain after -/

/-- The parts of the run, said of the chain and the matcher of the example. -/
theorem ran_is : ∃ b c₂ out bytes, OfferCall.before call (reading chain) chain.slot = .ok b ∧
    AfterCall (calleeModel (key 40) answer) (key 40) bytes passed chain c₂ ∧
    OfferCall.after call (reading chain) (reading c₂) b () = .ok out ∧
    Replied chain c₂ trade.committed (key 1) out := by
  obtain ⟨_, b, c₂, out, before, -, -, called, -, -, -, last, replied⟩ :=
    Percolator.Core.Proofs.TradeWithMatcherRun.ran trade ok
  exact ⟨b, c₂, out, _, before, called, last, replied⟩

/-- An account after a successful call `t`: the program's data if it wrote the account, else what the called program
left. -/
theorem after_of (t : Call) (ok : t.ok) {c₂ : Chain} {pid : Pubkey} {o : List (Pubkey × ByteArray)}
    (replied : Replied t.c c₂ t.committed pid o)
    (alive : ∀ p ∈ o, ∃ a, c₂.accts p.1 = some a ∧ a.lamports ≠ 0)
    (small : ∀ k, (c₂.acctOrEmpty k).data.size ≤ (t.c.acctOrEmpty k).data.size + 10240)
    (stays : ∀ k, (c₂.acctOrEmpty k).lamports ≠ 0 ∨ c₂.acctOrEmpty k = t.c.acctOrEmpty k) (k : Pubkey) :
    (t.after.acctOrEmpty k).data = (o.lookup k).getD (c₂.acctOrEmpty k).data := by
  cases found : o.lookup k with
  | some d =>
    have mem := mem_of_lookup found
    obtain ⟨a, was, some_⟩ := alive (k, d) mem
    have now : t.committed.acctOrEmpty k = { a with data := d } := by
      simp only [Chain.acctOrEmpty, replied.written (k, d) mem a was]
    rw [t.after_acct ok (.inl (now ▸ some_)), now]
    rfl
  | none =>
    have other : k ∉ o.map Prod.fst := by
      intro mem
      obtain ⟨⟨k', d⟩, inside, rfl⟩ := List.mem_map.mp mem
      have no := List.lookup_eq_none_iff.mp found _ inside
      simp at no
    have same : t.committed.acctOrEmpty k = c₂.acctOrEmpty k := replied.others k other (small k)
    rw [t.after_acct ok (same ▸ stays k), same]
    rfl

theorem others_stay {bytes : List UInt8} {c₂ : Chain}
    (called : AfterCall (calleeModel (key 40) answer) (key 40) bytes passed chain c₂) :
    ∀ k, k ≠ key 41 → c₂.acctOrEmpty k = chain.acctOrEmpty k := FixedMatcher.others_stay (by decide) called

/-- `answered` differs from `chain` only in the matcher's account. -/
theorem answered_same {k : Pubkey} (is : k ≠ key 41) : answered.acctOrEmpty k = chain.acctOrEmpty k := by
  have no : (key 41 == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm is)
  have first : chain.accts k = (accountsWith old).find? fun a => a.key == k := rfl
  have then_ : answered.accts k = (accountsWith quotes).find? fun a => a.key == k := rfl
  have same : ((accountsWith old).find? fun a => a.key == k) =
      (accountsWith quotes).find? fun a => a.key == k := by
    simp only [accountsWith, List.cons_append, List.find?_cons, ctx, no]
  simp only [Chain.acctOrEmpty, first, then_, same]

theorem facts : ∀ k ∈ [key 11, key 12, key 50, key 51], k ≠ key 41 ∧ (chain.acctOrEmpty k).lamports ≠ 0 := by
  decide +kernel

theorem there {c : Chain} {k : Pubkey} (h : (c.acctOrEmpty k).lamports ≠ 0) :
    ∃ a, c.accts k = some a ∧ a.lamports ≠ 0 := by
  cases e : c.accts k with
  | none =>
    simp only [Chain.acctOrEmpty, e] at h
    exact absurd rfl h
  | some a =>
    simp only [Chain.acctOrEmpty, e] at h
    exact ⟨a, rfl, h⟩

theorem room : (chain.acctOrEmpty (key 41)).data.size = quotes.length := ctx_before.2.2.trans quotes_length.symm

/-- The accounts after the call hold what was computed: the four written ones, and the matcher's `quotes`. -/
theorem after_data {o : List (Pubkey × ByteArray)} {b : OfferCall.Asked Impl.TradeRecords.Read Impl.TradeRecords.St}
    (before : OfferCall.before call (reading chain) chain.slot = .ok b) (number : b.read.seq = 6)
    (last : OfferCall.after call (reading chain) (reading answered) b () = .ok o)
    (keys : o.map Prod.fst = [key 11, key 12, key 50, key 51]) (k : Pubkey) :
    (trade.after.acctOrEmpty k).data = (o.lookup k).getD (answered.acctOrEmpty k).data := by
  obtain ⟨b', c₂, out, bytes, before', called, last', replied⟩ := ran_is
  have same : b = b' := Except.ok.inj (before.symm.trans before')
  subst same
  have same : o = out := Except.ok.inj (last.symm.trans ((goes_on called number).2.2.symm.trans last'))
  subst same
  have others := others_stay called
  obtain ⟨lamports, -, holds⟩ := left called
  have between : (c₂.acctOrEmpty k).data = (answered.acctOrEmpty k).data := by
    by_cases is : k = key 41
    · rw [is, holds, ctx_answered]
    · rw [others k is, answered_same is]
  rw [← between]
  refine after_of trade ok replied (fun p mem => ?_) (fun j => ?_) (fun j => ?_) k
  · obtain ⟨no, some_⟩ := facts p.1 (keys ▸ List.mem_map_of_mem (f := Prod.fst) mem)
    exact there (others p.1 no ▸ some_)
  · change _ ≤ (chain.acctOrEmpty j).data.size + 10240
    by_cases is : j = key 41
    · rw [is, holds, room]
      exact Nat.le_add_right _ _
    · rw [others j is]
      exact Nat.le_add_right _ _
  · by_cases is : j = key 41
    · refine .inl ?_
      rw [is, lamports]
      decide
    · exact .inr (others j is)

theorem afterOf_data (o : List (Pubkey × ByteArray)) (keys : o.map Prod.fst = [key 11, key 12, key 50, key 51])
    (k : Pubkey) : ((afterOf o).acctOrEmpty k).data = (o.lookup k).getD (answered.acctOrEmpty k).data := by
  have new : (afterOf o).accts k = ((accountsWith quotes).find? (fun a => a.key == k)).map
      fun a => { a with data := (o.lookup a.key).getD a.data } := by
    change ((accountsWith quotes).map fun a : ChainAcct => { a with data := (o.lookup a.key).getD a.data }).find?
      (fun a => a.key == k) = _
    rw [List.find?_map]
    rfl
  have old : answered.accts k = (accountsWith quotes).find? (fun a => a.key == k) := rfl
  simp only [Chain.acctOrEmpty, new, old]
  cases e : (accountsWith quotes).find? (fun a => a.key == k) with
  | some a =>
    have same : a.key = k := eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) e)
    simp only [Option.map_some, same]
  | none =>
    have : o.lookup k = none := by
      refine List.lookup_eq_none_iff.mpr fun p mem => bne_iff_ne.mpr fun is => ?_
      have listed : p.1 ∈ o.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) mem
      rw [keys, ← is] at listed
      have all : ∀ j ∈ [key 11, key 12, key 50, key 51],
          ((accountsWith quotes).find? fun a => a.key == j).isSome := by decide +kernel
      have := all k listed
      rw [e] at this
      cases this
    rw [this]
    rfl

/-- Exactly the initial margins are there in cash, and a gain is unpaid. -/
theorem exact_ : cash trade.after (key 50) = TradeText.initialMargins trade.after (key 50) ∧
    cash trade.after (key 50) < equity trade.after (key 50) := by
  obtain ⟨o, b, before, number, last, keys, less⟩ := checked
  have same : ∀ k, (trade.after.acctOrEmpty k).data = ((afterOf o).acctOrEmpty k).data := fun k => by
    rw [after_data before number last keys, afterOf_data o keys]
  have money : cash trade.after (key 50) = cash (afterOf o) (key 50) := by
    simp only [cash, portfolioAt, same]
  have margins : TradeText.initialMargins trade.after (key 50) = TradeText.initialMargins (afterOf o) (key 50) := by
    simp only [TradeText.initialMargins, Positions.positions, marketAt, same]
  have all : equity trade.after (key 50) = equity (afterOf o) (key 50) := by
    simp only [equity, cash, portfolioAt, Positions.positions, same]
  rw [money, margins, all]
  exact less

/-! ### The sentences are about something -/

/-- The two fills. -/
def fills : List Fill := fillsAt (key 50) (key 51) trade.orders ⟨⟨quotes⟩⟩

theorem ctx_after : trade.ctx.new.data = ⟨⟨quotes⟩⟩ := by
  obtain ⟨o, b, before, number, last, keys, -⟩ := checked
  have kept : o.lookup (key 41) = none := by
    refine List.lookup_eq_none_iff.mpr fun p mem => bne_iff_ne.mpr fun is => ?_
    have listed : p.1 ∈ o.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) mem
    rw [keys, ← is] at listed
    exact absurd listed (by decide)
  change (trade.after.acctOrEmpty (key 41)).data = _
  rw [after_data before number last keys, kept]
  exact ctx_answered

theorem fills_are : trade.fills = fills := by
  unfold Call.fills
  rw [ctx_after]
  rfl

theorem closes : (∃ f ∈ fills, 0 < f.bothClose chain) ∧ ∃ f ∈ fills, 0 < f.bothOpen chain := by
  kernel_facts [Fill.bothClose, Fill.bothOpen, Fill.handedOver, position, legsIn]

theorem onlyReduces : ∃ o ∈ trade.orders, o.flag1 := by decide +kernel

theorem opens : ∃ f ∈ fills, 0 < f.adds chain (key 50) := by
  kernel_facts [Fill.adds, Fill.bothClose, Fill.bothOpen, Fill.handedOver, position, legsIn]

end Percolator.Core.Audit.TradeOp23.Example

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Audit.TradeOp23.Example."
