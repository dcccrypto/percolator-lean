import Percolator.Core.Proofs.DexSol
import LeanSVM.Verify.HandlerMeets
import Percolator.Core.Audit.Cranks
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.SaneStep
import Percolator.Core.Proofs.Words
import Percolator.Core.Proofs.Program

/-! # Proofs of `Percolator.Core.Audit.Cranks`: Ops 5 and 14 -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Cranks
open Percolator.Core.Proofs (MoneyBooked)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.HandlerContract Percolator.Core.Proofs Percolator.Core.Proofs.SaneStep
open LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Impl
open Percolator.Core.Impl.NewPortfolio Percolator.Core.Impl.StartWindDown
open LeanSVM.Verify.DslPubkeyQuery

/-- A call leaves the slot of the chain as it is. -/
theorem slot_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) : d.after.slot = d.c.slot := by
  unfold Attempt.after Attempt.committed
  split <;> rfl

/-! ## A step that changes one market and nothing that is counted -/

/-- The account that changes is a market, or nothing that is counted. All the others keep what they had. -/
theorem sane_market {c c' : Chain} {pid dex m : Pubkey} (sane : Sane c pid dex) (slot : c'.slot = c.slot)
    (size : (c.acctOrEmpty m).data.size = Rec.Market.size.toNat)
    (size' : (c'.acctOrEmpty m).data.size = Rec.Market.size.toNat ∨ (c'.acctOrEmpty m).data.size = 0)
    (others : ∀ k, k ≠ m → c'.acctOrEmpty k = c.acctOrEmpty k ∨
      ((c.acctOrEmpty k).lamports = 0 ∧ (c'.acctOrEmpty k).data.size = 0))
    (fwd : MarketOf c' pid dex m → MarketOf c pid dex m)
    (new : MarketOf c pid dex m → MarketOf c' pid dex m ∧ (c'.acctOrEmpty m).lamports ≠ 0 ∧
      (marketAt c' m).marketId = (marketAt c m).marketId ∧
      (marketAt c' m).rawBasisLong = (marketAt c m).rawBasisLong ∧
      (marketAt c' m).rawBasisShort = (marketAt c m).rawBasisShort ∧
      (marketAt c' m).totalPosPnl = (marketAt c m).totalPosPnl ∧
      (marketAt c' m).activeLegs = (marketAt c m).activeLegs ∧
      ((marketAt c m).status ≠ STATUS_RESOLVED → (marketAt c' m).status ≠ STATUS_RESOLVED) ∧
      (marketAt c' m).premiumSlot = (marketAt c m).premiumSlot ∧ Limits (marketAt c' m)) : Sane c' pid dex := by
  obtain ⟨sums, shapes, limits, rich⟩ := sane
  have small : ∀ {c : Chain} {k}, (c.acctOrEmpty k).data.size = Rec.Market.size.toNat → ¬ PortfolioOf c pid dex k :=
    fun s h => absurd (s.symm.trans h.2.1) (by decide)
  have empty : ∀ {c : Chain} {k}, (c.acctOrEmpty k).data.size = 0 →
      ¬ MarketOf c pid dex k ∧ ¬ PortfolioOf c pid dex k := fun s =>
    ⟨fun h => absurd (s.symm.trans h.2.1) (by decide), fun h => absurd (s.symm.trans h.2.1) (by decide)⟩
  have notPfl : ¬ PortfolioOf c pid dex m := small size
  have notPfl' : ¬ PortfolioOf c' pid dex m := size'.elim small fun s => (empty s).2
  -- an account other than `m` that is a record before or after is the same record both times
  have kept : ∀ k, k ≠ m → (MarketOf c pid dex k ∨ PortfolioOf c pid dex k) ∨
      (MarketOf c' pid dex k ∨ PortfolioOf c' pid dex k) → c'.acctOrEmpty k = c.acctOrEmpty k := fun k ne h => by
    rcases others k ne with same | ⟨broke, gone⟩
    · exact same
    rcases h with h | h
    · exact absurd broke (rich k (.inr h))
    · exact h.elim (fun h => absurd h (empty gone).1) (fun h => absurd h (empty gone).2)
  have records : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k → marketAt c' k = marketAt c k ∧
      (MarketOf c' pid dex k ↔ MarketOf c pid dex k) ∧ (PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      positions c' k = positions c k := fun k e => by
    simp only [marketAt, MarketOf, PortfolioOf, portfolioAt, positions, e, and_self]
  have portfolio : ∀ p, PortfolioOf c' pid dex p → PortfolioOf c pid dex p ∧ c'.acctOrEmpty p = c.acctOrEmpty p :=
    fun p h => by
      have ne : p ≠ m := fun e => notPfl' (e ▸ h)
      have same := kept p ne (.inr (.inr h))
      exact ⟨(records p same).2.2.1.mp h, same⟩
  have market : ∀ k, MarketOf c' pid dex k → MarketOf c pid dex k ∧
      (marketAt c' k).marketId = (marketAt c k).marketId ∧
      (marketAt c' k).rawBasisLong = (marketAt c k).rawBasisLong ∧
      (marketAt c' k).rawBasisShort = (marketAt c k).rawBasisShort ∧
      (marketAt c' k).totalPosPnl = (marketAt c k).totalPosPnl ∧
      (marketAt c' k).activeLegs = (marketAt c k).activeLegs ∧
      (Limits (marketAt c' k) ∧ (marketAt c' k).premiumSlot.toNat ≤ c'.slot.toNat) := fun k h => by
    by_cases e : k = m
    · subst e
      have old := fwd h
      obtain ⟨_, _, a, b, c1, d, e1, _, ps, lim⟩ := new old
      exact ⟨old, a, b, c1, d, e1, lim, by rw [ps, slot]; exact (limits k old).2⟩
    have same := kept k e (.inr (.inl h))
    have old := (records k same).2.1.mp h
    rw [(records k same).1]
    exact ⟨old, rfl, rfl, rfl, rfl, rfl, by rw [slot]; exact limits k old⟩
  have forward : ∀ k, MarketOf c pid dex k → MarketOf c' pid dex k ∧
      (marketAt c' k).marketId = (marketAt c k).marketId ∧
      ((marketAt c k).status ≠ STATUS_RESOLVED → (marketAt c' k).status ≠ STATUS_RESOLVED) := fun k h => by
    by_cases e : k = m
    · subst e
      obtain ⟨a, _, b, _, _, _, _, s, _, _⟩ := new h
      exact ⟨a, b, s⟩
    have same := kept k e (.inl (.inl h))
    rw [(records k same).1]
    exact ⟨(records k same).2.1.mpr h, rfl, id⟩
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => (market k hk).2.2.2.2.2.2, fun k hk => ?_⟩
  · obtain ⟨old, _, b, c1, d, e1, _⟩ := market k hk
    have held : ∀ f, heldIn c' ps k f = heldIn c ps k f := fun f => by
      unfold heldIn
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      rw [(records p (portfolio p (all p hp)).2).2.2.2]
    simp only [held, b, c1, d, e1]
    exact sums ps once (fun p hp => (portfolio p (all p hp)).1) k old
  · obtain ⟨old, same⟩ := portfolio p hp
    obtain ⟨exact_, free, once, each⟩ := shapes p old
    rw [same, (records p same).2.2.2]
    refine ⟨exact_, free, once, fun x hx => ?_⟩
    obtain ⟨a, b, c1, c2, c3, c4⟩ := each x hx
    obtain ⟨a', id_, live⟩ := forward _ a
    exact ⟨a', b.trans id_.symm, c1, c2, c3, fun ne => live (c4.1 ne), c4.2⟩
  · rcases hk with ⟨eDex, isDex⟩ | hk
    · have ne : k ≠ m := size'.elim (fun s => ne_dex_size isDex s (by decide))
        fun s => ne_dex_size isDex s (by decide)
      rcases others k ne with same | ⟨-, gone⟩
      · exact dex_rich (rich k) eDex isDex same
      · exact absurd (gone.symm.trans isDex.2.1) (by decide)
    by_cases e : k = m
    · subst e
      rcases hk with h | h
      · exact (new (fwd h)).2.1
      · exact absurd h notPfl'
    have same := kept k e (.inr hk)
    rw [same]
    exact rich k (.inr (hk.imp (records k same).2.1.mp (records k same).2.2.1.mp))

/-! ## Op 5: what is stored -/

/-- A byte outside every stored word stays. -/
theorem read_outside (i : Nat) : ∀ (fs : Contract.Words) (d : ByteArray), i < d.size →
    (∀ f ∈ fs, f.1.toNat + 8 ≤ i ∨ i < f.1.toNat) →
    byteArrayRead (DslLifecycle.applyWordsBytes d fs) i = byteArrayRead d i
  | [], _, _, _ => rfl
  | f :: rest, d, inside, apart => by
    have size : (patch d f.1.toNat (u64ToLeBytes f.2)).size = d.size := patch_size _ _ _
    refine (read_outside i rest _ (size.symm ▸ inside) fun g hg => apart g (List.mem_cons_of_mem _ hg)).trans ?_
    have here : byteArrayRead d i = d[i] := by
      unfold byteArrayRead
      exact dite_eq_left inside
    have length : (u64ToLeBytes f.2).length = 8 := rfl
    rw [here, HandlerContract.patch_byte inside]
    rcases apart f List.mem_cons_self with under | over
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega)]
      rfl
    · exact ite_eq_right (by omega)

theorem zero_offsets : ∀ (n : Nat) (off : UInt64), off.toNat + 8 * n < 2 ^ 64 → ∀ f ∈ Writes.zeroWordList off n [],
    off.toNat ≤ f.1.toNat ∧ f.1.toNat + 8 ≤ off.toNat + 8 * n ∧ f.2 = 0
  | 0, _, _, _, h => nomatch h
  | n + 1, off, small, f, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Nat.le_refl _, show off.toNat + 8 ≤ off.toNat + 8 * (n + 1) by omega, rfl⟩
    · have next : (off + 8).toNat = off.toNat + 8 := by
        rw [UInt64.toNat_add]
        exact Nat.mod_eq_of_lt (show off.toNat + 8 < 2 ^ 64 by omega)
      have := zero_offsets n (off + 8) (by omega) f h
      exact ⟨by omega, by omega, this.2.2⟩

theorem read_zeroed (i : Nat) : ∀ (n : Nat) (off : UInt64) (d : ByteArray), off.toNat + 8 * n < 2 ^ 64 →
    off.toNat ≤ i → i < off.toNat + 8 * n → i < d.size →
    byteArrayRead (DslLifecycle.applyWordsBytes d (Writes.zeroWordList off n [])) i = 0
  | 0, _, _, _, low, high, _ => by omega
  | n + 1, off, d, small, low, high, inside => by
    have size : (patch d off.toNat (u64ToLeBytes 0)).size = d.size := patch_size _ _ _
    have next : (off + 8).toNat = off.toNat + 8 := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (show off.toNat + 8 < 2 ^ 64 by omega)
    change byteArrayRead (DslLifecycle.applyWordsBytes (patch d off.toNat (u64ToLeBytes 0))
      (Writes.zeroWordList (off + 8) n [])) i = 0
    by_cases later : off.toNat + 8 ≤ i
    · exact read_zeroed i n (off + 8) _ (by omega) (by omega) (by omega) (size.symm ▸ inside)
    · rw [read_outside i _ _ (size.symm ▸ inside)]
      · have length : (u64ToLeBytes 0).length = 8 := rfl
        have inWord : i - off.toNat < 8 := by omega
        rw [HandlerContract.patch_byte inside, ite_eq_left low]
        have zero : ∀ k, k < 8 → (u64ToLeBytes 0)[k]? = some 0 := by decide
        rw [zero _ inWord]
        rfl
      · intro f hf
        have := zero_offsets n (off + 8) (by omega) f hf
        exact .inr (by omega)

/-- The words of Op 5: the places are zeroed, then the header is written. -/
theorem empty_words (s : Impl.NewPortfolio.Seen) : (emptyPortfolio s).words =
    Writes.zeroWordList Rec.Portfolio.size 96 [] ++
      (Rec.Portfolio.init { (default : Rec.Portfolio) with dex := s.dexKey, owner := s.ownerKey }).words := rfl

theorem header_fits (r : Rec.Portfolio) (n : Nat) (big : 136 ≤ n) :
    Contract.Fits n (Rec.Portfolio.init r).words := by
  unfold Rec.Portfolio.init
  exact Rec.Portfolio.set_fits _ n big

theorem empty_fits (s : Impl.NewPortfolio.Seen) : Contract.Fits Rec.Portfolio.accountSize.toNat (emptyPortfolio
    s).words := by
  intro f hf
  rw [empty_words] at hf
  rcases List.mem_append.mp hf with h | h
  · exact (zero_offsets 96 Rec.Portfolio.size (by decide) f h).2.1
  · exact Nat.le_trans (header_fits _ 136 (Nat.le_refl _) f h) (by decide)

/-- The data after Op 5, from any account of the right size. -/
def emptied (d : ByteArray) (s : Impl.NewPortfolio.Seen) : ByteArray :=
  DslLifecycle.applyWordsBytes d (emptyPortfolio s).words

theorem emptied_header (d : ByteArray) (s : Impl.NewPortfolio.Seen) (size : d.size = 904) :
    Rec.Portfolio.readBytes (emptied d s) =
      { (default : Rec.Portfolio) with dex := s.dexKey, owner := s.ownerKey } := by
  rw [emptied, empty_words, DslLifecycle.applyWordsBytes_append]
  have big : Rec.Portfolio.size.toNat ≤
      (DslLifecycle.applyWordsBytes d (Writes.zeroWordList Rec.Portfolio.size 96 [])).size := by
    rw [DslLifecycle.applyWordsBytes_size, size]
    decide
  exact Rec.Portfolio.readBytes_init _ _ big

theorem emptied_places (d : ByteArray) (s : Impl.NewPortfolio.Seen) (size : d.size = 904) (i : Nat)
    (low : 136 ≤ i) : byteArrayRead (emptied d s) i = 0 := by
  by_cases high : i < 904
  · rw [emptied, empty_words, DslLifecycle.applyWordsBytes_append]
    have inside : i < (DslLifecycle.applyWordsBytes d (Writes.zeroWordList Rec.Portfolio.size 96 [])).size := by
      rw [DslLifecycle.applyWordsBytes_size, size]
      exact high
    rw [read_outside i _ _ inside]
    · exact read_zeroed i 96 Rec.Portfolio.size d (by decide) low high (size.symm ▸ high)
    · exact fun f hf => .inl (Nat.le_trans (header_fits _ 136 (Nat.le_refl _) f hf) low)
  · unfold byteArrayRead
    refine dite_eq_right ?_
    rw [emptied, DslLifecycle.applyWordsBytes_size, size]
    exact high

theorem emptied_place (d : ByteArray) (s : Impl.NewPortfolio.Seen) (size : d.size = 904) (j : Nat)
    (small : j < 8) : positionIn (emptied d s) j = noPosition := by
  have zero := emptied_places d s size
  generalize emptied d s = after at zero
  rw [Words.positionIn_eq]
  match j, small with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp (disch := decide) only [Words.legFrom, byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32,
        byteArrayReadU16,
      zero]
    rfl

/-! ## Op 5: the call -/

theorem initEntry_eq : initEntry = exactly Impl.NewPortfolio.Init.count
    (Handler.entry init LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 3 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_init : Attempt.Routes Percolator.Core.program IxOp.initPortfolio (exactly Impl.NewPortfolio.Init.count
    (Handler.entry init LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument) :=
  initEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem init_safe (now : UInt64) : (init now).toUpdateN.Safe := by
  refine (init now).toVerifiedHandlerN.safe (tSpecs := fun _ => unused)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.tail _ (List.Mem.head _)) (fun _ => rfl) (fun _ => rfl) (fun _ s _ _ _ _ _ _ _ _ => ?_)
  exact empty_fits s

theorem init_bounded (now : UInt64) : (init now).toUpdateN.Bounded := by
  refine (init now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [init, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Dex.size.toNat by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ Rec.Portfolio.accountSize.toNat by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct Impl.NewPortfolio.Init.dex).data.size = Rec.Dex.size :=
      (sat _ (List.Mem.head _)).exactSize _ rfl
    simp only [init]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct Impl.NewPortfolio.Init.dex).data.size).toNat
      rw [held]
      decide

theorem readKey_eval (x : Query.Inputs (Fin Impl.NewPortfolio.Init.count)) (i : Fin Impl.NewPortfolio.Init.count) :
    (DslPubkeyQuery.readKey (l := 1) i).eval x = .ok (x.key i) := rfl

private theorem dex_signed (d : NewPfl) : d.inputs.signer Impl.NewPortfolio.Init.dex = true ↔ d.dex.signed := by
  have spec : ({ signer := true } : AccountSpec (Fin Impl.NewPortfolio.Init.count)).Sat d.inputs
      Impl.NewPortfolio.Init.dex ↔ d.dex.signed := by
    spec_facts []
    exact Iff.rfl
  exact ⟨fun h => spec.mp (by constructor <;> simp_all [OwnerReq.needsLamports]), fun h => (spec.mpr h).signer rfl⟩

private theorem init_reads (d : NewPfl) (v : Impl.NewPortfolio.Seen)
    (read : (init d.c.slot).read.eval d.inputs = .ok v) :
    UInt64.ofNat d.ix.size = 1 ∧ (d.dex.before.closed = 0 ∨ d.dex.signed) ∧ v = ⟨d.dex.key, d.owner.key⟩ := by
  simp only [init] at read
  reads_ok [readKey_eval, Rec.Dex.q.closed] at read
  obtain ⟨len, _, _, signs, closed, _, rfl⟩ := read
  refine ⟨len, closed.imp id fun yes => ?_, rfl⟩
  have signed : d.inputs.signer Impl.NewPortfolio.Init.dex = true := (Except.ok.inj signs).trans yes
  exact dex_signed d |>.mp signed

private theorem init_reads_ok (d : NewPfl) (len : UInt64.ofNat d.ix.size = 1)
    (closed : d.dex.before.closed = 0 ∨ d.dex.signed) :
    (init d.c.slot).read.eval d.inputs = .ok ⟨d.dex.key, d.owner.key⟩ := by
  simp only [init]
  reads_ok [readKey_eval, Rec.Dex.q.closed]
  exact ⟨len, default, _, rfl, closed.imp id (dex_signed d).mpr, default, rfl⟩

private theorem init_meets_iff (d : NewPfl) : d.Meets (init d.c.slot) ↔
    d.metas.length = 3 ∧ d.Distinct ∧
    (IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
      (d.pfl.writable ∧ d.pfl.signed ∧ IsRecord d.pfl.old d.pid Rec.Portfolio.accountSize 0) ∧ d.owner.signed) ∧
    UInt64.ofNat d.ix.size = 1 ∧ (d.dex.before.closed = 0 ∨ d.dex.signed) := by
  have specs : (∀ p ∈ (init d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker ∧
      (d.pfl.writable ∧ d.pfl.signed ∧ IsRecord d.pfl.old d.pid Rec.Portfolio.accountSize 0) ∧ d.owner.signed := by
    spec_facts [init, Rec.Dex.account, Rec.Dex.accountOf, unused]
    exact Iff.rfl
  constructor
  · rintro ⟨count, distinct, sat, v, w, read, _⟩
    exact ⟨count, distinct, specs.mp sat, (init_reads d v read).1, (init_reads d v read).2.1⟩
  · rintro ⟨count, distinct, sat, len, closed⟩
    exact ⟨count, distinct, specs.mpr sat, _, (), init_reads_ok d len closed, rfl⟩

theorem init_met (d : NewPfl) (ok : d.ok) : d.Meets (init d.c.slot) :=
  d.met_routed init routes_init (init_safe _) (init_bounded _) ok

theorem init_works : NewPfl.Works := by
  intro d
  constructor
  · intro ok
    obtain ⟨count, distinct, ⟨dex, ⟨writable, signed, live, owned, size, blank⟩, owner⟩, len, closed⟩ :=
      (init_meets_iff d).mp (init_met d ok)
    exact ⟨count, distinct, (d.ix_size_iff 1 (by decide)).mp len, writable, signed, owner, dex, live, owned, size,
      blank, closed⟩
  · intro ⟨count, distinct, one, writable, signed, owner, dex, live, owned, size, blank, closed⟩
    refine d.meets_routed init routes_init (init_safe _) (init_bounded _) (fun _ _ _ => rfl)
      (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide) ?_
    exact (init_meets_iff d).mpr ⟨count, distinct, ⟨dex, ⟨writable, signed, live, owned, size, blank⟩, owner⟩,
      (d.ix_size_iff 1 (by decide)).mpr one, closed⟩

theorem init_effect : NewPfl.Effect := by
  intro d ok
  obtain ⟨_, _, ⟨_, ⟨_, _, record⟩, _⟩, _⟩ := (init_meets_iff d).mp (init_met d ok)
  have ran := d.ran_routed routes_init ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 3 < 2 ^ 64 by decide)
  obtain ⟨count, v, w, saw, _, read, _, _, _, wrote⟩ := Handler.ran_quiet init (init_safe _)
    (init_bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 3 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have target : d.key Impl.NewPortfolio.Init.pfl =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 3 count) 3).key Impl.NewPortfolio.Init.pfl := key _
  have value : v = ⟨d.dex.key, d.owner.key⟩ := (init_reads d v read).2.2
  subst value
  obtain ⟨live, owned, size, _⟩ := record
  have size' : d.pfl.old.data.size = 904 := size
  have big : Rec.Portfolio.size.toNat ≤ d.pfl.old.data.size := by
    rw [size']
    decide
  have listed : (d.key Impl.NewPortfolio.Init.pfl, (emptyPortfolio ⟨d.dex.key, d.owner.key⟩).words) ∈
      List.ofFn (fun i : Fin 1 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 3 count) 3).key
          ((init d.c.slot).targets i),
         ((init d.c.slot).fields i ⟨d.dex.key, d.owner.key⟩ d.c.slot w).words)) := by
    rw [target]
    exact List.mem_cons_self
  have data := d.newData ok wrote listed (List.not_mem_nil) live Rec.Portfolio.readBytes
  have newData : d.pfl.new.data = emptied d.pfl.old.data ⟨d.dex.key, d.owner.key⟩ :=
    (congrArg ChainAcct.data data).trans (TypedRecord.afterWrites_eq _ _)
  have after : d.pfl.after = { Rec.Portfolio.readBytes ByteArray.empty with
      dex := d.dex.key, owner := d.owner.key } := by
    change Rec.Portfolio.readBytes d.pfl.new.data = _
    rw [newData, emptied_header _ _ size']
    rfl
  refine ⟨after, fun j small => ?_, ⟨?_, ?_, ?_, ?_⟩,
    d.onlyData ok wrote listed (List.not_mem_nil) live Rec.Portfolio.readBytes, ?_⟩
  · rw [newData]
    exact emptied_place _ _ size' j small
  · change d.pfl.new.lamports ≠ 0
    rw [data]
    exact live
  · rw [data]
    exact owned
  · rw [newData, emptied, DslLifecycle.applyWordsBytes_size]
    exact size
  · rw [newData, emptied, empty_words, DslLifecycle.applyWordsBytes_append]
    refine Rec.Portfolio.init_marker _ _ ?_
    rw [DslLifecycle.applyWordsBytes_size]
    exact big
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    change _ ∈ [d.key Impl.NewPortfolio.Init.pfl]
    rw [target]
    exact List.mem_singleton.mpr rfl

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

/-- A portfolio without positions adds nothing to a sum. -/
theorem held_without {c c' : Chain} (ps : List Pubkey) (k : Pubkey) (f : Percolator.Rec.Leg → Nat) (p : Pubkey)
    (empty : positions c' p = []) (same : ∀ q ∈ ps, q ≠ p → positions c' q = positions c q) :
    heldIn c' ps k f = heldIn c (ps.filter (· ≠ p)) k f := by
  have gone : ∀ xs : List Pubkey, (∀ q ∈ xs, q ≠ p → positions c' q = positions c q) →
      (xs.map fun q => (((positions c' q).filter (·.market = k)).map f).sum).sum =
        ((xs.filter (· ≠ p)).map fun q => (((positions c q).filter (·.market = k)).map f).sum).sum := by
    intro xs
    induction xs with
    | nil => exact fun _ => by simp only [List.map_nil, List.filter_nil]
    | cons q xs ih =>
      intro same
      have rest := ih fun r hr => same r (List.mem_cons_of_mem _ hr)
      by_cases e : q = p
      · rw [List.filter_cons_of_neg (by simpa using e), List.map_cons, List.sum_cons, rest, e, empty]
        simp only [List.filter_nil, List.map_nil, List.sum_nil, Nat.zero_add]
      · rw [List.filter_cons_of_pos (by simpa using e), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
          rest, same q List.mem_cons_self e]
  exact gone ps same

theorem init_money (d : NewPfl) (ok : d.ok) (dex vault : Pubkey) (apart : vault ≠ d.pfl.key) :
    MoneyBooked d.pid dex vault [d.pfl.key] d.c d.after := by
  obtain ⟨_, _, ⟨_, ⟨_, _, record⟩, _⟩, _⟩ := (init_meets_iff d).mp (init_met d ok)
  obtain ⟨_, _, record', _, only⟩ := init_effect d ok
  have size : (d.c.acctOrEmpty d.pfl.key).data.size = 904 := record.2.2.1
  have size' : (d.after.acctOrEmpty d.pfl.key).data.size = 904 := record'.2.2.1
  have nothing : ∀ c' : Chain, (c'.acctOrEmpty d.pfl.key).data.size = 904 → ¬ MarketOf c' d.pid dex d.pfl.key :=
    fun c' s p => absurd (s.symm.trans p.2.1) (by decide)
  have before : owedBy d.c d.pid dex d.pfl.key = 0 := by
    have blank : byteArrayReadU32 (d.c.acctOrEmpty d.pfl.key).data 0 = 0 := record.2.2.2
    have no : ¬ PortfolioOf d.c d.pid dex d.pfl.key := fun p => by
      exact absurd (blank.symm.trans p.2.2.1) (by decide)
    unfold owedBy
    rw [ite_eq_right (nothing _ size), ite_eq_right no]
  have after : owedBy d.after d.pid dex d.pfl.key = 0 := by
    have empty : (portfolioAt d.after d.pfl.key).capital = 0 ∧ (portfolioAt d.after d.pfl.key).totalLockedMm = 0 := by
      have now : Rec.Portfolio.readBytes (d.after.acctOrEmpty d.pfl.key).data =
          { Rec.Portfolio.readBytes ByteArray.empty with dex := d.dex.key, owner := d.owner.key } :=
        (init_effect d ok).1
      unfold portfolioAt
      rw [now]
      exact ⟨rfl, rfl⟩
    unfold owedBy
    rw [ite_eq_right (nothing _ size')]
    split
    · simp only [empty.1, empty.2]
      rfl
    · rfl
  have other : ∀ k, k ≠ d.pfl.key → d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k ne =>
    d.after_of_onlyChanges ok only (by simpa using ne)
  refine ⟨?_, fun k out => ?_⟩
  · have token : tokens d.after vault = tokens d.c vault := by
      unfold tokens
      rw [other vault apart]
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, before, after, token]
  · have same := other k (by simpa using out)
    have market : marketAt d.after k = marketAt d.c k := by simp only [marketAt, same]
    have portfolio : portfolioAt d.after k = portfolioAt d.c k := by simp only [portfolioAt, same]
    have isMarket : MarketOf d.after d.pid dex k ↔ MarketOf d.c d.pid dex k := by simp only [MarketOf, marketAt, same]
    have isPortfolio : PortfolioOf d.after d.pid dex k ↔ PortfolioOf d.c d.pid dex k := by
      simp only [PortfolioOf, portfolioAt, same]
    unfold owedBy
    simp only [market, portfolio, isMarket, isPortfolio]

theorem init_sane (d : NewPfl) (ok : d.ok) (dex : Pubkey) (sane : Positions.Sane d.c d.pid dex) :
    Positions.Sane d.after d.pid dex := by
  obtain ⟨_, _, ⟨_, ⟨_, _, record⟩, _⟩, _⟩ := (init_meets_iff d).mp (init_met d ok)
  obtain ⟨now, places, record', _, only⟩ := init_effect d ok
  obtain ⟨sums, shapes, limits, rich⟩ := sane
  have size : (d.c.acctOrEmpty d.pfl.key).data.size = 904 := record.2.2.1
  have size' : (d.after.acctOrEmpty d.pfl.key).data.size = 904 := record'.2.2.1
  have blank : byteArrayReadU32 (d.c.acctOrEmpty d.pfl.key).data 0 = 0 := record.2.2.2
  have notPfl : ¬ PortfolioOf d.c d.pid dex d.pfl.key := fun p => by
    exact absurd (blank.symm.trans p.2.2.1) (by decide)
  have notMkt : ∀ c' : Chain, (c'.acctOrEmpty d.pfl.key).data.size = 904 → ¬ MarketOf c' d.pid dex d.pfl.key :=
    fun c' s p => absurd (s.symm.trans p.2.1) (by decide)
  have same : ∀ k, k ≠ d.pfl.key → marketAt d.after k = marketAt d.c k ∧
      (MarketOf d.after d.pid dex k ↔ MarketOf d.c d.pid dex k) ∧
      (PortfolioOf d.after d.pid dex k ↔ PortfolioOf d.c d.pid dex k) ∧ positions d.after k = positions d.c k ∧
      d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k ne => by
    have e := d.after_of_onlyChanges ok only (show k ∉ [d.pfl.key] by simpa using ne)
    simp only [marketAt, MarketOf, PortfolioOf, portfolioAt, positions, e, and_self]
  have market : ∀ k, MarketOf d.after d.pid dex k ↔ MarketOf d.c d.pid dex k := fun k => by
    by_cases e : k = d.pfl.key
    · subst e
      exact ⟨fun h => absurd h (notMkt _ size'), fun h => absurd h (notMkt _ size)⟩
    · exact (same k e).2.1
  have legs : ∀ j < 8, positionIn (d.after.acctOrEmpty d.pfl.key).data j = noPosition := places
  have none_ : positions d.after d.pfl.key = [] := by
    unfold positions
    refine List.filter_eq_nil_iff.mpr fun l hl => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    rw [legs j (List.mem_range.mp hj)]
    decide
  have portfolio : ∀ p, p ≠ d.pfl.key → PortfolioOf d.after d.pid dex p → PortfolioOf d.c d.pid dex p :=
    fun p ne h => (same p ne).2.2.1.mp h
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have old := (market k).mp hk
    have ne : k ≠ d.pfl.key := fun e => notMkt _ size (e ▸ old)
    have held : ∀ f, heldIn d.after ps k f = heldIn d.c (ps.filter (· ≠ d.pfl.key)) k f := fun f => by
      refine held_without ps k f d.pfl.key none_ fun q _ e => ?_
      exact (same q e).2.2.2.1
    simp only [held, (same k ne).1]
    refine sums _ (once.filter _) (fun p hp => ?_) k old
    obtain ⟨mem, ne'⟩ := List.mem_filter.mp hp
    exact portfolio p (of_decide_eq_true ne') (all p mem)
  · by_cases e : p = d.pfl.key
    · subst e
      have header : portfolioAt d.after d.pfl.key =
          { Rec.Portfolio.readBytes ByteArray.empty with dex := d.dex.key, owner := d.owner.key } := now
      have sum0 : ∀ g : Percolator.Rec.Leg → UInt64, sumOf g (d.after.acctOrEmpty d.pfl.key).data = 0 :=
        fun g => by
          rw [SaneStep.header_sum]
          have z : ∀ j ∈ List.range 8, SaneStep.active (d.after.acctOrEmpty d.pfl.key).data g j = 0 :=
            fun j hj => by
              unfold SaneStep.active
              rw [legs j (List.mem_range.mp hj)]
              rfl
          rw [List.map_congr_left z]
          rfl
      refine ⟨⟨?_, ?_, ?_, fun j hj => ?_⟩, fun j hj _ => legs j hj, by rw [none_]; exact List.nodup_nil,
        fun x hx => ?_⟩
      · change (portfolioAt d.after d.pfl.key).totalLockedMm.toNat = _
        rw [header, sum0]
        rfl
      · change (portfolioAt d.after d.pfl.key).totalMm.toNat = _
        rw [header, sum0]
        rfl
      · change (portfolioAt d.after d.pfl.key).totalIm.toNat = _
        rw [header, sum0]
        rfl
      · rw [legs j hj]
        exact fun _ => ⟨rfl, rfl, rfl⟩
      · rw [none_] at hx
        exact absurd hx List.not_mem_nil
    · have old := portfolio p e hp
      obtain ⟨exact_, free, once, each⟩ := shapes p old
      rw [(same p e).2.2.2.2, (same p e).2.2.2.1]
      refine ⟨exact_, free, once, fun x hx => ?_⟩
      obtain ⟨a, rest⟩ := each x hx
      have ne : x.market ≠ d.pfl.key := fun h => notMkt _ size (h ▸ a)
      rw [(same _ ne).1]
      exact ⟨(market _).mpr a, rest⟩
  · have old := (market k).mp hk
    have ne : k ≠ d.pfl.key := fun e => notMkt _ size (e ▸ old)
    rw [(same k ne).1, slot_after]
    exact limits k old
  · rcases hk with ⟨eDex, isDex⟩ | hk
    · exact dex_rich (rich k) eDex isDex (same k (ne_dex_size isDex size' (by decide))).2.2.2.2
    by_cases e : k = d.pfl.key
    · subst e
      exact record'.1
    · rw [(same k e).2.2.2.2]
      exact rich k (.inr (hk.imp (market k).mp (portfolio k e)))

/-- A dex, a blank portfolio account of this program, and an owner. -/
def dexAccount : ChainAcct :=
  ⟨key 21, key 1, 7, ⟨⟨(List.range Rec.Dex.size.toNat).map fun i =>
    ([(0, 0x50), (1, 0x44), (2, 0x45), (3, 0x58)].lookup i).getD 0⟩⟩, false⟩
def blankAccount : ChainAcct := ⟨key 22, key 1, 7, ⟨⟨List.replicate 904 0⟩⟩, false⟩

def newCall : NewPfl where
  c :=
    { slot := 77
      accts := fun k => [dexAccount, blankAccount].find? (·.key == k)
      keysConsistent := fun k a found => beq_iff_eq.mp (by have := List.find?_some found; exact this) }
  pid := key 1
  sg := [key 22, key 23]
  ix := ByteArray.mk #[IxOp.initPortfolio]
  metas := [{ key := key 21, isWritable := false }, { key := key 22, isWritable := true },
    { key := key 23, isWritable := false }]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem init_example : NewPfl.Example := by
  refine ⟨newCall, (init_works _).mpr ?_⟩
  unfold NewPfl.Allowed Attempt.Distinct IsRecord
  repeat' apply And.intro
  all_goals first
    | decide +kernel
    | exact rfl
    | exact List.mem_cons_self
    | exact List.mem_cons_of_mem _ List.mem_cons_self
    | exact .inl (by decide +kernel)

/-! ## Op 14 -/

theorem windDownEntry_eq : windDownEntry =
    exactly Impl.StartWindDown.Down.count (Handler.entry windDown LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 1 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_windDown : Attempt.Routes Percolator.Core.program IxOp.startWindDown
    (exactly Impl.StartWindDown.Down.count (Handler.entry windDown LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  windDownEntry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem windDown_safe (now : UInt64) : (windDown now).toUpdateN.Safe := by
  refine (windDown now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Market.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  exact Rec.Market.set_fits _ _ (by decide)

theorem windDown_bounded (now : UInt64) : (windDown now).toUpdateN.Bounded := by
  refine (windDown now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [windDown, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨trivial, show 0 + 4 ≤ Rec.Market.size.toNat by decide⟩
  · have held : UInt64.ofNat (x.acct Impl.StartWindDown.Down.mkt).data.size = Rec.Market.size :=
      (sat _ (List.Mem.head _)).exactSize _ rfl
    simp only [windDown]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct Impl.StartWindDown.Down.mkt).data.size).toNat
      rw [held]
      decide

/-- What Op 14 reads. -/
def seen (d : WindDown) : Impl.StartWindDown.Seen :=
  ⟨d.mkt.before.reserved, (byteArrayReadU64 d.mkt.old.data 0 >>> 48).toUInt16, d.mkt.before.lastOracleSlot,
    d.mkt.before.maxStaleness⟩

private theorem windDown_reads (d : WindDown) (v : Impl.StartWindDown.Seen)
    (read : (windDown d.c.slot).read.eval d.inputs = .ok v) :
    (UInt64.ofNat d.ix.size = 1 ∧ d.mkt.before.status = STATUS_ACTIVE) ∧ v = seen d := by
  simp only [windDown] at read
  reads_ok [Rec.Market.q.status, Rec.Market.q.reserved, Rec.Market.q.lastOracleSlot, Rec.Market.q.maxStaleness,
    word] at read
  obtain ⟨len, status, _, _, value⟩ := read
  exact ⟨⟨len, status⟩, value.symm⟩

private theorem windDown_reads_ok (d : WindDown) (len : UInt64.ofNat d.ix.size = 1)
    (status : d.mkt.before.status = STATUS_ACTIVE) : (windDown d.c.slot).read.eval d.inputs = .ok (seen d) := by
  simp only [windDown]
  reads_ok [Rec.Market.q.status, Rec.Market.q.reserved, Rec.Market.q.lastOracleSlot, Rec.Market.q.maxStaleness,
    word]
  exact ⟨len, status, default, default, rfl⟩

/-- The handler's age, which cannot wrap, is the sum of the text. -/
theorem stale_iff (last age slot : UInt64) :
    (last ≤ slot ∧ age < slot - last) ↔ last.toNat + age.toNat < slot.toNat := by
  constructor
  · rintro ⟨le, lt⟩
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le] at lt
    rw [UInt64.le_iff_toNat_le] at le
    omega
  · intro h
    have le : last ≤ slot := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨le, ?_⟩
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le]
    omega

private theorem windDown_compute (d : WindDown) (u : Unit) :
    ((windDown d.c.slot).compute (seen d) d.c.slot).eval = .ok u ↔
      d.mkt.before.lastOracleSlot.toNat + d.mkt.before.maxStaleness.toNat < d.c.slot.toNat := by
  rw [← stale_iff]
  show (Scalar.require _ _).eval = .ok u ↔ _
  simp only [seen, Scalar.eval_ok_require, Bool.and_eq_true]
  exact and_congr decide_eq_true_iff decide_eq_true_iff

private theorem windDown_meets_iff (d : WindDown) : d.Meets (windDown d.c.slot) ↔
    d.metas.length = 1 ∧ d.Distinct ∧ (d.mkt.writable ∧ MarketAt d.mkt.old d.pid) ∧
    UInt64.ofNat d.ix.size = 1 ∧ d.mkt.before.status = STATUS_ACTIVE ∧
    d.mkt.before.lastOracleSlot.toNat + d.mkt.before.maxStaleness.toNat < d.c.slot.toNat := by
  have specs : (∀ p ∈ (windDown d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.mkt.writable ∧ MarketAt d.mkt.old d.pid := by
    spec_facts [windDown, Rec.Market.account, Rec.Market.accountOf]
    exact Iff.rfl
  constructor
  · rintro ⟨count, distinct, sat, v, w, read, done⟩
    obtain ⟨⟨len, status⟩, value⟩ := windDown_reads d v read
    rw [value] at done
    exact ⟨count, distinct, specs.mp sat, len, status, (windDown_compute d w).mp done⟩
  · rintro ⟨count, distinct, sat, len, status, stale⟩
    exact ⟨count, distinct, specs.mpr sat, _, (), windDown_reads_ok d len status,
      (windDown_compute d ()).mpr stale⟩

theorem windDown_met (d : WindDown) (ok : d.ok) : d.Meets (windDown d.c.slot) :=
  d.met_routed windDown routes_windDown (windDown_safe _) (windDown_bounded _) ok

theorem windDown_works : WindDown.Works := by
  intro d
  constructor
  · intro ok
    obtain ⟨count, _, ⟨writable, record⟩, len, status, stale⟩ := (windDown_meets_iff d).mp (windDown_met d ok)
    exact ⟨count, (d.ix_size_iff 1 (by decide)).mp len, writable, record, status, stale⟩
  · intro ⟨count, one, writable, record, status, stale⟩
    have distinct : d.Distinct := by
      refine d.distinct_of_apart count (fun i j ne => ?_)
      exact absurd (Subsingleton.elim (α := Fin 1) i j) ne
    refine d.meets_routed windDown routes_windDown (windDown_safe _) (windDown_bounded _) (fun _ _ _ => rfl)
      (fun p listed => (List.not_mem_nil listed).elim) (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide) ?_
    exact (windDown_meets_iff d).mpr ⟨count, distinct, ⟨writable, record⟩,
      (d.ix_size_iff 1 (by decide)).mpr one, status, stale⟩

theorem windDown_effect : WindDown.Effect := by
  intro d ok
  have met := windDown_met d ok
  obtain ⟨_, _, ⟨_, record⟩, _, _, _⟩ := (windDown_meets_iff d).mp met
  have ran := d.ran_routed routes_windDown ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 1 < 2 ^ 64 by decide)
  obtain ⟨count, v, w, saw, _, read, _, _, _, wrote⟩ := Handler.ran_quiet windDown (windDown_safe _)
    (windDown_bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 1 < 2 ^ 64 by decide)
  have key := d.key_eq saw
  have target : d.key Impl.StartWindDown.Down.mkt =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 1 count) 1).key Impl.StartWindDown.Down.mkt := key _
  have value : v = seen d := (windDown_reads d v read).2
  subst value
  obtain ⟨live, owned, size, marker⟩ := record
  have big : Rec.Market.size.toNat ≤ d.mkt.old.data.size := Nat.le_of_eq size.symm
  have listed : (d.key Impl.StartWindDown.Down.mkt,
      (Rec.Market.set [.header STATUS_WINDDOWN (seen d).reserved (seen d).maxFrontBps,
        .windDownSlot d.c.slot]).words) ∈
      List.ofFn (fun i : Fin 1 =>
        ((trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 1 count) 1).key
          ((windDown d.c.slot).targets i), ((windDown d.c.slot).fields i (seen d) d.c.slot w).words)) := by
    rw [target]
    exact List.mem_cons_self
  have data := d.newData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes
  have newData := (congrArg ChainAcct.data data).trans (TypedRecord.afterWrites_eq _ _)
  have after : d.mkt.after = { d.mkt.before with status := STATUS_WINDDOWN, windDownSlot := d.c.slot } := by
    change Rec.Market.readBytes d.mkt.new.data = _
    rw [show d.mkt.new.data = _ from newData, Rec.Market.readBytes_set d.mkt.old.data _ big,
      show (seen d).maxFrontBps = d.mkt.before.maxFrontBps from Resolve.top16 d.mkt.old.data]
    rfl
  refine ⟨after, d.onlyData ok wrote listed (List.not_mem_nil) live Rec.Market.readBytes, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · change d.mkt.new.lamports ≠ 0
    rw [data]
    exact live
  · rw [data]
    exact owned
  · rw [show d.mkt.new.data = _ from newData, DslLifecycle.applyWordsBytes_size]
    exact size
  · rw [show d.mkt.new.data = _ from newData]
    exact Rec.Market.set_marker _ _ big marker
  · refine d.onlyChanges wrote (fun p member => ?_) (fun k member => (List.not_mem_nil member).elim)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    change _ ∈ [d.key Impl.StartWindDown.Down.mkt]
    rw [target]
    exact List.mem_singleton.mpr rfl

theorem windDown_money (d : WindDown) (ok : d.ok) (dex vault : Pubkey) :
    MoneyBooked d.pid dex vault [d.mkt.key] d.c d.after := by
  obtain ⟨after, _, record, only⟩ := windDown_effect d ok
  obtain ⟨_, _, ⟨_, old⟩, _, _, _⟩ := (windDown_meets_iff d).mp (windDown_met d ok)
  have changed : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data =
      { d.mkt.before with status := STATUS_WINDDOWN, windDownSlot := d.c.slot } := after
  obtain ⟨_, owned, size, marker⟩ := record
  obtain ⟨_, oldOwned, oldSize, oldMarker⟩ := old
  refine Resolve.balanced_market d only ok (owned.trans oldOwned.symm) (size.trans oldSize.symm)
    ⟨oldOwned, oldSize, oldMarker⟩ marker ?_ ?_ ?_ dex vault
  · have same := congrArg Rec.Market.dex changed
    exact same
  · have key := congrArg Rec.Market.oracleAuth changed
    exact congrArg Pubkey.w2 key
  · simp only [changed]
    rfl

theorem windDown_sane (d : WindDown) (ok : d.ok) (dex : Pubkey) (sane : Positions.Sane d.c d.pid dex) :
    Positions.Sane d.after d.pid dex := by
  obtain ⟨_, _, ⟨_, record⟩, _, _, _⟩ := (windDown_meets_iff d).mp (windDown_met d ok)
  obtain ⟨after, _, record', only⟩ := windDown_effect d ok
  have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
  have size' : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat := record'.2.2.1
  have now : Rec.Market.readBytes (d.after.acctOrEmpty d.mkt.key).data =
      { d.mkt.before with status := STATUS_WINDDOWN, windDownSlot := d.c.slot } := after
  have marker : byteArrayReadU32 (d.after.acctOrEmpty d.mkt.key).data 0 =
      byteArrayReadU32 (d.c.acctOrEmpty d.mkt.key).data 0 := record'.2.2.2.trans record.2.2.2.symm
  have owner : (d.after.acctOrEmpty d.mkt.key).owner = (d.c.acctOrEmpty d.mkt.key).owner :=
    record'.2.1.trans record.2.1.symm
  have new : marketAt d.after d.mkt.key =
      { marketAt d.c d.mkt.key with status := STATUS_WINDDOWN, windDownSlot := d.c.slot } := by
    exact now
  have same : MarketOf d.after d.pid dex d.mkt.key ↔ MarketOf d.c d.pid dex d.mkt.key := by
    unfold MarketOf
    rw [new, owner, size', size, marker]
  refine sane_market (m := d.mkt.key) sane (slot_after d) size (.inl size')
    (fun k ne => .inl (d.after_of_onlyChanges ok only (by simpa using ne))) same.mp (fun h => ?_)
  have limits := (sane.2.2.1 _ h).1
  refine ⟨same.mpr h, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_, ?_⟩
  · exact record'.1
  all_goals rw [new]
  · show STATUS_WINDDOWN ≠ STATUS_RESOLVED
    decide
  · obtain ⟨_, a, b, e, f, g, h, i, j, k, l, m, n, o, q, r, t, u, _, _, keys⟩ := limits
    have idle : STATUS_WINDDOWN ≠ STATUS_ACTIVE := by decide
    have open_ : STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
    exact ⟨fun winding => absurd winding idle, a, b, e, f, g, h, i, j, k, l, m, n, o, q, r, t, u,
      fun resolved => absurd resolved open_, fun winding => absurd winding idle, keys⟩

/-! ### An accepted call -/

/-- An active market that never got a price and allows no age. -/
def staleMarket : ChainAcct :=
  ⟨key 11, key 1, 7, ⟨⟨(List.range Rec.Market.size.toNat).map fun i =>
    ([(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, STATUS_ACTIVE)].lookup i).getD 0⟩⟩, false⟩

def windDownCall : WindDown where
  c :=
    { slot := 77
      accts := fun k => [staleMarket].find? (·.key == k)
      keysConsistent := fun k a found => beq_iff_eq.mp (by have := List.find?_some found; exact this) }
  pid := key 1
  sg := []
  ix := ByteArray.mk #[IxOp.startWindDown]
  metas := [{ key := key 11, isWritable := true }]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem windDown_example : WindDown.Example := by
  refine ⟨windDownCall, (windDown_works _).mpr ?_⟩
  unfold WindDown.Allowed MarketAt IsRecord
  repeat' apply And.intro
  all_goals first
    | decide +kernel
    | exact rfl
    | exact List.mem_cons_self

end Percolator.Core.Audit.Cranks
