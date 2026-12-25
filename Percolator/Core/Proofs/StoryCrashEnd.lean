import Percolator.Core.Proofs.ClearPositionSane
import Percolator.Core.Proofs.ClearPositionWorks
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.StoryCrashPrices

/-!
# The crash: Ann is paid, Bob is broke, and the market ends
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

theorem small_top : Small top := small_climbed _ _ _
theorem small_lent : Small lent := small_of (by decide +kernel)
theorem small_broken : Small broken := small_of (by decide +kernel)
theorem small_cleared : Small cleared := small_of (by decide +kernel)

/-! ### The insurance lends the whole gain -/

def lentMoves : List Move := [⟨market, top.market, lent.market⟩, ⟨ann, top.ann, lent.ann⟩]

theorem lent_words : (Settling.walk .refresh).eval (seenBy .refresh top .one) top.slot = .ok [
    (market, [(360, 0), (368, 886178000), (376, 0), (384, 713822000)]),
    (ann, [(192, 4611686035565607904), (200, 0), (208, 856911000), (216, 1028293200), (224, 856911000),
      (104, 855911000), (112, 856911000), (120, 856911000), (128, 1028293200)])] :=
  (settle_pieces .refresh top .one (cash := 499000000) (s := ⟨1212822000, 0, 0, 1022⟩)
    (s' := ⟨1212822000, 0, 1212822000, 1022⟩) (g := ⟨1212822000, 0, 855911000, 1022⟩)
    (av := [(360, 0), (368, 886178000), (376, 0), (384, 713822000)])
    (rv := [(56, 4611686035565607904), (64, 0), (72, 856911000), (80, 1028293200), (88, 856911000)])
    (sums := [856911000, 856911000, 1028293200])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem lent_computed : settleOut .refresh top .one = some (lentMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ lent_words]
  decide +kernel

theorem to_lent : Leads top (refreshMetas .one) [] (settleData .refresh) lent := by
  have p := put_annFresh top lent.ann lent.market
  refine settle_step .refresh small_top .one lentMoves lent_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := top) .one, rfl, rfl⟩⟩) rfl p.1 p.2

/-! ### Bob is broke -/

def brokenMoves : List Move := [⟨market, lent.market, broken.market⟩, ⟨bob, lent.bob, broken.bob⟩]

theorem broken_words : (Settling.walk .close).eval (seenBy .close lent .two) lent.slot = .ok [
    (market, [(360, 0), (368, 1595178000), (376, 0), (384, 4822000), (0, 1407374889195948877), (392, 0), (352, 1),
      (328, 0), (344, 0), (320, 1000000000)]),
    (bob, [(192, 0), (200, 0), (208, 0), (216, 0), (224, 0), (136, 0), (144, 0), (152, 0), (160, 0), (168, 0),
      (176, 0), (184, 0), (192, 0), (200, 0), (208, 0), (216, 0), (224, 0),
      (104, 0), (112, 0), (120, 0), (128, 0)])] :=
  (settle_pieces .close lent .two (cash := 109000000) (s := ⟨109000000, 213822000, 0, 1022⟩)
    (s' := ⟨109000000, 213822000, 0, 1022⟩) (g := ⟨0, 213822000, 0, 1022⟩)
    (av := [(360, 0), (368, 1595178000), (376, 0), (384, 4822000), (0, 1407374889195948877), (392, 0), (352, 1),
      (328, 0), (344, 0), (320, 1000000000)])
    (rv := [(56, 0), (64, 0), (72, 0), (80, 0), (88, 0), (0, 0), (8, 0), (16, 0), (24, 0), (32, 0), (40, 0), (48, 0),
      (56, 0), (64, 0), (72, 0), (80, 0), (88, 0)])
    (sums := [0, 0, 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem broken_computed : settleOut .close lent .two = some (brokenMoves.map fun m => (m.key, m.new.data)) := by
  apply computed_is
  rw [settleOut_of _ _ _ broken_words]
  decide +kernel

theorem to_broken : Leads lent (refreshMetas .two) [] (settleData .close) broken := by
  have p := put_bobFresh lent broken.bob broken.market
  refine settle_step .close small_lent .two brokenMoves broken_computed
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := lent) .two, rfl, rfl⟩⟩) rfl p.1 p.2

/-! ### The way there -/

theorem goes_buffered : Goes dep nothingYet buffered :=
  let ⟨_, path⟩ := way_withMarket.trans way_buffered
  ⟨_, path_mono (fun _ _ _ good => good.2) path⟩

theorem goes_moved : Goes dep nothingYet (climbed 1010 1010 1080000) :=
  let ⟨_, path⟩ := way_withMarket.trans way_moved
  first_is ▸ ⟨_, path_mono (fun _ _ _ good => good.2) path⟩

theorem Goes.leads {a b c : World} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (rest : Goes dep a b)
    (step : Leads b metas sg ix c) : Goes dep a c :=
  let ⟨_, step⟩ := step
  rest.then step

theorem goes_top : Goes dep nothingYet top := by
  have a := (goes_moved.wait (c := climbed 1012 1010 1080000) (by decide) rfl).leads to_second
  have b := (a.wait (c := climbed 1014 1012 1166400) (by decide) rfl).leads to_third
  have c := (b.wait (c := climbed 1016 1014 1259712) (by decide) rfl).leads to_fourth
  have d := (c.wait (c := climbed 1018 1016 1360488) (by decide) rfl).leads to_fifth
  have e := (d.wait (c := climbed 1020 1018 1469327) (by decide) rfl).leads to_sixth
  exact (e.wait (c := climbed 1022 1020 1586873) (by decide) rfl).leads to_top

theorem goes_lent : Goes dep nothingYet lent := goes_top.leads to_lent
theorem goes_broken : Goes dep nothingYet broken := goes_lent.leads to_broken

theorem Goes.reached {w : World} (goes : Goes dep nothingYet w) : Reached Percolator.Core.program dep (chain w) :=
  let ⟨_, path⟩ := goes
  ⟨rfl, show program ≠ systemProgId by decide, _, _, owns_nothing, path⟩

/-! ### Ann's position is cleared -/

/-- Her position, settled at the last price. -/
def annLast : Rec.Leg := held SIDE_LONG 1000000000 4611686035565607904 856911000 1028293200 856911000

theorem ann_places : (List.range 8).map (positionIn broken.ann.data) = annLast :: List.replicate 7 noPosition := by
  simp only [broken, lent]
  looked_up

theorem gone_places : (List.range 8).map (positionIn cleared.ann.data) = List.replicate 8 noPosition := by
  simp only [cleared]
  looked_up

/-- One entry of such a list. -/
theorem place_at {d : ByteArray} {l : List Rec.Leg} (all : (List.range 8).map (positionIn d) = l) {j : Nat}
    (low : j < 8) : l[j]? = some (positionIn d j) := by
  rw [← all, List.getElem?_map, List.getElem?_range low]
  rfl

theorem broken_ann : positions (chain broken) ann = [annLast] := by
  refine (positions_of broken .one).trans ?_
  change ((List.range 8).map (positionIn broken.ann.data)).filter _ = _
  rw [ann_places]
  decide

theorem broken_vault : (dexAt (chain broken) dex).vaultPda = vault := by decide +kernel

theorem broken_sane : Sane (chain broken) program dex ∧ VaultCovers (chain broken) program dex vault := by
  obtain ⟨sane, only⟩ := Proofs.Never.staysSane dep _ dex goes_broken.reached (show DexOf _ _ _ by
    unfold DexOf
    decide +kernel)
  rw [broken_vault] at only
  exact ⟨sane, (only onlyItSigns.1).2⟩

theorem at_data (b : Body) (k : Pubkey) : (b.at_ k).data = b.data := rfl

def clearMetas : List TxAccMeta := [⟨market, true⟩, ⟨ann, true⟩]
def clearData : ByteArray := ⟨⟨[IxOp.clearDeadLeg]⟩⟩

def clearCall : ClearPosition.Call :=
  call broken clearMetas [] clearData (by decide) ⟨by decide, rfl⟩
    (setup small_broken (by decide) (show 1 ≤ _ by decide) (by decide +kernel))

theorem clear_ann : clearCall.pfl.old = broken.ann.at_ ann := holds (of_in (w := broken) .one)
theorem clear_market : clearCall.mkt.old = broken.market.at_ market := holds market_in

theorem clear_dex : clearCall.dex = dex := by decide +kernel

theorem clear_ok : clearCall.ok := by
  refine Proofs.ClearPosition.itWorks clearCall annLast vault rfl rfl rfl (clear_dex ▸ broken_sane.1)
    (clear_dex ▸ broken_sane.2) (by decide +kernel) ⟨rfl, by decide +kernel, ?_, rfl, by decide, ?_, .inl ?_⟩
  · change annLast ∈ positions (chain broken) ann
    rw [broken_ann]
    exact List.mem_singleton.mpr rfl
  all_goals decide +kernel

theorem clear_happened : clearCall.Happened := ⟨clear_ok, by
  rw [clear_dex]
  exact broken_sane.1⟩

/-- It is the position in the first place. -/
theorem clear_facts : ∃ n, Proofs.ClearPosition.Facts clearCall 0 annLast n := by
  obtain ⟨i, l, n, f⟩ := Proofs.ClearPosition.facts clearCall clear_happened
  have here := f.here
  have used := f.used
  change positionIn clearCall.pfl.old.data i = l at here
  rw [clear_ann] at here
  have at_i := place_at ann_places f.small
  have first : i = 0 := by
    refine Decidable.byContradiction fun no => used ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero no
    have low := f.small
    rw [List.getElem?_cons_succ, List.getElem?_replicate, ite_eq_left (by omega)] at at_i
    rw [← here]
    change (positionIn broken.ann.data _).active = 0
    rw [← Option.some.inj at_i]
    rfl
  subst first
  obtain rfl : l = annLast := here.symm.trans (Option.some.inj at_i).symm
  exact ⟨n, f⟩

/-- Without units on the long side, and without positions. -/
def noLongs (m : Rec.Market) : Rec.Market := { m with oiLong := 0, rawBasisLong := 0, activeLegs := 0 }

theorem cleared_market_is : noLongs (Rec.Market.readBytes broken.market.data) =
    Rec.Market.readBytes cleared.market.data := by
  unfold noLongs
  simp only [broken, cleared, marketWith, poolWords]
  rw [market_read, market_read]
  exact of_numbers (by decide +kernel)

theorem cleared_ann_is : { Rec.Portfolio.readBytes broken.ann.data with
      capital := 1712822000, totalLockedMm := 0, totalMm := 0, totalIm := 0 } =
    Rec.Portfolio.readBytes cleared.ann.data := by
  simp only [broken, lent, cleared]
  looked_up

theorem clear_records {n : Proofs.ClearPosition.Numbers} (f : Proofs.ClearPosition.Facts clearCall 0 annLast n) :
    clearCall.m' = Rec.Market.readBytes cleared.market.data ∧
    clearCall.h' = Rec.Portfolio.readBytes cleared.ann.data := by
  have m : clearCall.m = Rec.Market.readBytes broken.market.data := by
    change Rec.Market.readBytes clearCall.mkt.old.data = _
    rw [clear_market]
    exact congrArg Rec.Market.readBytes (at_data _ _)
  have h : clearCall.h = Rec.Portfolio.readBytes broken.ann.data := by
    change Rec.Portfolio.readBytes clearCall.pfl.old.data = _
    rw [clear_ann]
    exact congrArg Rec.Portfolio.readBytes (at_data _ _)
  have c := f.closed
  have newM := f.newMarket
  have newH := f.newHeader
  rw [m, h] at c
  rw [m, ite_eq_left (show annLast.side = SIDE_LONG from rfl)] at newM
  rw [h] at newH
  obtain ⟨contracts, units, open_, free, locked, mm, im, others⟩ := c
  have value {x : UInt64} {n : Nat} (y : UInt64) (is : x.toNat = n) (eq : n = y.toNat) : x = y :=
    UInt64.toNat_inj.mp (is.trans eq)
  have contracts : n.contracts = 0 := value _ (Nat.eq_sub_of_add_eq contracts) (by decide +kernel)
  have units : n.units = 0 := value _ (Nat.eq_sub_of_add_eq units) (by decide +kernel)
  have open_ : n.openPositions = 0 := value _ (Nat.eq_sub_of_add_eq open_) (by decide +kernel)
  have free : n.free = 1712822000 := value _ free (by decide +kernel)
  have locked : n.locked = 0 := value _ (Nat.eq_sub_of_add_eq locked) (by decide +kernel)
  have mm : n.mm = 0 := value _ (Nat.eq_sub_of_add_eq mm) (by decide +kernel)
  have im : n.im = 0 := value _ (Nat.eq_sub_of_add_eq im) (by decide +kernel)
  have others : n.others = (Rec.Market.readBytes broken.market.data).oiShort :=
    value _ (Nat.eq_sub_of_add_eq others) (by decide +kernel)
  rw [contracts, units, open_, others] at newM
  rw [free, locked, mm, im] at newH
  exact ⟨newM.trans cleared_market_is, newH.trans cleared_ann_is⟩

theorem cleared_bodies : IsBody cleared.market Rec.Market.size Rec.Market.marker ∧
    IsBody cleared.ann Rec.Portfolio.accountSize Rec.Portfolio.marker :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

theorem clear_market_data : (clearCall.after.acctOrEmpty market).data = cleared.market.data := by
  obtain ⟨n, f⟩ := clear_facts
  obtain ⟨data, size, marker, is⟩ := f.marketData
  have now_ : (clearCall.after.acctOrEmpty market).data = data := congrArg ChainAcct.data is
  have record : Rec.Market.readBytes (clearCall.after.acctOrEmpty market).data = _ := (clear_records f).1
  rw [now_] at record ⊢
  exact same_market size cleared_bodies.1.1 (marker.trans cleared_bodies.1.2.symm) record

theorem clear_ann_data : (clearCall.after.acctOrEmpty ann).data = cleared.ann.data := by
  obtain ⟨n, f⟩ := clear_facts
  obtain ⟨data, size, marker, is⟩ := f.portfolioData
  have now_ : (clearCall.after.acctOrEmpty ann).data = data := congrArg ChainAcct.data is
  have record : Rec.Portfolio.readBytes (clearCall.after.acctOrEmpty ann).data = _ := (clear_records f).2
  have marked : byteArrayReadU32 clearCall.pfl.old.data 0 = Rec.Portfolio.marker := by
    rw [clear_ann]
    decide +kernel
  obtain ⟨others_, -, gone⟩ := f.places
  have places : ∀ j < 8, positionIn (clearCall.after.acctOrEmpty ann).data j = noPosition := fun j low => by
    by_cases zero : j = 0
    · subst zero
      exact gone rfl
    · refine (others_ j low zero).trans ?_
      change positionIn clearCall.pfl.old.data j = _
      rw [clear_ann]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
      have was := place_at ann_places low
      rw [List.getElem?_cons_succ, List.getElem?_replicate, ite_eq_left (by omega)] at was
      exact (Option.some.inj was).symm
  rw [now_] at record places ⊢
  refine same_portfolio size cleared_bodies.2.1 (marker.trans (marked.trans cleared_bodies.2.2.symm)) record
    fun j low => (places j low).trans ?_
  have there := place_at gone_places low
  rw [List.getElem?_replicate, ite_eq_left low] at there
  exact Option.some.inj there

theorem to_cleared : Leads broken clearMetas [] clearData cleared := by
  have ok := clear_ok
  obtain ⟨-, -, -, -, onlyM, onlyP, others_, -⟩ := Proofs.ClearPosition.closesOnePosition clearCall clear_happened
  have p := put_annFresh broken cleared.ann cleared.market
  refine leads [cleared.market.at_ market, cleared.ann.at_ ann] ok others_ rfl (by decide +kernel)
    (fun _ no => absurd no List.not_mem_nil) p.1 fun a member => ⟨p.2 a member, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact data_now (o := broken.market) ok clear_market onlyM.2.1 ⟨rfl, rfl, by decide⟩ clear_market_data
  · exact data_now (o := broken.ann) ok clear_ann onlyP.2.1 ⟨rfl, rfl, by decide⟩ clear_ann_data

/-! ### The end -/

instance resolvedFits (n : Nat) : Decidable (Resolve.Fits n) := inferInstanceAs (Decidable (n < 2 ^ 64))
instance (m : Rec.Market) : Decidable (Resolve.Room m) := by
  unfold Resolve.Room
  infer_instance

def endCall : Resolve.ResolveCall :=
  call cleared [⟨market, true⟩] [] ⟨⟨[IxOp.resolveMarket]⟩⟩ (by decide) ⟨by decide, rfl⟩
    (setup small_cleared (by decide) (show 1 ≤ _ by decide) (by decide +kernel))

theorem end_ok : endCall.ok := by
  refine Resolve.resolve_works endCall ⟨rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

theorem end_market : endCall.mkt.old = cleared.market.at_ market := holds market_in

theorem end_record : Resolve.settled endCall.resolved = Rec.Market.readBytes ended.market.data := by
  have before_ : endCall.mkt.before = Rec.Market.readBytes cleared.market.data := by
    change Rec.Market.readBytes endCall.mkt.old.data = _
    rw [end_market]
    exact congrArg Rec.Market.readBytes (at_data _ _)
  unfold Resolve.ResolveCall.resolved
  rw [before_]
  decide +kernel

theorem put_end (w : World) (b : Body) : ∀ a ∈ allAccounts { w with market := b },
    a ∈ allAccounts w ∨ a ∈ [b.at_ market] := by others

theorem to_ended : Leads cleared [⟨market, true⟩] [] ⟨⟨[IxOp.resolveMarket]⟩⟩ ended := by
  have ok := end_ok
  obtain ⟨after, only, isMarket, others_⟩ := Resolve.resolve_effect endCall ok
  refine leads [ended.market.at_ market] ok others_ rfl (by decide +kernel)
    (fun _ no => absurd no List.not_mem_nil) (put_end cleared _) fun a member => ?_
  obtain rfl := List.mem_singleton.mp member
  exact ⟨market_in (w := ended), data_now (o := cleared.market) ok end_market only.2.1 ⟨rfl, rfl, by decide⟩
    (market_is isMarket ⟨by decide +kernel, by decide +kernel⟩ (after.trans end_record))⟩

theorem goes_cleared : Goes dep nothingYet cleared := goes_broken.leads to_cleared
theorem goes_ended : Goes dep nothingYet ended := goes_cleared.leads to_ended

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
