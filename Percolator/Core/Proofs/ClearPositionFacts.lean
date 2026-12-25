import LeanSVM.Verify.DslCreateRecordChain
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Proofs.ClearPosition
import Percolator.Core.Proofs.PortfolioLegs
import Percolator.Core.Proofs.Words

/-! # ClearDeadLeg: what a call that succeeded did, in the words of `Audit/ClearPosition.lean` -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition

/-- The position's own numbers and those of its surroundings, as the text names them. -/
def mineOf (l : Rec.Leg) (m : Rec.Market) (w : UInt64) : Mine :=
  ⟨w, l.rawBasis, l.lockedMm, l.cachedMm, l.cachedIm, m.status == STATUS_WINDDOWN⟩
def numbersOf (l : Rec.Leg) (m : Rec.Market) (h : Rec.Portfolio) : Numbers :=
  ⟨sideContracts l m, sideUnits l m, m.activeLegs, h.capital, h.totalLockedMm, h.totalMm, h.totalIm,
    if l.side == SIDE_LONG then m.oiShort else m.oiLong⟩

/-- Why the position could be closed, in the words of sentence 1. -/
def Reason (r : Call) (l : Rec.Leg) : Prop :=
  r.m.status = STATUS_WINDDOWN ∨ contracts l r.m = 0 ∨ (UnderFloor r l ∧ Young r.c r.m ∧ BothSidesLive r l)

/-- Clearing byte 1 of the first word of a position leaves its other bytes, and makes the side flat. -/
theorem flat_word (d : ByteArray) (o : UInt64) (small : o.toNat < 136 + 8 * 96) :
    let w := byteArrayReadU64 d o.toNat &&& ~~~((0xFF : UInt64) <<< 8)
    w.toUInt8 = byteArrayRead d o.toNat ∧ (w >>> 8).toUInt8 = 0 ∧
    (w >>> 16).toUInt16 = byteArrayReadU16 d (o + 2).toNat ∧ (w >>> 32).toUInt32 = byteArrayReadU32 d (o + 4).toNat :=
        by
  have nat (k : UInt64) (h : k.toNat < 8) : (o + k).toNat = o.toNat + k.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [nat 2 (by decide), nat 4 (by decide)]
  unfold byteArrayReadU64 byteArrayReadU32
  change _ ∧ _ ∧ (_ = (byteArrayRead d (o.toNat + 2)).toUInt16 |||
    ((byteArrayRead d (o.toNat + 2 + 1)).toUInt16 <<< 8)) ∧ _
  generalize o.toNat = n
  change _ ∧ _ ∧ (_ = _ ||| (byteArrayRead d (n + 3)).toUInt16 <<< 8) ∧ _
  generalize byteArrayRead d n = b0
  generalize byteArrayRead d (n + 1) = b1
  generalize byteArrayRead d (n + 2) = b2
  generalize byteArrayRead d (n + 3) = b3
  generalize e4 : byteArrayRead d (n + 4) = b4
  generalize e5 : byteArrayRead d (n + 4 + 1) = b5
  generalize e6 : byteArrayRead d (n + 4 + 2) = b6
  generalize e7 : byteArrayRead d (n + 4 + 3) = b7
  have mask : ~~~((0xFF : UInt64) <<< 8) = 0xFFFFFFFFFFFF00FF := by decide
  rw [mask]
  have low : ∀ j, j < 64 → ((0xFFFFFFFFFFFF00FF : UInt64).toBitVec).getLsbD j = decide (j < 8 ∨ 16 ≤ j) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first
      | apply UInt8.toBitVec_inj.mp
      | apply UInt16.toBitVec_inj.mp
      | apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_toUInt32, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, UInt64.toBitVec_toUInt16, UInt16.toBitVec_or,
      UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16]
    have cases32 : i < 32 := by omega
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
      i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i =
      25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | omega
      | (simp; done)
      | (simp [e4, e5, e6, e7]; done)

/-- The position with nothing but its unpaid gain. -/
abbrev flatOf (l : Rec.Leg) : Rec.Leg :=
  { l with side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 }

/-- What a call that succeeded did, position `i` being the closed one. -/
structure Facts (r : Call) (i : Nat) (l : Rec.Leg) (n' : Numbers) : Prop where
  sane : Sane r.c r.pid r.dex
  ours : PortfolioOf r.c r.pid r.dex r.pfl.key
  small : i < 8
  here : positionIn (r.c.acctOrEmpty r.pfl.key).data i = l
  first : ∀ j < i, (positionIn (r.c.acctOrEmpty r.pfl.key).data j).active = 0 ∨
    (positionIn (r.c.acctOrEmpty r.pfl.key).data j).marketId ≠ r.m.marketId
  used : l.active ≠ 0
  number : l.marketId = r.m.marketId
  market : l.market = r.mkt.key
  open_ : l.side ≠ SIDE_FLAT
  settled : l.entryK = Positions.index r.m l.side
  status : r.m.status = STATUS_ACTIVE ∨ r.m.status = STATUS_WINDDOWN
  data : r.ix.size = 1
  apart : r.mkt.key ≠ r.pfl.key
  marketOwner : (r.c.acctOrEmpty r.mkt.key).owner = r.pid
  marketMarker : byteArrayReadU32 (r.c.acctOrEmpty r.mkt.key).data 0 = Rec.Market.marker
  marketSize : (r.c.acctOrEmpty r.mkt.key).data.size = 424
  portfolioSize : (r.c.acctOrEmpty r.pfl.key).data.size = 904
  reason : Reason r l
  closed : Closed (mineOf l r.m (byteArrayReadU64 (r.c.acctOrEmpty r.pfl.key).data (136 + i * 96)))
    (numbersOf l r.m r.h) n'
  /-- Only the data of the two accounts changes, not their lengths. -/
  marketData : ∃ data, data.size = 424 ∧ byteArrayReadU32 data 0 = Rec.Market.marker ∧
    r.after.acctOrEmpty r.mkt.key = { r.c.acctOrEmpty r.mkt.key with data := data }
  portfolioData : ∃ data, data.size = 904 ∧
    byteArrayReadU32 data 0 = byteArrayReadU32 (r.c.acctOrEmpty r.pfl.key).data 0 ∧
    r.after.acctOrEmpty r.pfl.key = { r.c.acctOrEmpty r.pfl.key with data := data }
  newMarket : r.m' = if l.side = SIDE_LONG
    then { r.m with oiLong := n'.contracts, oiShort := n'.others, rawBasisLong := n'.units,
                    activeLegs := n'.openPositions }
    else { r.m with oiShort := n'.contracts, oiLong := n'.others, rawBasisShort := n'.units,
                    activeLegs := n'.openPositions }
  newHeader : r.h' = { r.h with capital := n'.free, totalLockedMm := n'.locked, totalMm := n'.mm, totalIm := n'.im }
  places : (∀ j, j < 8 → j ≠ i →
      positionIn (r.after.acctOrEmpty r.pfl.key).data j = positionIn (r.c.acctOrEmpty r.pfl.key).data j) ∧
    (l.posPnl ≠ 0 → positionIn (r.after.acctOrEmpty r.pfl.key).data i = flatOf l) ∧
    (l.posPnl = 0 → positionIn (r.after.acctOrEmpty r.pfl.key).data i = noPosition)
  others : ∀ k ∉ [r.mkt.key, r.pfl.key], r.after.acctOrEmpty k = r.c.acctOrEmpty k

/-- The text's position at place `i` is the record at the same bytes. -/
theorem position_at (d : ByteArray) {i : UInt64} (hi : i.toNat < 8) :
    positionIn d i.toNat = Rec.Leg.readBytesAt d (Rec.Portfolio.placeOff i) := by
  rw [positionIn_at d (j := i.toNat) (Nat.lt_trans hi (by decide)), UInt64.ofNat_toNat]

private theorem among {d : ByteArray} {mid j : UInt64} (h : [0, 1, 2, 3, 4, 5, 6, 7].find? (hit d mid) = some j) :
    hit d mid j = true ∧ ∀ k : Nat, k < j.toNat → hit d mid (UInt64.ofNat k) = false := by
  refine ⟨List.find?_some h, fun k hk => ?_⟩
  have small := among_eight h
  have hj : j = UInt64.ofNat j.toNat := UInt64.ofNat_toNat.symm
  obtain ⟨_, as, bs, split, before⟩ := List.find?_eq_some_iff_append.mp h
  have at_ : ∀ k < j.toNat, UInt64.ofNat k ∈ as := by
    have shape : [0, 1, 2, 3, 4, 5, 6, 7] = (List.range 8).map UInt64.ofNat := rfl
    have length : as.length = j.toNat := by
      have l : as.length < 8 := by
        have := congrArg List.length split
        simp only [List.length_cons, List.length_nil, List.length_append] at this
        omega
      have := congrArg (fun xs => xs[as.length]?) split
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, shape,
        List.getElem?_map, List.getElem?_range l] at this
      have := Option.some.inj this
      rw [← this, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans l (by decide))]
    intro k hk
    have := congrArg (fun xs => xs.take as.length) split
    rw [List.take_left, shape, ← List.map_take, List.take_range] at this
    rw [← this]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
  have := before _ (at_ k hk)
  simpa using this

/-- What Op 13 reads, with the names of the text. -/
theorem seen_eq {x : Query.Inputs (Fin Impl.ClearPosition.Clear.count)} {c : Chain} {k0 k1 : Pubkey} {j : UInt64}
    (a0 : x.acct Impl.ClearPosition.Clear.mkt = c.acctOrEmpty k0)
    (a1 : x.acct Impl.ClearPosition.Clear.pfl = c.acctOrEmpty k1) (hj : j.toNat < 8) :
    mineSeen (seenOf x j) = mineOf (positionIn (c.acctOrEmpty k1).data j.toNat) (marketAt c k0)
        (byteArrayReadU64 (c.acctOrEmpty k1).data (136 + j.toNat * 96)) ∧
      numbersSeen (seenOf x j) = numbersOf (positionIn (c.acctOrEmpty k1).data j.toNat) (marketAt c k0)
        (portfolioAt c k1) := by
  rw [position_at _ hj, marketAt, portfolioAt]
  unfold mineSeen numbersSeen mineOf numbersOf seenOf sideContracts sideUnits
  rw [a0, a1, place_nat hj]
  refine ⟨rfl, ?_⟩
  simp only [beq_iff_eq]

/-- The program's test and sentence 1 say the same. -/
theorem reason_iff {r : Call} {x : Query.Inputs (Fin Impl.ClearPosition.Clear.count)} {j : UInt64}
    (a0 : x.acct Impl.ClearPosition.Clear.mkt = r.c.acctOrEmpty r.mkt.key)
    (a1 : x.acct Impl.ClearPosition.Clear.pfl = r.c.acctOrEmpty r.pfl.key) (hj : j.toNat < 8) {l : Rec.Leg}
    (here : positionIn (r.c.acctOrEmpty r.pfl.key).data j.toNat = l)
    (inside : l.rawBasis.toNat ≤ (sideUnits l r.m).toNat) :
    Allowed (seenOf x j) r.c.slot ↔ Reason r l := by
  rw [position_at _ hj] at here
  have capital : (seenOf x j).capital = r.h.capital := by
    unfold seenOf
    rw [a1]
    rfl
  have mine : (seenOf x j).side = l.side ∧ (seenOf x j).units = l.rawBasis ∧ (seenOf x j).locked = l.lockedMm ∧
      (seenOf x j).gain = l.posPnl := by
    unfold seenOf
    rw [a1, here]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have market : (seenOf x j).windsDown = (r.m.status == STATUS_WINDDOWN) ∧ (seenOf x j).mark = r.m.markPrice ∧
      (seenOf x j).last = r.m.lastOracleSlot ∧ (seenOf x j).maxAge = r.m.maxStaleness ∧
      (seenOf x j).mmBps = r.m.mmBps ∧ (seenOf x j).minMargin = r.m.minMm ∧
      (seenOf x j).oiLong = r.m.oiLong ∧ (seenOf x j).oiShort = r.m.oiShort ∧
      (seenOf x j).rawLong = r.m.rawBasisLong ∧ (seenOf x j).rawShort = r.m.rawBasisShort := by
    unfold seenOf
    rw [a0]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨m1, m2, m3, m4⟩ := mine
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := market
  have margin := PortfolioLegs.margin_same (l := l) (m := r.m) (slot := r.c.slot) (bps := r.m.mmBps) (by omega)
  have cut (n own other : Nat) : Portfolio.TooFar n own other ↔ CutTooFar n own other := by
    have one : ADL_ONE.toNat = 1000000000 := rfl
    have least : ADL_MIN.toNat = 1000000 := rfl
    unfold CutTooFar Portfolio.TooFar
    rw [one, least]
    omega
  have needs_ : needs (seenOf x j) = mm l r.m := by
    unfold needs numbersSeen
    rw [k2, k5, k6, k7, k8, k9, k10, m1, m2]
    exact margin
  have gone : held (mineSeen (seenOf x j)) (numbersSeen (seenOf x j)) = contracts l r.m := by
    unfold held mineSeen numbersSeen
    rw [k7, k8, k9, k10, m1, m2]
    rfl
  have others : otherUnits (seenOf x j) = if l.side = SIDE_LONG then r.m.rawBasisShort else r.m.rawBasisLong := by
    unfold otherUnits
    rw [k9, k10, m1]
    simp only [beq_iff_eq]
  have sides : (numbersSeen (seenOf x j)).contracts = sideContracts l r.m ∧
      (numbersSeen (seenOf x j)).units = sideUnits l r.m := by
    unfold numbersSeen
    rw [k7, k8, k9, k10, m1]
    exact ⟨rfl, rfl⟩
  unfold Allowed Reason UnderFloor BothSidesLive
  dsimp only
  rw [gone, needs_, others, sides.1, sides.2, capital, m2, m3, m4, k1, k2, k3, k4, cut, PortfolioLegs.young_iff, beq_iff_eq]

/-- Sentence 5. -/
theorem onlyIf : OnlyIf := by
  refine ⟨fun r ok => ?_, exactCount⟩
  obtain ⟨j, new, saw, sat, read, -, apart, -⟩ := did r ok
  have two : r.metas.length = 2 := exactCount { r with enough := Nat.zero_le _ } ok
  have sat0 := sat (Clear.mkt, Rec.Market.account { writable := true }) (List.Mem.head _)
  have sat1 := sat (Clear.pfl, Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (List.Mem.tail _ (List.Mem.head _))
  refine ⟨r.distinct_of_apart two fun a b ne => ?_, ?_⟩
  · match a, b with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact apart
    | 1, 0 => exact apart.symm
    | 1, 1 => exact absurd rfl ne
  obtain ⟨w0, -, isMkt⟩ := (r.sat_record Clear.mkt _ rfl rfl rfl rfl (by decide)).mp sat0
  obtain ⟨w1, -, isPfl⟩ := (r.sat_record Clear.pfl _ rfl rfl rfl rfl (by decide)).mp sat1
  have status := read.status
  rw [saw.acct Clear.mkt, ← r.key_eq saw Clear.mkt] at status
  exact ⟨w0 rfl, w1 rfl, isMkt, isPfl, status⟩

theorem is_portfolio (r : Call) (ok : r.ok) : PortfolioOf r.c r.pid r.dex r.pfl.key :=
  have is := (onlyIf.1 r ok).2.2.2.2.1
  ⟨is.2.1, is.2.2.1, is.2.2.2, rfl⟩

/-- What a call that succeeded read, and the words it wrote. -/
private theorem written (r : Call) (ok : r.ok) : ∃ x j new, Read x j ∧ (closeOne (seenOf x j) r.c.slot).eval = .ok new ∧
    r.mkt.key ≠ r.pfl.key ∧ r.ix.size = 1 ∧ x.key Clear.mkt = r.mkt.key ∧
    x.acct Clear.mkt = r.c.acctOrEmpty r.mkt.key ∧ x.acct Clear.pfl = r.c.acctOrEmpty r.pfl.key ∧
    r.after.acctOrEmpty r.mkt.key = { r.c.acctOrEmpty r.mkt.key with
      data := DslLifecycle.applyWordsBytes (r.c.acctOrEmpty r.mkt.key).data (marketPuts new).words } ∧
    r.after.acctOrEmpty r.pfl.key = { r.c.acctOrEmpty r.pfl.key with
      data := DslLifecycle.applyWordsBytes (r.c.acctOrEmpty r.pfl.key).data (portfolioPuts (seenOf x j) new).words } ∧
    r.OnlyChanges [r.mkt.key, r.pfl.key] := by
  obtain ⟨-, -, -, isMkt, isPfl, -⟩ := onlyIf.1 r ok
  obtain ⟨j, new, saw, -, read, compute, apart, wrote⟩ := did r ok
  have k0 : r.mkt.key = r.inputs.key Clear.mkt := r.key_eq saw Clear.mkt
  have k1 : r.pfl.key = r.inputs.key Clear.pfl := r.key_eq saw Clear.pfl
  have a0 := saw.acct Clear.mkt
  have a1 := saw.acct Clear.pfl
  rw [← k0] at a0
  rw [← k1] at a1
  have long : r.ix.size = 1 := by
    have one := read.ix
    rw [saw.data] at one
    rw [← UInt64.toNat_ofNat_of_lt' (n := r.ix.size) (by
      have := r.fits.2.2
      change _ < 2 ^ 64
      omega), one]
    rfl
  refine ⟨r.inputs, j, new, read, compute, apart, long, k0.symm, a0, a1, ?_, ?_,
    r.onlyChanges wrote (by simp) (by simp)⟩
  · rw [← TypedRecord.afterWrites_eq]
    exact r.newData ok wrote (i := Clear.mkt) List.mem_cons_self (by simp) isMkt.1 Rec.Market.readBytes
  · rw [← TypedRecord.afterWrites_eq]
    exact r.newData ok wrote (i := Clear.pfl) (List.mem_cons_of_mem _ List.mem_cons_self) (by simp) isPfl.1
      Rec.Portfolio.readBytes

/-! These hold without a sane DEX. -/

theorem only (r : Call) (ok : r.ok) : r.OnlyChanges [r.mkt.key, r.pfl.key] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, only⟩ := written r ok
  exact only

theorem only_data (r : Call) (ok : r.ok) : r.mkt.OnlyDataChanges ∧ r.pfl.OnlyDataChanges := by
  obtain ⟨-, -, -, isMkt, isPfl, -⟩ := onlyIf.1 r ok
  obtain ⟨_, _, _, -, -, -, -, -, -, -, mkt, pfl, -⟩ := written r ok
  have newMkt : r.mkt.new = _ := mkt
  have newPfl : r.pfl.new = _ := pfl
  refine ⟨⟨isMkt.1, ?_, ?_⟩, ⟨isPfl.1, ?_, ?_⟩⟩
  · rw [newMkt]
    rfl
  · rw [newMkt]
    exact DslLifecycle.applyWordsBytes_size _ _
  · rw [newPfl]
    rfl
  · rw [newPfl]
    exact DslLifecycle.applyWordsBytes_size _ _

/-- The two accounts keep their SOL, so none is removed when the transaction ends. -/
theorem committed_same (r : Call) (ok : r.ok) (k : Pubkey) :
    r.committed.acctOrEmpty k = r.after.acctOrEmpty k := by
  obtain ⟨mkt, pfl⟩ := only_data r ok
  by_cases mine : k ∈ [r.mkt.key, r.pfl.key]
  · refine (r.after_survivor ok ?_).symm
    rcases List.mem_cons.mp mine with rfl | mine
    · change r.mkt.new.lamports ≠ 0
      rw [mkt.2.1]
      exact mkt.1
    · rw [List.mem_singleton.mp mine]
      change r.pfl.new.lamports ≠ 0
      rw [pfl.2.1]
      exact pfl.1
  · exact (r.after_acct ok (.inr (only r ok k mine))).symm

/-- The market stays a market of its DEX, and only its contracts, units and count of positions change. -/
theorem market_after (r : Call) (ok : r.ok) : MarketOf r.after r.pid r.m.dex r.mkt.key ∧
    r.m' = { r.m with oiLong := r.m'.oiLong, oiShort := r.m'.oiShort, rawBasisLong := r.m'.rawBasisLong,
                      rawBasisShort := r.m'.rawBasisShort, activeLegs := r.m'.activeLegs } := by
  obtain ⟨-, -, -, isMkt, -⟩ := onlyIf.1 r ok
  obtain ⟨_, _, new, -, -, -, -, -, -, -, mkt, -⟩ := written r ok
  have long : (r.c.acctOrEmpty r.mkt.key).data.size = 424 := isMkt.2.2.1
  have now : r.m' = { r.m with
      oiLong := new.oiLong, oiShort := new.oiShort, rawBasisLong := new.rawLong,
      rawBasisShort := new.rawShort, activeLegs := new.activeLegs } := by
    change Rec.Market.readBytes (r.after.acctOrEmpty r.mkt.key).data = _
    rw [mkt]
    dsimp only
    rw [marketPuts, Rec.Market.readBytes_set _ _ (by omega)]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [mkt]
    exact isMkt.2.1
  · rw [mkt]
    exact (DslLifecycle.applyWordsBytes_size _ _).trans long
  · rw [mkt]
    exact Rec.Market.set_marker _ _ (by omega) isMkt.2.2.2
  · change r.m'.dex = r.m.dex
    rw [now]
  · rw [now]

/-- A side has fewer than `2 ^ 50` contracts. -/
theorem few_contracts {c : Chain} {pid dex p k : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    {j mid : UInt64} (hj : j.toNat < 8) (found : hit (c.acctOrEmpty p).data mid j = true)
    (market : (positionIn (c.acctOrEmpty p).data j.toNat).market = k) :
    (sideContracts (positionIn (c.acctOrEmpty p).data j.toNat) (marketAt c k)).toNat < 2 ^ 50 := by
  unfold hit at found
  rw [Bool.and_eq_true, bne_iff_ne, ← position_at _ hj] at found
  have mine : positionIn (c.acctOrEmpty p).data j.toNat ∈ positions c p :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j.toNat, List.mem_range.mpr hj, rfl⟩, by simpa using found.1⟩
  have is := ((sane.2.1 p isP).2.2.2 _ mine).1
  rw [market] at is
  obtain ⟨-, a2, a3, -⟩ := sane.2.2.1 k is
  have most : MAX_OI.toNat < 2 ^ 50 := by decide
  rw [UInt64.le_iff_toNat_le] at a2 a3
  unfold sideContracts
  split
  · exact Nat.lt_of_le_of_lt a2 most
  · exact Nat.lt_of_le_of_lt a3 most

theorem few_seen {x : Query.Inputs (Fin Impl.ClearPosition.Clear.count)} {c : Chain} {pid dex p k : Pubkey}
    {j mid : UInt64} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    (a0 : x.acct Impl.ClearPosition.Clear.mkt = c.acctOrEmpty k)
    (a1 : x.acct Impl.ClearPosition.Clear.pfl = c.acctOrEmpty p) (hj : j.toNat < 8)
    (found : hit (c.acctOrEmpty p).data mid j = true)
    (market : (positionIn (c.acctOrEmpty p).data j.toNat).market = k) :
    (numbersSeen (seenOf x j)).contracts.toNat < 2 ^ 50 := by
  have few := few_contracts sane isP hj found market
  rw [(seen_eq a0 a1 hj).2]
  unfold numbersOf
  dsimp only
  exact few

/-- The position's units are part of its side. -/
theorem Closed.inside {l : Rec.Leg} {m : Rec.Market} {h : Rec.Portfolio} {w : UInt64} {n' : Numbers}
    (c : Closed (mineOf l m w) (numbersOf l m h) n') : l.rawBasis.toNat ≤ (sideUnits l m).toNat := by
  have := c.units
  simp only [mineOf, numbersOf] at this
  omega

/-- What a call that succeeded did, position `i` being the closed one. -/
theorem facts (r : Call) (done : r.Happened) : ∃ i l n', Facts r i l n' := by
  obtain ⟨ok, sane⟩ := done
  obtain ⟨-, -, -, isMkt, isPfl, -⟩ := onlyIf.1 r ok
  obtain ⟨x, j, new, read, compute, apart, data, k0, isa, isb, afterMkt, afterPfl, onlyTwo⟩ := written r ok
  have mr : r.m = Rec.Market.readBytes (r.c.acctOrEmpty r.mkt.key).data := rfl
  have h : r.h = Rec.Portfolio.readBytes (r.c.acctOrEmpty r.pfl.key).data := rfl
  obtain ⟨a, ea⟩ : ∃ a, r.c.acctOrEmpty r.mkt.key = a := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, r.c.acctOrEmpty r.pfl.key = b := ⟨_, rfl⟩
  rw [ea] at isa afterMkt mr
  rw [eb] at isb afterPfl h
  have owna : a.owner = r.pid := ea ▸ isMkt.2.1
  have sa : a.data.size = 424 := ea ▸ isMkt.2.2.1
  have sb : b.data.size = 904 := eb ▸ isPfl.2.2.1
  have marker : byteArrayReadU32 a.data 0 = Rec.Market.marker := ea ▸ isMkt.2.2.2
  have rs := read.status
  have rf := read.first
  have rm := read.market
  have ro := read.open_
  rw [isa] at rs rf
  rw [isb] at rf rm ro
  have hj := among_eight rf
  have pj := place_nat hj
  obtain ⟨found, before⟩ := among rf
  have here := position_at b.data hj
  have seenClosed : mineSeen (seenOf x j) = mineOf (positionIn b.data j.toNat) r.m
        (byteArrayReadU64 b.data (136 + j.toNat * 96)) ∧
      numbersSeen (seenOf x j) = numbersOf (positionIn b.data j.toNat) r.m r.h := by
    have := seen_eq (c := r.c) (k0 := r.mkt.key) (k1 := r.pfl.key) (j := j) (isa.trans ea.symm) (isb.trans eb.symm) hj
    rwa [eb] at this
  have few := few_seen (x := x) (j := j) sane (p := r.pfl.key) (k := r.mkt.key)
    ⟨isPfl.2.1, isPfl.2.2.1, isPfl.2.2.2, rfl⟩ (isa.trans ea.symm) (isb.trans eb.symm) hj (by rw [eb]; exact found)
    (by rw [eb, here, rm.trans k0])
  obtain ⟨settled, allowed, closed, other⟩ := closeOne_ok few compute
  -- the words written
  have mine : (seenOf x j).side = (Rec.Leg.readBytesAt b.data (Rec.Portfolio.placeOff j)).side := by
    change (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j)).side = _
    rw [isb]
  -- the portfolio: the header's words, then the words of the place
  have word : (seenOf x j).word0 = byteArrayReadU64 b.data (Rec.Portfolio.placeOff j).toNat := by
    change byteArrayReadU64 (x.acct Clear.pfl).data _ = _
    rw [isb]
  have gain : (seenOf x j).gain = (Rec.Leg.readBytesAt b.data (Rec.Portfolio.placeOff j)).posPnl := by
    change (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j)).posPnl = _
    rw [isb]
  have low : 136 ≤ (Rec.Portfolio.placeOff j).toNat := by omega
  have high : (Rec.Portfolio.placeOff j).toNat + 96 ≤ 904 := by omega
  have room : (Rec.Portfolio.placeOff j).toNat + 96 < 2 ^ 64 := by omega
  let header := (Rec.Portfolio.set [.capital new.capital, .totalLockedMm new.totalLocked, .totalMm new.totalMm,
    .totalIm new.totalIm]).words
  let place := (placeAfter (seenOf x j) .nil).words
  have words : (portfolioPuts (seenOf x j) new).words = header ++ place := rfl
  let mid := DslLifecycle.applyWordsBytes b.data header
  have midSize : mid.size = 904 := by rw [DslLifecycle.applyWordsBytes_size, sb]
  have newData : DslLifecycle.applyWordsBytes b.data (portfolioPuts (seenOf x j) new).words =
      DslLifecycle.applyWordsBytes mid place := by
    rw [words, DslLifecycle.applyWordsBytes_append]
  have placeWords : place = if ((seenOf x j).gain == 0) = true then (Rec.Leg.initAt (Rec.Portfolio.placeOff j)
      default).words
      else (Rec.Leg.setAt (Rec.Portfolio.placeOff j) [.raw0 ((seenOf x j).word0 &&& ~~~((0xFF : UInt64) <<< 8)),
          .rawBasis 0,
        .lockedMm 0, .cachedMm 0, .cachedIm 0]).words := rfl
  have miss : ∀ o n : Nat, o + n ≤ (Rec.Portfolio.placeOff j).toNat ∨ (Rec.Portfolio.placeOff j).toNat + 96 ≤ o →
      TypedRecord.Miss place o n := by
    intro o n out
    rw [placeWords]
    split
    · exact Rec.Leg.setAt_miss (Rec.Portfolio.placeOff j) _ o n room out
    · exact Rec.Leg.setAt_miss (Rec.Portfolio.placeOff j) _ o n room out
  have headerMiss : ∀ o n : Nat, 136 ≤ o → TypedRecord.Miss header o n := fun o n h =>
    Rec.Portfolio.set_miss _ o n h
  have midLeg : ∀ k : UInt64, k.toNat < 8 → Rec.Leg.readBytesAt mid (Rec.Portfolio.placeOff k) =
      Rec.Leg.readBytesAt b.data (Rec.Portfolio.placeOff k) := fun k hk => by
    have := place_nat hk
    exact Rec.Leg.readBytesAt_outside _ _ _ (by omega) (headerMiss _ _ (by omega))
  have headerAfter : Rec.Portfolio.readBytes (DslLifecycle.applyWordsBytes mid place) =
      List.foldl (fun (r : Rec.Portfolio) (q : Rec.Portfolio.Put) => q.apply r) (Rec.Portfolio.readBytes b.data)
        [.capital new.capital, .totalLockedMm new.totalLocked, .totalMm new.totalMm, .totalIm new.totalIm] := by
    refine (Rec.Portfolio.readBytesAt_outside _ 0 _ (by decide) (miss 0 136 (.inl (by omega)))).trans ?_
    exact Rec.Portfolio.readBytes_set b.data _ (by omega)
  have markerAfter : byteArrayReadU32 (DslLifecycle.applyWordsBytes mid place) 0 = byteArrayReadU32 b.data 0 := by
    have marked : byteArrayReadU32 b.data 0 = Rec.Portfolio.marker := eb ▸ isPfl.2.2.2
    rw [TypedRecord.read32_miss _ _ _ (miss 0 4 (.inl (by omega))), marked]
    exact Rec.Portfolio.set_marker b.data _ (by omega) marked
  have legNew : ∀ k : Nat, k < 8 → positionIn (r.after.acctOrEmpty r.pfl.key).data k =
      Rec.Leg.readBytesAt (DslLifecycle.applyWordsBytes mid place) (Rec.Portfolio.placeOff (UInt64.ofNat k)) :=
    fun k hk => by
      rw [afterPfl]
      dsimp only
      rw [newData, positionIn_at _ (Nat.lt_trans hk (by decide))]
  have self : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
  refine ⟨j.toNat, positionIn b.data j.toNat, numbersOut (seenOf x j) new, ?_⟩
  have hit_ := found
  unfold hit at hit_
  rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hit_
  constructor
  case sane => exact sane
  case ours => exact ⟨isPfl.2.1, isPfl.2.2.1, isPfl.2.2.2, rfl⟩
  case small => exact hj
  case here => rw [eb]
  case first =>
    intro k hk
    rw [eb]
    have k8 : k < 8 := Nat.lt_trans hk hj
    have nat : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans k8 (by decide))
    have no := before k hk
    unfold hit at no
    rw [positionIn_at _ (Nat.lt_trans k8 (by decide)), mr]
    by_cases z : (Rec.Leg.readBytesAt b.data (Rec.Portfolio.placeOff (UInt64.ofNat k))).active = 0
    · exact .inl z
    · refine .inr fun e => ?_
      rw [Bool.and_eq_false_iff] at no
      rcases no with no | no
      · rw [bne_eq_false_iff_eq] at no
        exact z no
      · exact Bool.eq_false_iff.mp no (beq_iff_eq.mpr e)
  case used =>
    rw [here]
    exact hit_.1
  case number =>
    rw [here, mr]
    exact hit_.2
  case market =>
    rw [here]
    exact rm.trans k0
  case open_ =>
    rw [here]
    exact ro
  case settled =>
    rw [here, mr]
    have e := settled
    change (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j)).entryK =
      if (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j)).side == SIDE_LONG
      then (Rec.Market.readBytes (x.acct Clear.mkt).data).kLong
      else (Rec.Market.readBytes (x.acct Clear.mkt).data).kShort at e
    rw [isa, isb] at e
    simp only [beq_iff_eq] at e
    exact e
  case status =>
    rw [mr]
    exact rs
  case data => exact data
  case apart => exact apart
  case marketOwner => rw [ea, owna]
  case marketMarker => rw [ea]; exact marker
  case marketSize => rw [ea, sa]
  case portfolioSize => rw [eb, sb]
  case reason =>
    rw [seenClosed.1, seenClosed.2] at closed
    exact (reason_iff (isa.trans ea.symm) (isb.trans eb.symm) hj (by rw [eb]) closed.inside).mp allowed
  case closed =>
    rw [eb, ← seenClosed.1, ← seenClosed.2]
    exact closed
  case marketData =>
    exact ⟨DslLifecycle.applyWordsBytes a.data (marketPuts new).words,
      (DslLifecycle.applyWordsBytes_size _ _).trans sa,
      Rec.Market.set_marker a.data _ (by omega) marker, ea ▸ afterMkt⟩
  case portfolioData =>
    exact ⟨DslLifecycle.applyWordsBytes b.data (portfolioPuts (seenOf x j) new).words,
      (DslLifecycle.applyWordsBytes_size _ _).trans sb, by rw [newData, eb]; exact markerAfter, eb ▸ afterPfl⟩
  case newMarket =>
    change marketAt r.after r.mkt.key = _
    have kept : byteArrayReadU32 (DslLifecycle.applyWordsBytes a.data (marketPuts new).words) 0 =
        Rec.Market.marker := Rec.Market.set_marker a.data _ (by omega) marker
    rw [marketAt, afterMkt]
    dsimp only
    rw [marketPuts, Rec.Market.readBytes_set _ _ (by omega), here]
    unfold numbersOut
    unfold OtherSide at other
    rw [mr, mine]
    rw [mine] at other
    by_cases long : (Rec.Leg.readBytesAt b.data (Rec.Portfolio.placeOff j)).side = SIDE_LONG
    · rw [ite_eq_left long]
      simp only [long, beq_self_eq_true, ↓reduceIte] at other ⊢
      rw [other]
      simp only [seenOf, isa]
      rfl
    · have no : ((Rec.Leg.readBytesAt b.data (Rec.Portfolio.placeOff j)).side == SIDE_LONG) = false := beq_false_of_ne
        long
      rw [ite_eq_right long]
      simp only [no, Bool.false_eq_true, ↓reduceIte] at other ⊢
      rw [other]
      simp only [seenOf, isa]
      rfl
  case newHeader =>
    change portfolioAt r.after r.pfl.key = _
    rw [portfolioAt, afterPfl]
    dsimp only
    rw [newData, headerAfter, h]
    rfl
  case places =>
    have target : Rec.Leg.readBytesAt mid (Rec.Portfolio.placeOff j) = Rec.Leg.readBytesAt b.data
        (Rec.Portfolio.placeOff j) := midLeg j hj
    have jRoom : (Rec.Portfolio.placeOff j).toNat + 96 ≤ mid.size := by omega
    refine ⟨fun k hk ne => ?_, fun paid => ?_, fun unpaid => ?_⟩
    · rw [legNew k hk, eb, positionIn_at _ (Nat.lt_trans hk (by decide))]
      have nat : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hk (by decide))
      have at_ := place_nat (j := UInt64.ofNat k) (by rw [nat]; exact hk)
      rw [nat] at at_
      rw [Rec.Leg.readBytesAt_outside _ (Rec.Portfolio.placeOff (UInt64.ofNat k)) _ (by omega) (miss _ _ (by omega))]
      rw [midLeg _ (by rw [nat]; exact hk)]
    · have still : ((seenOf x j).gain == 0) = false := by
        rw [gain]
        rw [here] at paid
        exact beq_false_of_ne paid
      rw [legNew _ hj, self, placeWords, still, ite_eq_right Bool.false_ne_true,
        Rec.Leg.readBytesAt_setAt mid (Rec.Portfolio.placeOff j) _ jRoom (by omega), target, here, word]
      have bytes := flat_word b.data (Rec.Portfolio.placeOff j) (by omega)
      dsimp only at bytes
      obtain ⟨b0, b1, b2, b4⟩ := bytes
      simp only [List.foldl_cons, List.foldl_nil, Rec.Leg.Put.apply, b0, b1, b2, b4]
      rfl
    · have zero : ((seenOf x j).gain == 0) = true := by
        rw [gain]
        rw [here] at unpaid
        exact beq_iff_eq.mpr unpaid
      rw [legNew _ hj, self, placeWords, zero, ite_eq_left rfl,
        Rec.Leg.readBytesAt_initAt mid (Rec.Portfolio.placeOff j) _ jRoom (by omega)]
      rfl
  case others =>
    intro k out
    exact r.after_of_onlyChanges ok onlyTwo out

end Percolator.Core.Proofs.ClearPosition
