import LeanSVM.Verify.TransactionStepFacts
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Proofs.PortfolioClose
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.Resolve
import Percolator.Core.Proofs.TradeWorks

/-!
# Proofs about the Op 13 handler: what it reads, that its reads stay in bounds, and what a run wrote

The promises are in `Percolator.Core.Audit.ClearPosition`; their proofs are in `ClearPositionPromises` and the files
after it.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslBranch LeanSVM.Verify.DslLoop LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.TransactionStep
open Percolator.Core.Audit.Resolve
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition
open Percolator.Core.Proofs.Settle (marginNat marginFor_ok contractsOf_ok)
open Percolator.Core.Proofs.Portfolio (TooFar staysActive_iff)

/-! ### Reads -/

/-- Is place `j` in use for market number `mid`? -/
def hit (d : ByteArray) (mid j : UInt64) : Bool :=
  (Rec.Leg.readBytesAt d (Rec.Portfolio.placeOff j)).active != 0 && (Rec.Leg.readBytesAt d (Rec.Portfolio.placeOff
      j)).marketId == mid

theorem isMine_eval (x : Inputs (Fin Clear.count)) (mid j : UInt64) :
    (isMine mid j).eval x = .ok (hit (x.acct Clear.pfl).data mid j) := by
  unfold isMine hit
  reads_ok [Rec.Leg.qAt.active, Rec.Leg.qAt.marketId]
  change _ = Except.ok ((byteArrayRead (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j).toNat != 0) &&
    (byteArrayReadU64 (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j + 8).toNat == mid))
  cases h : byteArrayRead (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j).toNat != 0
  all_goals rfl

theorem find_eval (x : Inputs (Fin Clear.count)) (mid base : UInt64) : (findPlace mid).eval x = .ok base ↔
    ∃ j, [0, 1, 2, 3, 4, 5, 6, 7].find? (hit (x.acct Clear.pfl).data mid) = some j ∧ base = Rec.Portfolio.placeOff j
        := by
  rw [findPlace, findMapList_eval_pure _ _ _ (hit (x.acct Clear.pfl).data mid) _ _ fun j _ => isMine_eval x mid j]
  cases [0, 1, 2, 3, 4, 5, 6, 7].find? (hit (x.acct Clear.pfl).data mid) with
  | none => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | some j =>
    change Except.ok (Rec.Portfolio.placeOff j) = .ok base ↔ _
    exact ⟨fun h => ⟨j, rfl, (Except.ok.inj h).symm⟩, fun ⟨k, h, e⟩ => by rw [Option.some.inj h, e]⟩

/-- What Op 13 sees when the position is at place `j`. -/
def seenOf (x : Inputs (Fin Clear.count)) (j : UInt64) : Seen :=
  let m := Rec.Market.readBytes (x.acct Clear.mkt).data
  let p := Rec.Portfolio.readBytes (x.acct Clear.pfl).data
  let l := Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j)
  { base := Rec.Portfolio.placeOff j, word0 := byteArrayReadU64 (x.acct Clear.pfl).data (Rec.Portfolio.placeOff
      j).toNat, side := l.side,
    entryK := l.entryK, units := l.rawBasis, locked := l.lockedMm, mm := l.cachedMm, im := l.cachedIm,
    gain := l.posPnl, windsDown := m.status == STATUS_WINDDOWN, kLong := m.kLong, kShort := m.kShort,
    oiLong := m.oiLong, oiShort := m.oiShort, rawLong := m.rawBasisLong, rawShort := m.rawBasisShort,
    activeLegs := m.activeLegs, capital := p.capital,
    totalLocked := p.totalLockedMm, totalMm := p.totalMm, totalIm := p.totalIm,
    mark := m.markPrice, last := m.lastOracleSlot, maxAge := m.maxStaleness, mmBps := m.mmBps, minMargin := m.minMm }

/-- The checks of Op 13 on the place `j`. -/
structure Read (x : Inputs (Fin Clear.count)) (j : UInt64) : Prop where
  ix : UInt64.ofNat x.ix.size = 1
  status : (Rec.Market.readBytes (x.acct Clear.mkt).data).status = STATUS_ACTIVE ∨
    (Rec.Market.readBytes (x.acct Clear.mkt).data).status = STATUS_WINDDOWN
  first : [0, 1, 2, 3, 4, 5, 6, 7].find?
    (hit (x.acct Clear.pfl).data (Rec.Market.readBytes (x.acct Clear.mkt).data).marketId) = some j
  market : (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j)).market = x.key Clear.mkt
  open_ : (Rec.Leg.readBytesAt (x.acct Clear.pfl).data (Rec.Portfolio.placeOff j)).side ≠ SIDE_FLAT

theorem read_iff (now : UInt64) (x : Inputs (Fin Clear.count)) (v : Seen) :
    (clear now).read.eval x = .ok v ↔ ∃ j, Read x j ∧ v = seenOf x j := by
  simp only [clear]
  reads_ok [Rec.Market.q.status, Rec.Market.q.marketId, Rec.Leg.qAt.market, Rec.Leg.qAt.side,
    Rec.Leg.qAt.raw0, Rec.Leg.qAt.entryK, Rec.Leg.qAt.rawBasis, Rec.Leg.qAt.lockedMm, Rec.Leg.qAt.cachedMm,
    Rec.Leg.qAt.cachedIm, Rec.Leg.qAt.posPnl, Rec.Market.q.kLong, Rec.Market.q.kShort, Rec.Market.q.oiLong,
    Rec.Market.q.oiShort, Rec.Market.q.rawBasisLong, Rec.Market.q.rawBasisShort, 
    Rec.Market.q.activeLegs, Rec.Portfolio.q.capital, Rec.Portfolio.q.totalLockedMm,
    Rec.Portfolio.q.totalMm, Rec.Portfolio.q.totalIm, Rec.Market.q.markPrice, Rec.Market.q.lastOracleSlot,
    Rec.Market.q.maxStaleness, Rec.Market.q.mmBps, Rec.Market.q.minMm, find_eval]
  constructor
  · rintro ⟨len, status, _, _, a, ⟨j, first, rfl⟩, market, side, _, _, value⟩
    exact ⟨j, ⟨len, status, first, market, side⟩, value.symm⟩
  · rintro ⟨j, ⟨len, status, first, market, side⟩, rfl⟩
    exact ⟨len, status, (), (), Rec.Portfolio.placeOff j, ⟨j, first, rfl⟩, market, side, (), (), rfl⟩


/-! ### Where the places are -/

theorem among_eight {d : ByteArray} {mid j : UInt64} (h : [0, 1, 2, 3, 4, 5, 6, 7].find? (hit d mid) = some j) :
    j.toNat < 8 := by
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem place_toNat {j o : UInt64} (small : j.toNat < 8) (within : o.toNat ≤ 96) :
    (Rec.Portfolio.placeOff j + o).toNat = 136 + j.toNat * 96 + o.toNat := by
  have header : Rec.Portfolio.size.toNat = 136 := rfl
  have each : Rec.Leg.size.toNat = 96 := rfl
  unfold Rec.Portfolio.placeOff
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, header, each,
    Nat.mod_eq_of_lt (show 96 * j.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 136 + 96 * j.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 136 + 96 * j.toNat + o.toNat < 2 ^ 64 by omega)]
  omega

theorem place_nat {j : UInt64} (small : j.toNat < 8) : (Rec.Portfolio.placeOff j).toNat = 136 + j.toNat * 96 := by
  have := place_toNat (o := 0) small (by decide)
  rwa [UInt64.add_zero, show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at this

/-! ### Bounds and frame -/

theorem bounded (now : UInt64) : (clear now).toUpdateN.Bounded := by
  refine (clear now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [clear, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 424 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 904 by decide⟩
  have market : UInt64.ofNat (x.acct Clear.mkt).data.size = 424 :=
    (sat _ (List.Mem.head _)).exactSize 424 rfl
  have portfolio : UInt64.ofNat (x.acct Clear.pfl).data.size = 904 :=
    (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 904 rfl
  have m (o : UInt64) (w : Nat) (h : o.toNat + w ≤ 424) : Query.Fits x Clear.mkt o w := by
    change _ ≤ (UInt64.ofNat (x.acct Clear.mkt).data.size).toNat
    rw [market]
    exact h
  have p (o : UInt64) (w : Nat) (h : o.toNat + w ≤ 904) : Query.Fits x Clear.pfl o w := by
    change _ ≤ (UInt64.ofNat (x.acct Clear.pfl).data.size).toNat
    rw [portfolio]
    exact h
  have leg (j o : UInt64) (w : Nat) (small : j.toNat < 8) (within : o.toNat ≤ 96) (h : o.toNat + w ≤ 96) :
      Query.Fits x Clear.pfl (Rec.Portfolio.placeOff j + o) w :=
    p _ w (by
      rw [place_toNat small within]
      omega)
  have start (j : UInt64) (w : Nat) (small : j.toNat < 8) (h : w ≤ 96) : Query.Fits x Clear.pfl
      (Rec.Portfolio.placeOff j) w :=
    p _ w (by
      rw [place_nat small]
      omega)
  have look (mid : UInt64) : (findPlace mid).bounded x := by
    refine findMapList_bounded _ _ _ _ _ (fun j hj => ?_) trivial
    have small : j.toNat < 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    refine ⟨start j 1 small (by decide), fun act _ => ?_⟩
    change if (act != 0) = true then _ else _
    split
    · exact ⟨leg j 8 8 small (by decide) (by decide), fun _ _ => trivial⟩
    · trivial
  simp only [clear]
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨m 4 1 (by decide), fun _ _ => ⟨trivial, fun _ _ =>
    ⟨m 8 8 (by decide), fun mid _ => ⟨look mid, fun base found => ?_⟩⟩⟩⟩⟩⟩
  obtain ⟨j, first, rfl⟩ := (find_eval x mid base).mp found
  have small := among_eight first
  repeat' first
    | exact trivial
    | apply And.intro
    | intro _ _
  all_goals first
    | exact start j _ small (by decide)
    | exact leg j _ _ small (by decide) (by decide)
    | exact m _ _ (by decide)
    | exact p _ _ (by decide)

theorem safe (now : UInt64) : (clear now).toUpdateN.Safe := by
  refine (clear now).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then Rec.Market.account { writable := true }
      else Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun x v slot n _ _ _ read _ i => ?_)
  · match i, j, ne with
    | 0, 1, _ => exact .inl (List.Mem.head _)
    | 1, 0, _ => exact .inr (List.Mem.head _)
    | 0, 0, ne => exact absurd rfl ne
    | 1, 1, ne => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · obtain ⟨j, checks, rfl⟩ := (read_iff now x v).mp read
    have small := among_eight checks.first
    have at_ := place_nat small
    have low : (Rec.Portfolio.placeOff j).toNat + 96 ≤ 904 := by omega
    have word : (Rec.Portfolio.placeOff j).toNat + 96 < 2 ^ 64 := by omega
    match i with
    | 0 => exact Rec.Market.set_fits _ _ (by decide)
    | 1 =>
      intro w listed
      change w ∈ (Rec.Portfolio.set [.capital n.capital, .totalLockedMm n.totalLocked, .totalMm n.totalMm,
        .totalIm n.totalIm]).words ++ (placeAfter (seenOf x j) .nil).words at listed
      rcases List.mem_append.mp listed with listed | listed
      · exact Rec.Portfolio.set_fits _ 904 (by decide) w listed
      · unfold placeAfter at listed
        change w ∈ (if ((seenOf x j).gain == 0) = true then (Rec.Leg.initAt (Rec.Portfolio.placeOff j) default).words
          else (Rec.Leg.setAt (Rec.Portfolio.placeOff j) [.raw0 ((seenOf x j).word0 &&& ~~~((0xFF : UInt64) <<< 8)),
              .rawBasis 0,
            .lockedMm 0, .cachedMm 0, .cachedIm 0]).words) at listed
        split at listed
        · exact Rec.Leg.setAt_fits (Rec.Portfolio.placeOff j) _ 904 low word w listed
        · exact Rec.Leg.setAt_fits (Rec.Portfolio.placeOff j) _ 904 low word w listed

/-! ### A call that succeeded -/

open LeanSVM.Verify.CheckedDispatch
open Percolator.Core.Audit.ClearPosition (Call)

theorem entry_eq : clearEntry =
    exactly Clear.count (Handler.entry clear LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

/-- The market's words that Op 13 writes. -/
def marketPuts (n : Closed) : LeanSVM.Writes :=
  Rec.Market.set [.oiLong n.oiLong, .oiShort n.oiShort, .rawBasisLong n.rawLong, .rawBasisShort n.rawShort,
    .activeLegs n.activeLegs]

/-- The portfolio's words that Op 13 writes. -/
def portfolioPuts (s : Seen) (n : Closed) : LeanSVM.Writes :=
  Rec.Portfolio.set [.capital n.capital, .totalLockedMm n.totalLocked, .totalMm n.totalMm, .totalIm n.totalIm]
    (placeAfter s .nil)

/-- A call runs the declared handler, on exactly two accounts. -/
theorem routed : Attempt.Routes Percolator.Core.program IxOp.clearDeadLeg (CheckedDispatch.exactly Clear.count
    (Handler.entry clear getClockSlot PErr.aliasedAccounts) Err.invalidArgument) :=
  entry_eq ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem exactCount : Call.ExactlyThisManyAccounts := fun d ok =>
  (RanCalling.exactly d.fits (d.ran_routed routed ok) (show 2 < 2 ^ 64 by decide)).1

/-- What every successful call did. -/
theorem did (d : Call) (ok : d.ok) : ∃ j new, Saw d.inputs d.c d.metas d.sg d.ix d.pid ∧
    (∀ q ∈ (clear d.c.slot).specs, q.2.Sat d.inputs q.1) ∧ Read d.inputs j ∧
    (closeOne (seenOf d.inputs j) d.c.slot).eval = .ok new ∧ d.mkt.key ≠ d.pfl.key ∧
    WroteBut d.c d.committed d.pid
      [(d.mkt.key, (marketPuts new).words), (d.pfl.key, (portfolioPuts (seenOf d.inputs j) new).words)] [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed routed ok) (show 2 < 2 ^ 64 by decide)
  obtain ⟨count, v, new, saw, sat, read, computed, apart, _, wrote⟩ :=
    Handler.ran_quiet clear (safe _) (bounded _) (fun _ _ _ _ => rfl) d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨j, checks, rfl⟩ := (read_iff _ _ _).mp read
  have k0 := d.key_eq saw Clear.mkt
  have k1 := d.key_eq saw Clear.pfl
  refine ⟨j, new, saw, sat, checks, computed, fun e => apart 0 1 (by decide) (k0.symm.trans (e.trans k1)), ?_⟩
  rw [show d.mkt.key = _ from k0, show d.pfl.key = _ from k1]
  exact wrote

/-! ### The pure step -/

/-- The position's own numbers. -/
structure Mine where
  (word0 units locked mm im : UInt64)
  windsDown : Bool

/-- The numbers of the closed side and of the portfolio, and the contracts of the other side. -/
structure Numbers where
  (contracts units openPositions free locked mm im others : UInt64)

def mineSeen (s : Seen) : Mine := ⟨s.word0, s.units, s.locked, s.mm, s.im, s.windsDown⟩

def numbersSeen (s : Seen) : Numbers :=
  ⟨if s.side == SIDE_LONG then s.oiLong else s.oiShort, if s.side == SIDE_LONG then s.rawLong else s.rawShort,
    s.activeLegs, s.capital, s.totalLocked, s.totalMm, s.totalIm, if s.side == SIDE_LONG then s.oiShort else s.oiLong⟩

def numbersOut (s : Seen) (n : Impl.ClearPosition.Closed) : Numbers :=
  ⟨if s.side == SIDE_LONG then n.oiLong else n.oiShort, if s.side == SIDE_LONG then n.rawLong else n.rawShort,
    n.activeLegs, n.capital, n.totalLocked, n.totalMm, n.totalIm, if s.side == SIDE_LONG then n.oiShort else n.oiLong⟩

/-- The other side of the market keeps its units. -/
def OtherSide (s : Seen) (n : Impl.ClearPosition.Closed) : Prop :=
  if s.side == SIDE_LONG then n.rawShort = s.rawShort else n.rawLong = s.rawLong

/-- Contracts of the position, rounded down. -/
def held (x : Mine) (n : Numbers) : Nat :=
  if n.units ≤ n.contracts then x.units.toNat else x.units.toNat * n.contracts.toNat / n.units.toNat

/-- The units of the other side. -/
def otherUnits (s : Seen) : UInt64 := if s.side == SIDE_LONG then s.rawShort else s.rawLong

/-- The margin that the position needs now. -/
def needs (s : Seen) : Nat :=
  marginNat ⟨s.mark, 0, s.mmBps, s.minMargin, 0, true⟩ ⟨0, (numbersSeen s).contracts, (numbersSeen s).units⟩ s.units s.mmBps

/-- Which positions can be closed: any in a market that winds down, one without a contract, one under the floor. -/
def Allowed (s : Seen) (slot : UInt64) : Prop :=
  let gone := held (mineSeen s) (numbersSeen s)
  s.windsDown = true ∨ gone = 0 ∨ (s.capital.toNat + s.locked.toNat + s.gain.toNat < needs s * 3 / 5 ∧
    Impl.Portfolio.young s.mark slot s.last s.maxAge = true ∧
    ¬ TooFar ((numbersSeen s).contracts.toNat - gone) ((numbersSeen s).units.toNat - s.units.toNat) (otherUnits s).toNat)

/-- What the numbers are after closing. -/
structure Closed (x : Mine) (n n' : Numbers) : Prop where
  contracts : n'.contracts.toNat + held x n = n.contracts.toNat
  units : n'.units.toNat + x.units.toNat = n.units.toNat
  openPositions : n'.openPositions.toNat + 1 = n.openPositions.toNat
  free : n'.free.toNat = n.free.toNat + x.locked.toNat
  locked : n'.locked.toNat + x.locked.toNat = n.locked.toNat
  mm : n'.mm.toNat + x.mm.toNat = n.mm.toNat
  im : n'.im.toNat + x.im.toNat = n.im.toNat
  /-- The other side gives up as many contracts, unless the market winds down. -/
  others : n'.others.toNat + (if x.windsDown then 0 else held x n) = n.others.toNat

theorem ite_ok {c : Prop} [Decidable c] {a : UInt64} {s : Scalar UInt64} {v : UInt64} :
    (Scalar.ite (decide c) (Scalar.pure a) s).eval = .ok v ↔ if c then a = v else s.eval = .ok v := by
  rw [Scalar.eval_ite]
  by_cases h : c
  · simp [h, Scalar.pure]
  · simp [h]

theorem held_ok {x : Mine} {n : Numbers} {gone : UInt64}
    (h : (Scalar.ite (decide (n.units ≤ n.contracts)) (Scalar.pure x.units)
      (mulDivFloor x.units n.contracts n.units)).eval = .ok gone) : gone.toNat = held x n := by
  unfold held
  rw [ite_ok] at h
  split at h
  · rename_i c
    rw [ite_eq_left c, h]
  · rename_i c
    rw [ite_eq_right c, (mulDivFloor_exact h).2.2.1]

private theorem plus_toNat (x y : UInt64) : (Impl.Settle.plus x y).toNat = min (x.toNat + y.toNat) (2 ^ 64 - 1) := by
  have top : Impl.Settle.most.toNat = 2 ^ 64 - 1 := rfl
  have := x.toNat_lt
  have s : (Impl.Settle.most - x).toNat = Impl.Settle.most.toNat - x.toNat :=
    MathAuto.toNat_sub_eq (by omega)
  have l := Proofs.Settle.least_toNat y (Impl.Settle.most - x)
  unfold Impl.Settle.plus
  rw [UInt64.toNat_add, l, s, top, Nat.mod_eq_of_lt (by omega)]
  omega

theorem underFloor_ok {s : Seen} {contracts units : UInt64} {low : Bool}
    (h : (underFloor s contracts units).eval = .ok low) :
    low = true ↔ s.capital.toNat + s.locked.toNat + s.gain.toNat <
      marginNat ⟨s.mark, 0, s.mmBps, s.minMargin, 0, true⟩ ⟨0, contracts, units⟩ s.units s.mmBps * 3 / 5 := by
  simp only [underFloor, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨n, hn, mm, hm, limit, hl, rfl⟩ := h
  have e := marginFor_ok (contractsOf_ok hn) hm
  have f := (mulDivFloor_exact hl).2.2.1
  rw [e] at f
  change limit.toNat = _ * 3 / 5 at f
  have := limit.toNat_lt
  rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, plus_toNat, plus_toNat, ← f]
  omega

theorem closeOne_ok {s : Seen} {slot : UInt64} {n : Impl.ClearPosition.Closed}
    (small : (numbersSeen s).contracts.toNat < 2 ^ 50) (h : (closeOne s slot).eval = .ok n) :
    s.entryK = (if s.side == SIDE_LONG then s.kLong else s.kShort) ∧
    Allowed s slot ∧ Closed (mineSeen s) (numbersSeen s) (numbersOut s n) ∧ OtherSide s n := by
  unfold OtherSide Allowed needs otherUnits
  unfold mineSeen numbersSeen numbersOut at *
  unfold closeOne at h
  unfold pick at h
  generalize (s.side == SIDE_LONG) = long at h small ⊢
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, beq_iff_eq, Bool.or_eq_true,
    Bool.and_eq_true, exists_and_left, exists_const] at h
  obtain ⟨settled, gone, h0, low, hlow, ok, o, ho, a, h1, b, h2, far, d, h3, e, h4, f, h5, g, h6, k, h7, eq⟩ := h
  subst eq
  obtain ⟨io, eo⟩ := checkedSub_exact ho
  obtain ⟨i1, e1⟩ := checkedSub_exact h1
  obtain ⟨i2, e2⟩ := checkedSub_exact h2
  obtain ⟨i3, e3⟩ := checkedSub_exact h3
  obtain ⟨-, -, e4⟩ := checkedAdd_exact h4
  obtain ⟨i5, e5⟩ := checkedSub_exact h5
  obtain ⟨i6, e6⟩ := checkedSub_exact h6
  obtain ⟨i7, e7⟩ := checkedSub_exact h7
  have one : (1 : UInt64).toNat = 1 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  have under := underFloor_ok hlow
  cases long
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at settled h0 ok ho h1 h2 io i1 i2 eo e1 e2 far under small ⊢
    have gone_ := held_ok (x := mineSeen s) (n := ⟨_, _, 0, 0, 0, 0, 0, 0⟩) h0
    generalize hg : held _ _ = all
    have gone_ : gone.toNat = all := gone_.trans hg
    subst gone_
    refine ⟨settled, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
    · by_cases w : s.windsDown = true
      · exact .inl w
      refine .inr ?_
      by_cases z : gone = 0
      · exact .inl (z ▸ rfl)
      refine .inr ?_
      obtain ⟨hl, hy⟩ := (ok.resolve_left fun c => c.elim w z)
      refine ⟨under.mp hl, hy, ?_⟩
      have cut : (if s.windsDown = true then 0 else gone) = gone := ite_eq_right w
      rw [cut] at far
      have no := ((staysActive_iff (by omega)).mp (far.resolve_left z)).2.2
      rw [← e1.2, ← e2.2]
      refine fun t => no ⟨?_, t⟩
      intro c
      exact z (UInt64.toNat_inj.mp (by omega))
    all_goals try first | omega | (dsimp only; omega)
    by_cases w : s.windsDown = true
    · simp only [w, ↓reduceIte] at eo io ⊢
      omega
    · have w : s.windsDown = false := Bool.eq_false_iff.mpr w
      simp only [w, Bool.false_eq_true, ↓reduceIte] at eo io hg ⊢
      omega

/-- Within the program's limits the margin can always be computed. -/
theorem underFloor_works {s : Seen} {contracts units : UInt64} (oi : contracts.toNat ≤ 10 ^ 13)
    (value : contracts.toNat * s.mark.toNat ≤ 10 ^ 23) (bps : s.mmBps.toNat ≤ 10000)
    (minimum : s.minMargin.toNat ≤ 10 ^ 17) (mine : s.units.toNat ≤ units.toNat) :
    ∃ low, (underFloor s contracts units).eval = .ok low := by
  obtain ⟨_, h, small, -⟩ := Proofs.TradeWorks.setMargins_works (t := ⟨s.mark, 0, s.mmBps, s.minMargin, 0, true⟩)
    (s := ⟨0, contracts, units⟩) (x := ⟨0, s.units, 0, 0, 0, 0⟩) ⟨bps, Nat.zero_le _⟩ minimum oi value mine
  simp only [Impl.Settle.setMargins, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at h
  obtain ⟨n, hn, mm, hm, _, -, rfl⟩ := h
  have three : (3 : UInt64).toNat = 3 := rfl
  have five : (5 : UInt64).toNat = 5 := rfl
  have fits : mm.toNat * (3 : UInt64).toNat / (5 : UInt64).toNat < 2 ^ 64 := by
    change mm.toNat ≤ _ at small
    rw [three, five]
    omega
  simp only [underFloor, Scalar.eval_ok_bind, Scalar.eval_ok_pure]
  exact ⟨_, n, hn, mm, hm, _, (mulDivFloor_eval_ok_iff ..).mpr ⟨by decide, fits, rfl, by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]⟩, rfl⟩

/-- It works whenever the sums hold the position's parts and the free money fits in 64 bits. -/
theorem closeOne_works {s : Seen} {slot : UInt64} (settled : s.entryK = (if s.side == SIDE_LONG then s.kLong else s.kShort))
    (allowed : Allowed s slot) (oi : (numbersSeen s).contracts.toNat ≤ 10 ^ 13)
    (value : (numbersSeen s).contracts.toNat * s.mark.toNat ≤ 10 ^ 23) (bps : s.mmBps.toNat ≤ 10000)
    (minimum : s.minMargin.toNat ≤ 10 ^ 17)
    (others : s.windsDown = false → (numbersSeen s).contracts.toNat ≤ (numbersSeen s).others.toNat)
    (units : (mineSeen s).units.toNat ≤ (numbersSeen s).units.toNat)
    (openPositions : 1 ≤ (numbersSeen s).openPositions.toNat)
    (free : (numbersSeen s).free.toNat + (mineSeen s).locked.toNat < 2 ^ 64)
    (locked : (mineSeen s).locked.toNat ≤ (numbersSeen s).locked.toNat)
    (mm : (mineSeen s).mm.toNat ≤ (numbersSeen s).mm.toNat)
    (im : (mineSeen s).im.toNat ≤ (numbersSeen s).im.toNat) :
    ∃ new, (closeOne s slot).eval = .ok new := by
  obtain ⟨low, hlow⟩ := underFloor_works (s := s) oi value bps minimum units
  have under := underFloor_ok hlow
  unfold Allowed needs otherUnits at allowed
  generalize hx : mineSeen s = x at *
  generalize hn : numbersSeen s = n at *
  have hc := n.contracts.toNat_lt
  have ha : ADL_ONE.toNat = 1000000000 := rfl
  have word {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  have fits : held x n ≤ n.contracts.toNat := by
    unfold held
    split
    · next c => exact Nat.le_trans units (UInt64.le_iff_toNat_le.mp c)
    · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ units)
  obtain ⟨gone, h0, hg⟩ : ∃ gone : UInt64, (Scalar.ite (decide (n.units ≤ n.contracts)) (Scalar.pure x.units)
      (mulDivFloor x.units n.contracts n.units)).eval = .ok gone ∧ gone.toNat = held x n := by
    unfold held at fits ⊢
    simp only [ite_ok]
    split
    · exact ⟨_, rfl, rfl⟩
    · next c =>
      rw [ite_eq_right c] at fits
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp c)
      have e : (UInt64.ofNat (x.units.toNat * n.contracts.toNat / n.units.toNat)).toNat = _ :=
        word (by omega)
      exact ⟨_, (mulDivFloor_eval_ok_iff ..).mpr ⟨by omega, by omega, rfl, e⟩, e⟩
  have sub {a b e : UInt64} (h : b.toNat ≤ a.toNat) : (checkedSub a b e).eval = .ok (a - b) :=
    (checkedSub_eval_ok_iff ..).mpr ⟨h, rfl, MathAuto.toNat_sub_eq h⟩
  subst hx hn
  have zero : (0 : UInt64).toNat = 0 := rfl
  have w : (mineSeen s).windsDown = s.windsDown := rfl
  unfold closeOne pick
  unfold mineSeen numbersSeen at *
  generalize (s.side == SIDE_LONG) = long at *
  simp only [Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, beq_iff_eq, Bool.or_eq_true,
    exists_and_left, exists_const]
  simp only [Bool.and_eq_true]
  have cutLe : (if s.windsDown = true then 0 else gone).toNat ≤ (if long = true then s.oiShort else s.oiLong).toNat := by
    split
    · exact Nat.zero_le _
    · next d => exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq hg) fits) (others (Bool.eq_false_iff.mpr d))
  refine ⟨settled, _, gone, h0, low, hlow, ?_, _, sub cutLe, _,
    sub (Nat.le_trans (Nat.le_of_eq hg) fits), _, sub units, ?_, _, sub openPositions, _,
    (checkedAdd_eval_ok_iff ..).mpr ⟨free, rfl, MathAuto.toNat_add_eq free⟩, _,
    sub locked, _, sub mm, _, sub im, rfl⟩
  · rcases allowed with d | z | ⟨a, b, -⟩
    · exact .inl (.inl d)
    · exact .inl (.inr (UInt64.toNat_inj.mp (hg.trans z)))
    · exact .inr ⟨under.mpr a, b⟩
  · by_cases d : s.windsDown = true
    · exact .inl (ite_eq_left d)
    rw [ite_eq_right d]
    rcases allowed with d' | z | ⟨-, -, c⟩
    · exact absurd d' d
    · exact .inl (UInt64.toNat_inj.mp (hg.trans z))
    · have e1 : ((if long = true then s.oiLong else s.oiShort) - gone).toNat = _ := MathAuto.toNat_sub_eq
        (Nat.le_trans (Nat.le_of_eq hg) fits)
      have e2 : ((if long = true then s.rawLong else s.rawShort) - s.units).toNat = _ := MathAuto.toNat_sub_eq units
      refine .inr ((staysActive_iff (by rw [e1]; dsimp only at oi; omega)).mpr ⟨rfl, by decide, fun t => c ?_⟩)
      rw [← hg, ← e1, ← e2]
      exact t.2

end Percolator.Core.Proofs.ClearPosition
