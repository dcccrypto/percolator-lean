import Percolator.Core.Proofs.ClearPositionSane
import LeanSVM.Verify.TransactionHandlerWorks

/-! # ClearDeadLeg: that it works for everybody (sentence 6) -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.Query
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.SaneStep

theorem term_le {a : Nat → Nat} {i n : Nat} (hi : i < n) : a i ≤ ((List.range n).map a).sum := by
  have h := sum_change (a := fun _ => 0) (b := fun j => if j = i then a i else 0) hi fun j ne => ite_eq_right ne
  simp only [Nat.add_zero, ↓reduceIte] at h
  have : ((List.range n).map fun j => if j = i then a i else 0).sum ≤ ((List.range n).map a).sum := by
    clear h hi
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      split
      · next e =>
        subst e
        omega
      · omega
  omega

/-- The one place of a position, as the handler finds it. -/
theorem find_it {c : Chain} {p : Pubkey} {j : Nat} {mid : UInt64} (once : ((positions c p).map (·.marketId)).Nodup)
    (hj : j < 8) (used : (positionIn (c.acctOrEmpty p).data j).active ≠ 0)
    (number : (positionIn (c.acctOrEmpty p).data j).marketId = mid) :
    [0, 1, 2, 3, 4, 5, 6, 7].find? (hit (c.acctOrEmpty p).data mid) = some (UInt64.ofNat j) := by
  have all : ∀ j, (hj : j < 8) → [(0 : UInt64), 1, 2, 3, 4, 5, 6, 7][j] = UInt64.ofNat j := by decide
  have nat {a : Nat} (ha : a < 8) : (UInt64.ofNat a).toNat = a :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans ha (by decide))
  have hit_eq {i : UInt64} (small : i.toNat < 8) : hit (c.acctOrEmpty p).data mid i = true ↔
      (positionIn (c.acctOrEmpty p).data i.toNat).active ≠ 0 ∧ (positionIn (c.acctOrEmpty p).data i.toNat).marketId =
          mid := by
    rw [position_at _ small]
    unfold hit
    rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  refine List.find?_eq_some_iff_getElem.mpr ⟨(hit_eq (by rw [nat hj]; exact hj)).mpr ?_, j, hj, all j hj,
    fun a ha => ?_⟩
  · rw [nat hj]
    exact ⟨used, number⟩
  · have small : a < 8 := Nat.lt_trans ha hj
    rw [all a small, Bool.not_eq_true']
    refine Bool.eq_false_iff.mpr fun yes => ?_
    have h := (hit_eq (by rw [nat small]; exact small)).mp yes
    rw [nat small] at h
    exact Nat.ne_of_lt ha (one_place once small hj h.1 used (h.2.trans number.symm))

/-- Sentence 6. -/
theorem itWorks : ItWorks := by
  intro r l vault two w0 w1 sane backed isPfl ⟨long, isMkt, member, market, open_, settled, allowed⟩
  obtain ⟨j, hj, here, used⟩ := mem_positions.mp member
  obtain ⟨totals, -, once, each⟩ := sane.2.1 r.pfl.key isPfl
  obtain ⟨-, number, -, sides, -, -⟩ := each l member
  rw [market] at number
  have apart : r.mkt.key ≠ r.pfl.key := fun e => by
    have sa : (r.c.acctOrEmpty r.mkt.key).data.size = 424 := isMkt.2.1
    rw [e, show (r.c.acctOrEmpty r.pfl.key).data.size = 904 from isPfl.2.1] at sa
    exact absurd sa (by decide)
  have saw : Saw r.inputs r.c r.metas r.sg r.ix r.pid :=
    have s := Saw.of_inputs (c := r.c) (sg := r.sg) (ix := r.ix) (pid := r.pid) r.enough
    ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have k0 : r.inputs.key Clear.mkt = r.mkt.key := (r.key_eq saw Clear.mkt).symm
  have k1 : r.inputs.key Clear.pfl = r.pfl.key := (r.key_eq saw Clear.pfl).symm
  have a0 : r.inputs.acct Clear.mkt = r.c.acctOrEmpty r.mkt.key := k0 ▸ saw.acct Clear.mkt
  have a1 : r.inputs.acct Clear.pfl = r.c.acctOrEmpty r.pfl.key := k1 ▸ saw.acct Clear.pfl
  have nat : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hj (by decide))
  have small : (UInt64.ofNat j).toNat < 8 := by rw [nat]; exact hj
  have leg := position_at (r.c.acctOrEmpty r.pfl.key).data small
  rw [nat, here] at leg
  have mr : marketAt r.c r.mkt.key = Rec.Market.readBytes (r.c.acctOrEmpty r.mkt.key).data := rfl
  have read : Read r.inputs (UInt64.ofNat j) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [saw.data, long]
      rfl
    · rw [a0]
      have al : (marketAt r.c r.mkt.key).status = STATUS_WINDDOWN ∨
          ((marketAt r.c r.mkt.key).status = STATUS_ACTIVE ∧ _) := allowed
      rw [mr] at al
      exact al.elim .inr fun h => .inl h.1
    · rw [a0, a1]
      rw [mr] at number
      exact find_it once hj (here ▸ used) ((congrArg Rec.Leg.marketId here).trans number)
    · rw [a1, k0, ← market, leg]
    · rw [a1]
      rw [leg] at open_
      exact open_
  obtain ⟨ex, en⟩ := seen_eq a0 a1 small
  rw [nat, here] at ex en
  -- the sums hold the position
  have inOwn (g : Rec.Leg → Nat) : g l ≤ heldIn r.c [r.pfl.key] r.mkt.key g := by
    have h := term_le (a := part (r.c.acctOrEmpty r.pfl.key).data r.mkt.key g) hj
    rw [← own_eq] at h
    have e : part (r.c.acctOrEmpty r.pfl.key).data r.mkt.key g j = g l := by
      unfold part
      rw [here, ite_eq_left ⟨used, market⟩]
    rw [e] at h
    simpa [heldIn_eq] using h
  have inHeader (g : Rec.Leg → UInt64) : (g l).toNat ≤ sumOf g (r.c.acctOrEmpty r.pfl.key).data := by
    have h := term_le (a := active (r.c.acctOrEmpty r.pfl.key).data g) hj
    rw [← header_sum, active_used g (here ▸ used), here] at h
    exact h
  have room : (portfolioAt r.c r.pfl.key).capital.toNat + l.lockedMm.toNat < 2 ^ 64 := by
    have paid := backed [r.pfl.key] (by simp)
    simp only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at paid
    rw [Booked.owedBy_portfolio isPfl, ite_eq_left rfl] at paid
    have small : tokens r.c vault < 2 ^ 64 := by
      unfold tokens
      dsimp only
      split
      · exact UInt64.toNat_lt _
      · decide
    have mine : l.lockedMm.toNat ≤ (portfolioAt r.c r.pfl.key).totalLockedMm.toNat :=
      Nat.le_trans (inHeader Rec.Leg.lockedMm) (Nat.le_of_eq totals.1.symm)
    omega
  obtain ⟨sL, sS, -, sN⟩ := sane.1 [r.pfl.key] (by simp) (by simpa using isPfl) r.mkt.key isMkt
  have nL := inOwn (units SIDE_LONG)
  have nS := inOwn (units SIDE_SHORT)
  have nN := inOwn (fun l => if l.side = SIDE_FLAT then 0 else 1)
  rw [ite_eq_right open_] at nN
  have mine : l.rawBasis.toNat ≤ (sideUnits l (marketAt r.c r.mkt.key)).toNat := by
    unfold sideUnits
    rcases sides.resolve_left open_ with s | s
    · simp only [units, s, ↓reduceIte] at nL
      simp only [s, beq_self_eq_true, ↓reduceIte]
      exact Nat.le_trans nL sL
    · simp only [units, s, ↓reduceIte] at nS
      rw [s, ite_eq_right (by decide)]
      exact Nat.le_trans nS sS
  have reason : Allowed (seenOf r.inputs (UInt64.ofNat j)) r.c.slot :=
    (reason_iff a0 a1 small (by rw [nat]; exact here) mine).mpr (allowed.imp id fun h => h.2)
  -- the market is within the limits
  obtain ⟨c1, c2, c3, -, -, -, -, c4, ⟨-, c5⟩, c6, -, -, c7, -⟩ := sane.2.2.1 r.mkt.key isMkt
  have oneSide : sideContracts l (marketAt r.c r.mkt.key) = (marketAt r.c r.mkt.key).oiLong ∨
      sideContracts l (marketAt r.c r.mkt.key) = (marketAt r.c r.mkt.key).oiShort := by
    unfold sideContracts
    split
    · exact .inl rfl
    · exact .inr rfl
  rw [UInt64.le_iff_toNat_le] at c2 c3 c5 c6 c7
  have cap : MAX_OI.toNat = 10 ^ 13 := by decide
  have worth : MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat = 10 ^ 23 := by decide
  have notional : MAX_MKT_NOTIONAL.toNat = 10 ^ 17 := by decide
  have whole : BPS_DEN.toNat = 10000 := by decide
  have few : (sideContracts l (marketAt r.c r.mkt.key)).toNat ≤
      max (marketAt r.c r.mkt.key).oiLong.toNat (marketAt r.c r.mkt.key).oiShort.toNat := by
    rcases oneSide with e | e
    · rw [e]
      exact Nat.le_max_left _ _
    · rw [e]
      exact Nat.le_max_right _ _
  have seenMarket : (seenOf r.inputs (UInt64.ofNat j)).mark = (marketAt r.c r.mkt.key).markPrice ∧
      (seenOf r.inputs (UInt64.ofNat j)).mmBps = (marketAt r.c r.mkt.key).mmBps ∧
      (seenOf r.inputs (UInt64.ofNat j)).minMargin = (marketAt r.c r.mkt.key).minMm ∧
      (seenOf r.inputs (UInt64.ofNat j)).windsDown = ((marketAt r.c r.mkt.key).status == STATUS_WINDDOWN) := by
    unfold seenOf
    rw [a0]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, s2, s3, s4⟩ := seenMarket
  have settled' : (seenOf r.inputs (UInt64.ofNat j)).entryK =
      (if (seenOf r.inputs (UInt64.ofNat j)).side == SIDE_LONG
      then (seenOf r.inputs (UInt64.ofNat j)).kLong else (seenOf r.inputs (UInt64.ofNat j)).kShort) := by
    change (Rec.Leg.readBytesAt (r.inputs.acct Clear.pfl).data (Rec.Portfolio.placeOff (UInt64.ofNat j))).entryK =
      if (Rec.Leg.readBytesAt (r.inputs.acct Clear.pfl).data
        (Rec.Portfolio.placeOff (UInt64.ofNat j))).side == SIDE_LONG
      then (Rec.Market.readBytes (r.inputs.acct Clear.mkt).data).kLong
      else (Rec.Market.readBytes (r.inputs.acct Clear.mkt).data).kShort
    rw [a0, a1]
    have st : l.entryK = index (marketAt r.c r.mkt.key) l.side := settled
    rw [leg, mr] at st
    simp only [beq_iff_eq]
    exact st
  obtain ⟨new, compute⟩ := closeOne_works settled' reason
    (by rw [en]; change (sideContracts l _).toNat ≤ _; omega)
    (by
      rw [en, s1]
      change (sideContracts l _).toNat * _ ≤ _
      exact Nat.le_trans (Nat.mul_le_mul_right _ few) (Nat.le_trans c4 (Nat.le_of_eq worth)))
    (by rw [s2]; omega) (by rw [s3]; omega)
    (fun up => by
      rw [s4] at up
      have on : (marketAt r.c r.mkt.key).status = STATUS_ACTIVE := by
        rcases allowed with w | w
        · have w : (marketAt r.c r.mkt.key).status = STATUS_WINDDOWN := w
          rw [w] at up
          exact absurd up (by decide)
        · exact w.1
      have even := c1 on
      rw [en]
      simp only [numbersOf, sideContracts]
      split
      · exact Nat.le_of_eq (congrArg UInt64.toNat even)
      · exact Nat.le_of_eq (congrArg UInt64.toNat even.symm))
    (by rw [ex, en]; exact mine)
    (by rw [en]; exact Nat.le_trans nN sN) (by rw [ex, en]; exact room)
    (by rw [ex, en]; exact Nat.le_trans (inHeader Rec.Leg.lockedMm) (Nat.le_of_eq totals.1.symm))
    (by rw [ex, en]; exact Nat.le_trans (inHeader Rec.Leg.cachedMm) (Nat.le_of_eq totals.2.1.symm))
    (by rw [ex, en]; exact Nat.le_trans (inHeader Rec.Leg.cachedIm) (Nat.le_of_eq totals.2.2.1.symm))
  refine r.meets_routed clear routed (safe _) (bounded _) (fun _ _ _ => rfl) (fun p listed => ?_)
    (Nat.le_of_eq long.symm) ⟨two, r.distinct_of_apart two fun a b ne => ?_, fun p listed => ?_, _, new,
      (read_iff _ _ _).mpr ⟨_, read, rfl⟩, compute⟩
  · simp only [clear, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · decide
    · decide
  · match a, b with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact apart
    | 1, 0 => exact apart.symm
    | 1, 1 => exact absurd rfl ne
  · simp only [clear, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact (r.sat_record Clear.mkt _ rfl rfl rfl rfl (by decide)).mpr ⟨fun _ => w0, fun h => absurd h (by decide),
        sane.2.2.2 _ (.inr (.inl isMkt)), isMkt.1, isMkt.2.1, isMkt.2.2.1⟩
    · exact (r.sat_record Clear.pfl _ rfl rfl rfl rfl (by decide)).mpr ⟨fun _ => w1, fun h => absurd h (by decide),
        sane.2.2.2 _ (.inr (.inr isPfl)), isPfl.1, isPfl.2.1, isPfl.2.2.1⟩

end Percolator.Core.Proofs.ClearPosition
