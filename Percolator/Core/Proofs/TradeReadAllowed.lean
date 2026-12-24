import Percolator.Core.Proofs.TradeReadFill

/-! # A fill that the promises allow is one that the calculation accepts

`Fits` and `Uncut` of the promises, with `Sane`, give all that the calculation asks of one fill. -/
namespace Percolator.Core.Proofs.TradeRead

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Position Book Order Purse pick)
open Percolator.Core.Impl.TradeMoney (split Split.charged Split.takenOff)
open Percolator.Core.Proofs.Settle (ceilDiv add_toNat sub_toNat)
open Percolator.Core.Proofs.TradeStep (gap feeOf priceDiff)
open Percolator.Core.Proofs.TradeWorks (ofNat_toNat lossOf)
open Percolator.Core.Proofs.TradeReduces (asTrader InLimits)
open Percolator.Core.Proofs.TradeAffords (newMargin sizeA sizeB creditBefore buyerGain sellerGain)
open Percolator.Core.Proofs.CreditSafe (fundsNat shareNat)
open Percolator.Core.Proofs.PortfolioLegs (ceil_same)

variable {c : Chain} {pid dex : Pubkey} {f : Fill}

/-- What the buyer holds afterwards: `al` long or `as_` short before, `q` more now. The seller was `bl` long. -/
theorem buyer_size {s : Impl.TradeMoney.Split} {al as_ bl : UInt64} {q : Nat}
    (takes : s.buyerTakes = decide (s.closes.toNat < bl.toNat))
    (h1 : s.closes.toNat = min q (min as_.toNat bl.toNat))
    (h2 : s.over.toNat = min (q - s.closes.toNat) (max as_.toNat bl.toNat - s.closes.toNat))
    (h3 : s.closes.toNat + s.over.toNat + s.opens.toNat = q)
    (small : al.toNat + as_.toNat + q < 2 ^ 63) (one : al.toNat = 0 ∨ as_.toNat = 0) :
    (al + s.charged true + (as_ - s.takenOff true)).toNat = ((al.toNat : Int) - as_.toNat + q).natAbs := by
  unfold Split.charged Split.takenOff
  rw [takes]
  by_cases h : s.closes.toNat < bl.toNat
  · simp only [h, decide_true, ite_true, UInt64.add_zero]
    have k : s.closes.toNat = min q as_.toNat ∧ s.closes.toNat + s.over.toNat + s.opens.toNat = q := by omega
    clear h1 h2 h3 takes
    have e1 := add_toNat (a := s.opens) (b := s.over) (by omega)
    have e2 := add_toNat (a := al) (b := s.opens + s.over) (by omega)
    have e3 := sub_toNat (a := as_) (b := s.closes) (by omega)
    have e4 := add_toNat (a := al + (s.opens + s.over)) (b := as_ - s.closes) (by omega)
    rw [e4, e2, e1, e3]
    omega
  · simp only [h, decide_false, Bool.true_eq_false, ite_false]
    have k : s.closes.toNat + s.over.toNat = min q as_.toNat ∧ s.closes.toNat + s.over.toNat + s.opens.toNat = q := by
      omega
    clear h1 h2 h3 takes
    have e2 := add_toNat (a := al) (b := s.opens) (by omega)
    have e3 := add_toNat (a := s.closes) (b := s.over) (by omega)
    have e4 := sub_toNat (a := as_) (b := s.closes + s.over) (by omega)
    have e5 := add_toNat (a := al + s.opens) (b := as_ - (s.closes + s.over)) (by omega)
    rw [UInt64.add_zero, e5, e2, e4, e3]
    omega

/-- The same for the seller, `bl` long or `bs` short before. The buyer was `as_` short. -/
theorem seller_size {s : Impl.TradeMoney.Split} {as_ bl bs : UInt64} {q : Nat}
    (takes : s.buyerTakes = decide (s.closes.toNat < bl.toNat))
    (h1 : s.closes.toNat = min q (min as_.toNat bl.toNat))
    (h2 : s.over.toNat = min (q - s.closes.toNat) (max as_.toNat bl.toNat - s.closes.toNat))
    (h3 : s.closes.toNat + s.over.toNat + s.opens.toNat = q)
    (small : bl.toNat + bs.toNat + q < 2 ^ 63) (one : bl.toNat = 0 ∨ bs.toNat = 0) :
    (bl - s.takenOff false + (bs + s.charged false)).toNat = ((bl.toNat : Int) - bs.toNat + -q).natAbs := by
  unfold Split.charged Split.takenOff
  rw [takes]
  by_cases h : s.closes.toNat < bl.toNat
  · simp only [h, decide_true, Bool.false_eq_true, ite_false, UInt64.add_zero]
    have k : s.closes.toNat + s.over.toNat = min q bl.toNat ∧ s.closes.toNat + s.over.toNat + s.opens.toNat = q := by
      omega
    clear h1 h2 h3 takes
    have e5 := add_toNat (a := s.closes) (b := s.over) (by omega)
    have e6 := sub_toNat (a := bl) (b := s.closes + s.over) (by omega)
    have e7 := add_toNat (a := bs) (b := s.opens) (by omega)
    have e8 := add_toNat (a := bl - (s.closes + s.over)) (b := bs + s.opens) (by omega)
    rw [e8, e6, e5, e7]
    omega
  · simp only [h, decide_false, ite_true]
    have k : s.closes.toNat = min q bl.toNat ∧ s.closes.toNat + s.over.toNat + s.opens.toNat = q := by omega
    clear h1 h2 h3 takes
    have e1 := add_toNat (a := s.opens) (b := s.over) (by omega)
    have e6 := sub_toNat (a := bl) (b := s.closes) (by omega)
    have e7 := add_toNat (a := bs) (b := s.opens + s.over) (by omega)
    have e8 := add_toNat (a := bl - s.closes) (b := bs + (s.opens + s.over)) (by omega)
    rw [UInt64.add_zero, e8, e6, e7, e1]
    omega

/-- **The new size** is the old position and the quantity. -/
theorem Real.size (r : Real c pid dex f) :
    (sizeA (orderOf f) (buyerHas c f) (sellerHas c f)).toNat = f.sizeAfter c f.buyer ∧
    (sizeB (orderOf f) (buyerHas c f) (sellerHas c f)).toNat = f.sizeAfter c f.seller := by
  have no : ¬ f.seller = f.buyer := fun e => r.two e.symm
  obtain ⟨b1, b2, b3, b4⟩ := r.small
  have q := r.qty_le
  obtain ⟨s1, s2, s3, s4⟩ := r.split
  obtain ⟨h1, h2, h3⟩ := TradeMoney.split_ok (orderOf f).qty (buyerHas c f).short (sellerHas c f).long
  have eq : (orderOf f).qty.toNat = f.qty := ofNat_toNat r.qty
  have oA := one_side (legAt c f.buyer f.market)
  have oB := one_side (legAt c f.seller f.market)
  change (buyerHas c f).long = 0 ∨ (buyerHas c f).short = 0 at oA
  change (sellerHas c f).long = 0 ∨ (sellerHas c f).short = 0 at oB
  simp only [← UInt64.toNat_inj] at oA oB
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [eq] at h1 h2 h3
  have takes : (parts c f).buyerTakes = decide ((parts c f).closes.toNat < (sellerHas c f).long.toNat) :=
    decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
  unfold Fill.sizeAfter
  rw [ite_eq_left rfl, ite_eq_right no, position_eq r.sane r.buyer r.uncut, position_eq r.sane r.seller r.uncut]
  change _ = (((buyerHas c f).long.toNat : Int) - (buyerHas c f).short.toNat + f.qty).natAbs ∧
    _ = (((sellerHas c f).long.toNat : Int) - (sellerHas c f).short.toNat + -f.qty).natAbs
  unfold sizeA sizeB
  change ((buyerHas c f).long + (parts c f).charged true +
      ((buyerHas c f).short - (parts c f).takenOff true)).toNat = _ ∧
    ((sellerHas c f).long - (parts c f).takenOff false + ((sellerHas c f).short + (parts c f).charged false)).toNat = _
  change (parts c f).closes.toNat = _ at h1
  change (parts c f).over.toNat = min (_ - (parts c f).closes.toNat) (_ - (parts c f).closes.toNat) at h2
  change (parts c f).closes.toNat + (parts c f).over.toNat + (parts c f).opens.toNat = _ at h3
  clear s1 s2 s3 s4 eq
  generalize parts c f = s at *
  generalize (buyerHas c f).long = al at *
  generalize (buyerHas c f).short = as_ at *
  generalize (sellerHas c f).long = bl at *
  generalize (sellerHas c f).short = bs at *
  exact ⟨buyer_size takes h1 h2 h3 (by omega) oA, seller_size takes h1 h2 h3 (by omega) oB⟩

theorem margin_eq (m : Rec.Market) (size bps : UInt64) :
    newMargin (termsOf m) size bps = marginOf m size.toNat bps := by
  unfold newMargin marginOf
  simp only [← UInt64.toNat_inj, UInt64.toNat_zero]
  rw [Nat.max_comm, ← ceil_same (by decide), ← ceil_same (by decide)]
  rfl

theorem funds_eq (m : Rec.Market) : fundsNat (termsOf m).toTerms (bookOf m).pool = funds m := by
  unfold fundsNat funds termsOf bookOf Positions.most
  dsimp only
  rw [UInt16.toNat_toUInt64]
  rfl

/-- What a gain in the traded market counts. -/
theorem Real.credit_eq (_r : Real c pid dex f) (gain : Nat) :
    creditBefore (termsOf (f.m c)) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) gain =
      share (f.m c) gain ((f.m c).totalPosPnl.toNat - unpaid c f.buyer f.market - unpaid c f.seller f.market +
        f.gain c f.buyer + f.gain c f.seller).toNat := by
  unfold creditBefore
  split <;> rfl

theorem inLimits_of {m : Rec.Market} (limits : Limits m) : InLimits (termsOf m) (bookOf m) := by
  obtain ⟨-, l1, l2, l3, l4, l5, l6, value, ⟨-, order⟩, im, -, lend, floor, -, mark, -⟩ := limits
  have o := UInt64.le_iff_toNat_le.mp order
  have i : m.imBps.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp im
  have top : max m.oiLong.toNat m.oiShort.toNat * m.markPrice.toNat ≤ 10 ^ 23 :=
    Nat.le_trans value (by decide)
  refine ⟨⟨Nat.le_trans o i, i, ?_⟩, order, UInt64.le_iff_toNat_le.mp floor, UInt64.le_iff_toNat_le.mp mark,
    ⟨UInt64.le_iff_toNat_le.mp l3, l5, UInt64.le_iff_toNat_le.mp l1, ?_⟩,
    UInt64.le_iff_toNat_le.mp l4, l6, UInt64.le_iff_toNat_le.mp l2, ?_⟩
  · change m.maxFrontBps.toUInt64.toNat ≤ _
    rw [UInt16.toNat_toUInt64]
    exact lend
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left ..)) top
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right ..)) top

theorem Real.inLimits (r : Real c pid dex f) : InLimits (termsOf (f.m c)) (bookOf (f.m c)) := inLimits_of r.limits

/-- **What `Fits` says, is what the calculation asks.** -/
theorem Real.allowed (r : Real c pid dex f) :
    TradeAffords.Allowed (termsOf (f.m c)) (orderOf f) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) := by
  obtain ⟨some, high, -, -, -, -, active, -, near, room⟩ := r.fits
  obtain ⟨s1, s2, s3, s4⟩ := r.split
  have q : (orderOf f).qty.toNat = f.qty := ofNat_toNat r.qty
  have held := two_inside r.sane r.buyer r.seller r.two r.market
  have open_ : (parts c f).opens = 0 ∨ 0 < f.bothOpen c := by
    rw [← s3]
    exact (Nat.eq_zero_or_pos _).imp_left fun h => UInt64.toNat_inj.mp h
  refine ⟨?_, ?_, one_side _, one_side _, held.1, held.2.1, r.uncut, ?_, ?_, ?_⟩
  · rw [UInt64.lt_iff_toNat_lt, q]
    exact some
  · exact (ofNat_toNat r.price).symm ▸ high
  · by_cases all : f.bothClose c = f.qty
    · exact .inl (UInt64.toNat_inj.mp (by rw [q, ← all]; exact s1))
    · refine .inr (Nat.not_lt.mp fun far => ?_)
      obtain ⟨priced, wide⟩ := r.outside.mp far
      have := near priced (by omega)
      change f.far c ≤ f.mark c * ((f.m c).imBps.toNat - (f.m c).mmBps.toNat) / BPS_DEN.toNat at this
      omega
  · exact open_.imp_right fun h => beq_iff_eq.mpr (active h)
  · refine open_.imp_right fun h oi member => ?_
    dsimp only [bookOf] at member
    rw [← r.uncut.1, ← r.uncut.2] at member
    have := room h oi member
    change oi + (parts c f).opens.toNat - (parts c f).closes.toNat ≤ _ ∧ _
    rw [s1, s3, ← ceil_same (by decide)]
    exact this

/-- The fee account and the count of open positions have room. -/
theorem Real.sums (r : Real c pid dex f) (count : (f.m c).activeLegs.toNat ≤ 2 ^ 62)
    (fees : (f.m c).rewardAccrued.toNat + f.fee c f.buyer + f.fee c f.seller < 2 ^ 64) :
    TradeAffords.Sums (termsOf (f.m c)) (orderOf f) (bookOf (f.m c)) (buyerHas c f) (sellerHas c f) := by
  have open_ (p : Pubkey) (isP : PortfolioOf c pid dex p) :
      (if (holding (legAt c p f.market)).long + (holding (legAt c p f.market)).short = 0 then 0 else 1) =
        if (legAt c p f.market).side = SIDE_FLAT then 0 else 1 := by
    obtain ⟨side, zero⟩ := leg_kind r.sane isP f.market
    generalize legAt c p f.market = l at side zero
    have e : (holding l).long + (holding l).short = l.rawBasis := by
      unfold holding
      rcases side with s | s | s
      · rw [zero.mp s]
        simp
      · have : ¬ SIDE_LONG = SIDE_SHORT := by decide
        simp [s, this]
      · have : ¬ SIDE_SHORT = SIDE_LONG := by decide
        simp [s, this]
    rw [e]
    simp only [zero]
  refine ⟨?_, r.owed, ⟨?_, count⟩, ?_⟩
  · exact Nat.le_trans (UInt64.le_iff_toNat_le.mp r.limits.2.2.2.2.2.2.2.2.2.2.1) (by decide)
  · rw [open_ _ r.buyer, open_ _ r.seller]
    exact (two_inside r.sane r.buyer r.seller r.two r.market).2.2.2
  · rw [r.fees.1, r.fees.2]
    exact fees

end Percolator.Core.Proofs.TradeRead
