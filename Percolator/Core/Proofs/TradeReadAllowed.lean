import Percolator.Core.Proofs.TradeReadFill

/-! # A fill that the promises allow is one that the calculation accepts

`Fits` of the promises, with `Sane`, gives all that the calculation asks of one fill. -/
namespace Percolator.Core.Proofs.TradeRead

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill (Position Book Order Purse pick)
open Percolator.Core.Proofs.Settle (ceilDiv add_toNat sub_toNat)
open Percolator.Core.Proofs.TradeStep (gap feeOf priceDiff)
open Percolator.Core.Proofs.TradeWorks (ofNat_toNat lossOf)
open Percolator.Core.Proofs.TradeReduces (asTrader InLimits)
open Percolator.Core.Proofs.TradeAffords (sizeA sizeB creditBefore buyerGain sellerGain)
open Percolator.Core.Proofs.TradeSize (askedMargin)
open Percolator.Core.Proofs.CreditSafe (fundsNat shareNat)
open Percolator.Core.Proofs.PortfolioLegs (ceil_same)

variable {c : Chain} {pid dex : Pubkey} {f : Fill}

/-- **The new size** is the old position and the quantity. -/
theorem Real.size (r : Real c pid dex f) :
    sizeA (orderOf f) (bookOf (f.m c)) (buyerHas c f) = f.sizeAfter c f.buyer ∧
    sizeB (orderOf f) (bookOf (f.m c)) (sellerHas c f) = f.sizeAfter c f.seller := by
  have no : ¬ f.seller = f.buyer := fun e => r.two e.symm
  have q : (orderOf f).qty.toNat = f.qty := ofNat_toNat r.qty
  unfold sizeA sizeB Fill.sizeAfter
  rw [ite_eq_left rfl, ite_eq_right no, position_eq r.sane r.buyer, position_eq r.sane r.seller, q]
  exact ⟨rfl, rfl⟩

theorem margin_eq (m : Rec.Market) (size : Nat) (bps : UInt64) :
    askedMargin (termsOf m) (bookOf m) size bps = marginOf m size bps := by
  unfold askedMargin marginOf TradeSize.cushionOf cushion
  simp only [← ceil_same (show 0 < POS_SCALE.toNat by decide), ← ceil_same (show 0 < BPS_DEN.toNat by decide),
    ← ceil_same (show 0 < 2000000 by decide), ← UInt64.toNat_inj]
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
  obtain ⟨some, high, -, -, -, -, active, full, -, near, room⟩ := r.fits
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, shares, -⟩ := r.limits
  obtain ⟨s1, s2, s3, s4⟩ := r.split
  have q : (orderOf f).qty.toNat = f.qty := ofNat_toNat r.qty
  have held := two_inside r.sane r.buyer r.seller r.two r.market
  have open_ : (parts c f).opens = 0 ∨ 0 < f.bothOpen c := by
    rw [← s3]
    exact (Nat.eq_zero_or_pos _).imp_left fun h => UInt64.toNat_inj.mp h
  refine ⟨?_, ?_, one_side _, one_side _, held.1, held.2.1, ?_, ?_, ?_, ?_⟩
  · rw [UInt64.lt_iff_toNat_lt, q]
    exact some
  · exact (ofNat_toNat r.price).symm ▸ high
  · refine open_.imp_right fun h s member => ?_
    have a := full h
    have b := shares (active h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨a.1, b.1⟩
    · exact ⟨a.2, b.2⟩
  · by_cases all : f.bothClose c = f.qty
    · exact .inl (UInt64.toNat_inj.mp (by rw [q, ← all]; exact s1))
    · refine .inr (Nat.not_lt.mp fun far => ?_)
      obtain ⟨priced, wide⟩ := r.outside.mp far
      have := near priced (by omega)
      change f.far c ≤ f.mark c * ((f.m c).imBps.toNat - (f.m c).mmBps.toNat) / BPS_DEN.toNat at this
      omega
  · exact open_.imp_right fun h => beq_iff_eq.mpr (active h)
  · refine open_.imp_right fun h oi member => ?_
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
