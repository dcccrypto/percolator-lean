import Companions.Vendor.PureTradeCore
import Companions.RiskController

/-!
# RiskController v7: the solo-exit theorem (decision PROD-010, lane lean-risk-v7)

Toly's Core is used read-only: `Percolator.Verify.PureTradeCore` is his record model of `tradeCore` / `tradeNettedCore`
(Op 11 mode 4, which is what the RC's `cpiTrade` sends). The RC side is the handler's own route functions
(`useOpp`, `bookIsLong`, `legMinOk`, `gated`, `flagsOk` in `Companions.RiskController`).

Statement (`solo_exit_long`; the short holder is the mirror, `solo_exit_short`): an RC exit of a holder's WHOLE close cap
into the book on the holder's own side (LP_L for a long: long or flat by v7 (1)) is, in Core, exactly ONE mode-2 hand-off,
and the hand-off's every rounding / side / OI / maxOi / dust check passes: the only Core steps left on the path are the two
settlements (holder and book), the holder's debit, the book's trade fee, the book's credit and the book's IM. On success the
holder is flat. Nothing on the path depends on the opposite book, on other holders, on OI headroom (a hand-off does not
change OI) or on the side's ADL ratio beyond `cap ≥ 1` (which `raw ≥ 1000` guarantees under Toly's ADL floor
`raw ≤ 1000·oi`, `ExitV7.raw_min_cap_pos`).

Residuals (stated, not hidden): R1 the receiving book's fee / IM (Core 108 / 107) until anyone deposits into it (Core Op 6);
R2 a holder who self-shaped a leg below 1000 raw through P2P (the RC refuses such legs on its own fills, 1034);
and Core's settlement of the holder (a bankrupt holder exits by Liquidate, Core Op 12).
-/

namespace Companions.RiskControllerExit
open Percolator.Verify.PureTradeCore

/-! ### Shape: the fields a hand-off's checks read -/

/-- Market fields read by `tcHand`'s guard, `sideCapAndRed`, the dust guard and the at-mark spread / seller checks. -/
structure MShape where
  status : Nat
  lastOracleSlot : Nat
  maxStaleness : Nat
  markPrice : Nat
  oiLong : Nat
  oiShort : Nat
  rawBasisLong : Nat
  rawBasisShort : Nat
  adlLong : Nat
  adlShort : Nat
deriving DecidableEq

def mshape (m : PureMarket) : MShape :=
  ⟨m.status, m.lastOracleSlot, m.maxStaleness, m.markPrice, m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort,
   m.adlLong, m.adlShort⟩

/-- A world's shape at market `e.j`: the market fields above and (side, raw basis) of both parties' legs. -/
def shape (e : Env) (w : World) : MShape × (Nat × Nat) × (Nat × Nat) :=
  (mshape (w.mkts e.j), ((w.leg e true).side, (w.leg e true).rawBasis), ((w.leg e false).side, (w.leg e false).rawBasis))

theorem leg_put (e : Env) (w : World) (b b' : Bool) (h : PurePflHdr) (x : PureLeg) :
    (w.put e b h x).leg e b' = if b' = b then x else w.leg e b' := by
  cases b <;> cases b' <;> simp [World.put, World.setPfl, World.leg, World.pfl, upd]

theorem mkts_put (e : Env) (w : World) (b : Bool) (h : PurePflHdr) (x : PureLeg) : (w.put e b h x).mkts = w.mkts := by
  cases b <;> rfl

theorem leg_setMkt (e : Env) (w : World) (m : PureMarket) (b : Bool) : (w.setMkt e m).leg e b = w.leg e b := by
  cases b <;> rfl

theorem leg_setDex (e : Env) (w : World) (d : PureDex) (b : Bool) : (w.setDex d).leg e b = w.leg e b := by
  cases b <;> rfl

theorem mkt_setMkt (e : Env) (w : World) (m : PureMarket) : (w.setMkt e m).mkts e.j = m := by
  simp [World.setMkt, upd]

/-- `put` of a leg with the same side and raw basis keeps the shape. -/
theorem shape_put (e : Env) (w : World) (b : Bool) (h : PurePflHdr) (x : PureLeg)
    (hs : x.side = (w.leg e b).side) (hr : x.rawBasis = (w.leg e b).rawBasis) : shape e (w.put e b h x) = shape e w := by
  unfold shape; rw [mkts_put, leg_put, leg_put]
  cases b <;> simp_all

theorem syncLeg_shape (e : Env) (b : Bool) (w w' : World) (h : syncLeg e b w = some w') : shape e w' = shape e w := by
  unfold syncLeg at h
  simp only at h
  split at h
  · split at h
    · cases h; exact shape_put _ _ _ _ _ rfl rfl
    · cases h
  · cases h; exact shape_put _ _ _ _ _ rfl rfl

theorem shape_setMkt (e : Env) (w : World) (m : PureMarket) (hm : mshape m = mshape (w.mkts e.j)) :
    shape e (w.setMkt e m) = shape e w := by
  unfold shape; rw [mkt_setMkt, leg_setMkt, leg_setMkt, hm]

theorem shape_setDex (e : Env) (w : World) (d : PureDex) : shape e (w.setDex d) = shape e w := by
  unfold shape; rw [leg_setDex, leg_setDex]; rfl

theorem settleLoss_shape (e : Env) (b : Bool) (kS loss : Nat) (w w' : World) (h : settleLoss e b kS loss w = some w') :
    shape e w' = shape e w := by
  unfold settleLoss at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
      rw [shape_setDex, shape_setMkt]
      · exact shape_put _ _ _ _ _ rfl rfl
      · rw [mkts_put]; rfl
    · cases h

theorem settleK_shape (e : Env) (b : Bool) (w w' : World) (h : settleK e b w = some w') : shape e w' = shape e w := by
  unfold settleK at h
  simp only at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
      rw [shape_setDex, shape_setMkt]
      · exact shape_put _ _ _ _ _ rfl rfl
      · rw [mkts_put]; rfl
    · split at h
      · exact settleLoss_shape _ _ _ _ _ _ h
      · cases h; rfl

theorem payWinner_shape (e : Env) (b : Bool) (pp fromR fromIns : Nat) (w : World) :
    shape e (payWinner e b pp fromR fromIns w) = shape e w := by
  unfold payWinner
  simp only
  rw [shape_setDex, shape_setMkt]
  · exact shape_put _ _ _ _ _ rfl rfl
  · rw [mkts_put]; rfl

theorem realizeLeg_cases (e : Env) (b : Bool) (w w' : World) (h : realizeLeg e b w = some w') :
    w' = w ∨ ∃ pp fromR fromIns, w' = payWinner e b pp fromR fromIns w := by
  unfold realizeLeg at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; exact Or.inl rfl) | (cases h; exact Or.inr ⟨_, _, _, rfl⟩) | cases h

theorem realizeLeg_shape (e : Env) (b : Bool) (w w' : World) (h : realizeLeg e b w = some w') : shape e w' = shape e w := by
  rcases realizeLeg_cases e b w w' h with rfl | ⟨pp, fr, fi, rfl⟩
  · rfl
  · exact payWinner_shape _ _ _ _ _ _

theorem kc_some {f g : St} {w w' : World} (h : (f ⟫ g) w = some w') : ∃ w1, f w = some w1 ∧ g w1 = some w' := by
  unfold kc at h
  cases hf : f w with
  | none => rw [hf] at h; cases h
  | some w1 => rw [hf] at h; exact ⟨w1, rfl, h⟩

/-- Core's settlement of a leg (K-index settle, realize, margin sync) never changes a side, a raw basis or the market's
    OI / raw / ADL / status / oracle fields. -/
theorem settleLeg_shape (e : Env) (b : Bool) (w w' : World) (h : settleLeg e b w = some w') : shape e w' = shape e w := by
  unfold settleLeg at h
  obtain ⟨w1, h1, h2⟩ := kc_some h
  obtain ⟨w2, h3, h4⟩ := kc_some h2
  rw [syncLeg_shape _ _ _ _ h4, realizeLeg_shape _ _ _ _ h3, settleK_shape _ _ _ _ h1]

/-! ### After the settlement: the hand-off's own steps -/

theorem syncLeg_mkts (e : Env) (b : Bool) (w w' : World) (h : syncLeg e b w = some w') : w'.mkts = w.mkts := by
  unfold syncLeg at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; exact mkts_put _ _ _ _ _) | cases h

theorem syncLeg_other (e : Env) (b : Bool) (w w' : World) (h : syncLeg e b w = some w') : w'.leg e (!b) = w.leg e (!b) := by
  unfold syncLeg at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; rw [leg_put]; cases b <;> rfl) | cases h

theorem debitLeg_mkts (e : Env) (b : Bool) (x : Nat) (w w' : World) (h : debitLeg e b x w = some w') : w'.mkts = w.mkts := by
  unfold debitLeg at h
  dsimp only at h
  split at h
  · rw [syncLeg_mkts _ _ _ _ h, mkts_put]
  · cases h

theorem creditLeg_mkts (e : Env) (b : Bool) (side x : Nat) (w w' : World) (h : creditLeg e b side x w = some w') :
    w'.mkts = w.mkts := by
  unfold creditLeg at h
  dsimp only at h
  split at h
  · rw [syncLeg_mkts _ _ _ _ h, mkts_put]
  · cases h

theorem creditLeg_other (e : Env) (b : Bool) (side x : Nat) (w w' : World) (h : creditLeg e b side x w = some w') :
    w'.leg e (!b) = w.leg e (!b) := by
  unfold creditLeg at h
  dsimp only at h
  split at h
  · rw [syncLeg_other _ _ _ _ h, leg_put]; cases b <;> rfl
  · cases h

theorem chargeFee_mark (e : Env) (b : Bool) (q : Nat) (w w' : World) (h : chargeFee e b q w = some w') :
    (w'.mkts e.j).markPrice = (w.mkts e.j).markPrice := by
  unfold chargeFee at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h; simp [World.setDex, World.setMkt, upd, mkts_put]) | cases h

theorem chargeFee_other (e : Env) (b : Bool) (q : Nat) (w w' : World) (h : chargeFee e b q w = some w') :
    w'.leg e (!b) = w.leg e (!b) := by
  unfold chargeFee at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h; rw [leg_setDex, leg_setMkt, leg_put]; cases b <;> rfl) | cases h

theorem requireIm_eq (e : Env) (b : Bool) (w w' : World) (h : requireIm e b w = some w') : w' = w := by
  unfold requireIm at h; split at h
  · cases h; rfl
  · cases h

/-- The hand-off with every rounding / side / OI / dust check already discharged: the steps Core still runs. Party `true`
    is the holder (seller of the leg), party `false` the receiving book. -/
def handPipe (e : Env) (q r side : Nat) : St :=
  settleLeg e true ⟫ settleLeg e false ⟫ debitLeg e true r ⟫ chargeFee e false q ⟫ creditLeg e false side r ⟫
    requireIm e false ⟫ freeLeg e true

theorem bind_congr_some {α β : Type} (o : Option α) (f g : α → Option β) (h : ∀ a, o = some a → f a = g a) :
    o.bind f = o.bind g := by
  cases o with
  | none => rfl
  | some a => exact h a rfl

/-- `tcHandBody` (Core `tradeCore` mode 2 / 3, K:1063-1121) at qty = the holder's whole close cap and px = mark is
    `handPipe`: `sideCapAndRed` returns the whole raw leg (K:895 snap), the dust guard is vacuous, the spread and the
    seller check are no-ops at mark. -/
theorem tcHandBody_full (e : Env) (mode q px r : Nat) (w0 : World)
    (hscr : (if mode = 2 then sideCapAndRed (w0.mkts e.j).oiLong (w0.mkts e.j).rawBasisLong (w0.leg e true).rawBasis q
             else sideCapAndRed (w0.mkts e.j).oiShort (w0.mkts e.j).rawBasisShort (w0.leg e true).rawBasis q) = some r)
    (hr : (w0.leg e true).rawBasis = r) (hpx : px = (w0.mkts e.j).markPrice) :
    tcHandBody e mode q px w0 = handPipe e q r (if mode = 2 then 1 else 2) w0 := by
  unfold tcHandBody handPipe
  show (settleLeg e true w0).bind _ = (settleLeg e true w0).bind _
  apply bind_congr_some; intro w1 h1
  show (settleLeg e false w1).bind _ = (settleLeg e false w1).bind _
  apply bind_congr_some; intro w2 h2
  have hs : shape e w2 = shape e w0 := by rw [settleLeg_shape _ _ _ _ h2, settleLeg_shape _ _ _ _ h1]
  simp only [shape, mshape, Prod.mk.injEq, MShape.mk.injEq] at hs
  obtain ⟨⟨_, _, _, hmk, hoiL, hoiS, hrL, hrS, _, _⟩, ⟨_, hra⟩, _⟩ := hs
  -- the withVal value on the settled world is the same `some r`
  show (withVal _ _) w2 = _
  unfold withVal
  have hv : (if mode = 2 then sideCapAndRed (w2.mkts e.j).oiLong (w2.mkts e.j).rawBasisLong (w2.leg e true).rawBasis q
      else sideCapAndRed (w2.mkts e.j).oiShort (w2.mkts e.j).rawBasisShort (w2.leg e true).rawBasis q) = some r := by
    rw [hoiL, hoiS, hrL, hrS, hra]; exact hscr
  dsimp only
  rw [hv, Option.bind_some]
  show guardW _ _ w2 = _
  unfold guardW
  rw [ite_eq_left (by intro hlt; rw [hra, hr, Nat.sub_self] at hlt; exact absurd hlt (Nat.lt_irrefl 0))]
  show (debitLeg e true r w2).bind _ = (debitLeg e true r w2).bind _
  apply bind_congr_some; intro w3 h3
  have hm3 : (w3.mkts e.j).markPrice = px := by rw [debitLeg_mkts _ _ _ _ _ h3, hmk, hpx]
  have hsp : applySpread e (decide (mode = 3)) true q px w3 = some w3 := by
    unfold applySpread; dsimp only; rw [ite_eq_left (Or.inr hm3.symm)]
  show (applySpread e (decide (mode = 3)) true q px w3).bind _ = _
  rw [hsp, Option.bind_some]
  show (chargeFee e false q w3).bind _ = (chargeFee e false q w3).bind _
  apply bind_congr_some; intro w4 h4
  have hm4 : (w4.mkts e.j).markPrice = px := by rw [chargeFee_mark _ _ _ _ _ h4, hm3]
  show (creditLeg e false _ r w4).bind _ = (creditLeg e false _ r w4).bind _
  apply bind_congr_some; intro w5 h5
  have hm5 : (w5.mkts e.j).markPrice = px := by rw [creditLeg_mkts _ _ _ _ _ _ h5, hm4]
  show (requireIm e false w5).bind _ = (requireIm e false w5).bind _
  apply bind_congr_some; intro w6 h6
  have hm6 : (w6.mkts e.j).markPrice = px := by rw [requireIm_eq _ _ _ _ h6, hm5]
  have hsc : sellerCheck e mode px w6 = some w6 := by
    unfold sellerCheck; dsimp only; rw [ite_eq_right (by intro ⟨_, hne, _⟩; exact hne hm6.symm)]
  show (sellerCheck e mode px w6).bind _ = _
  rw [hsc, Option.bind_some]

/-! ### The full close cap is burnt whole (Core `sideCapAndRedU64` K:888-897, snap at qty = cap) -/

/-- Core's close cap of a raw leg `R` on a side with `(oi, rM)` (`sideCapAndRed`'s `cap`). -/
def capN (oi rM R : Nat) : Nat := if oi = rM then min R oi else min (R * oi / rM) oi

theorem capN_le (oi rM R : Nat) : capN oi rM R ≤ oi := by
  unfold capN; split <;> exact Nat.min_le_right _ _

theorem scr_full (oi rM R : Nat) (hrM : 0 < rM) (hR : 0 < R) (hle : R ≤ rM) :
    sideCapAndRed oi rM R (capN oi rM R) = some R := by
  have hc := capN_le oi rM R
  unfold sideCapAndRed
  rw [ite_eq_left ⟨hc, hR, hrM⟩]
  dsimp only
  have hcap : (if oi = rM then min R oi else min (R * oi / rM) oi) = capN oi rM R := rfl
  rw [hcap, ite_eq_left (Nat.le_refl _), ite_eq_left rfl, ite_eq_left ⟨hR, Nat.le_refl _, hle⟩]

/-- Toly's `legCloseCap` (mode 4's cap) is `capN` for a leg on the target side, and 0 otherwise. -/
theorem legCloseCap_eq (m : PureMarket) (l : PureLeg) (tgt : Nat) (h : 0 < legCloseCap m l tgt) :
    l.side = tgt ∧ 0 < l.rawBasis ∧ 0 < (if tgt = 1 then m.oiLong else m.oiShort) ∧
      0 < (if tgt = 1 then m.rawBasisLong else m.rawBasisShort) ∧
      legCloseCap m l tgt = capN (if tgt = 1 then m.oiLong else m.oiShort) (if tgt = 1 then m.rawBasisLong else m.rawBasisShort) l.rawBasis := by
  unfold legCloseCap at h ⊢
  dsimp only at h ⊢
  by_cases hz : l.side ≠ tgt ∨ l.rawBasis = 0 ∨ (if tgt = 1 then m.oiLong else m.oiShort) = 0 ∨
      (if tgt = 1 then m.rawBasisLong else m.rawBasisShort) = 0
  · rw [ite_eq_left hz] at h; exact absurd h (Nat.lt_irrefl 0)
  · rw [ite_eq_right hz]
    simp only [not_or, Decidable.not_not] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    exact ⟨h1, Nat.pos_of_ne_zero h2, Nat.pos_of_ne_zero h3, Nat.pos_of_ne_zero h4, rfl⟩

theorem legCloseCap_off (m : PureMarket) (l : PureLeg) (tgt : Nat) (h : l.side ≠ tgt) : legCloseCap m l tgt = 0 := by
  unfold legCloseCap; dsimp only; rw [ite_eq_left (Or.inl h)]

@[simp] theorem swapW_mkts (w : World) : (swapW w).mkts = w.mkts := rfl
@[simp] theorem swapW_leg_true (e : Env) (w : World) : (swapW w).leg e true = w.leg e false := rfl
@[simp] theorem swapW_leg_false (e : Env) (w : World) : (swapW w).leg e false = w.leg e true := rfl
@[simp] theorem swapW_swapW (w : World) : swapW (swapW w) = w := rfl

/-! ### `tcHand`: the guard passes -/

theorem tcHand_full (e : Env) (mode q px r : Nat) (w0 : World)
    (hst : ((w0.mkts e.j).status = 0 ∧ oracleFresh (w0.mkts e.j) e.cur) ∨ (w0.mkts e.j).status = 1)
    (hoi : 0 < (if mode = 2 then (w0.mkts e.j).oiLong else (w0.mkts e.j).oiShort))
    (hq : q ≤ (if mode = 2 then (w0.mkts e.j).oiLong else (w0.mkts e.j).oiShort))
    (hside : (w0.leg e true).side = (if mode = 2 then 1 else 2))
    (hscr : (if mode = 2 then sideCapAndRed (w0.mkts e.j).oiLong (w0.mkts e.j).rawBasisLong (w0.leg e true).rawBasis q
             else sideCapAndRed (w0.mkts e.j).oiShort (w0.mkts e.j).rawBasisShort (w0.leg e true).rawBasis q) = some r)
    (hr : (w0.leg e true).rawBasis = r) (hpx : px = (w0.mkts e.j).markPrice) :
    tcHand e mode q px w0 = handPipe e q r (if mode = 2 then 1 else 2) w0 := by
  unfold tcHand guardW
  have hg : (let m := w0.mkts e.j
      (m.status = 0 ∨ m.status = 1) ∧ (m.status = 0 → oracleFresh m e.cur) ∧
      0 < (if mode = 2 then m.oiLong else m.oiShort) ∧ q ≤ (if mode = 2 then m.oiLong else m.oiShort) ∧
      (w0.leg e true).side = (if mode = 2 then 1 else 2)) := by
    dsimp only
    refine ⟨?_, ?_, hoi, hq, hside⟩
    · rcases hst with ⟨h, _⟩ | h
      · exact Or.inl h
      · exact Or.inr h
    · intro h0
      rcases hst with ⟨_, hf⟩ | h1
      · exact hf
      · rw [h0] at h1; exact absurd h1 (by decide)
  rw [ite_eq_left hg]
  exact tcHandBody_full e mode q px r w0 hscr hr hpx

/-! ### Mode 4 (what the RC sends): exactly one hand-off into the own-side book -/

/-- LONG holder (party `false` of Op 11 = the seller) exits her WHOLE close cap into LP_L (party `true` = the buyer, long or
    flat by v7 (1)): Core mode 4 nets nothing (LP_L has no short), plans one mode-2 hand-off of the whole cap (`hoPlan`), and
    that hand-off is `handPipe` on the swapped world (holder = party `true` there). -/
theorem netted_long_exit (e : Env) (w : World) (px : Nat) (aw : Bool) (hj : e.j < 8)
    (hbook : (w.leg e true).side ≠ 2)
    (hcap : 0 < legCloseCap (w.mkts e.j) (w.leg e false) 1)
    (hle : (w.leg e false).rawBasis ≤ (w.mkts e.j).rawBasisLong)
    (hst : ((w.mkts e.j).status = 0 ∧ oracleFresh (w.mkts e.j) e.cur) ∨ (w.mkts e.j).status = 1)
    (hpx : px = (w.mkts e.j).markPrice) :
    pureTradeNettedCore e (legCloseCap (w.mkts e.j) (w.leg e false) 1) px aw w =
      (handPipe e (legCloseCap (w.mkts e.j) (w.leg e false) 1) (w.leg e false).rawBasis 1 (swapW w)).map
        (fun w2 => (swapW w2, true, false)) := by
  obtain ⟨hs, hR, hoi, hrM, hceq⟩ := legCloseCap_eq _ _ 1 hcap
  simp only [ite_true] at hoi hrM hceq
  generalize hqd : legCloseCap (w.mkts e.j) (w.leg e false) 1 = q at *
  have hq0 : q ≠ 0 := Nat.pos_iff_ne_zero.mp hcap
  have hB : legCloseCap (w.mkts e.j) (w.leg e true) 2 = 0 := legCloseCap_off _ _ _ hbook
  unfold pureTradeNettedCore
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hq0 h; exact h hj)]
  dsimp only
  rw [hB, hqd, Nat.zero_min, Nat.min_zero, ite_eq_right (Nat.lt_irrefl 0), Nat.sub_zero]
  dsimp only
  have hplan : hoPlan e q w = (2, q) := by
    unfold hoPlan; dsimp only; rw [hqd, ite_eq_left hcap, Nat.min_self]
  rw [ite_eq_left hcap, hplan]
  dsimp only
  rw [ite_eq_left rfl]
  have hcore : pureTradeCore e 2 q px aw (swapW w) =
      handPipe e q (w.leg e false).rawBasis 1 (swapW w) := by
    unfold pureTradeCore
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hq0 h; exact h hj), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left (Or.inl rfl)]
    have := tcHand_full e 2 q px (w.leg e false).rawBasis (swapW w) hst
      (by simpa [swapW_mkts] using hoi) (by rw [hceq]; simpa [swapW_mkts] using capN_le _ _ _) (by simpa [swapW_leg_true] using hs)
      (by simp only [ite_true, swapW_mkts, swapW_leg_true]; rw [hceq]; exact scr_full _ _ _ hrM hR hle) rfl (by rw [swapW_mkts]; exact hpx)
    simpa using this
  unfold viaSwap
  rw [hcore]
  cases handPipe e q (w.leg e false).rawBasis 1 (swapW w) with
  | none => rfl
  | some w2 => simp

/-- SHORT holder (party `true` of Op 11 = the buyer) exits her WHOLE close cap into LP_S (party `false` = the seller, short or
    flat by v7 (1)): Core mode 4 nets nothing (LP_S has no long), plans one mode-3 hand-off of the whole cap, which is
    `handPipe` (holder = party `true`). -/
theorem netted_short_exit (e : Env) (w : World) (px : Nat) (aw : Bool) (hj : e.j < 8)
    (hbook : (w.leg e false).side ≠ 1)
    (hcap : 0 < legCloseCap (w.mkts e.j) (w.leg e true) 2)
    (hle : (w.leg e true).rawBasis ≤ (w.mkts e.j).rawBasisShort)
    (hst : ((w.mkts e.j).status = 0 ∧ oracleFresh (w.mkts e.j) e.cur) ∨ (w.mkts e.j).status = 1)
    (hpx : px = (w.mkts e.j).markPrice) :
    pureTradeNettedCore e (legCloseCap (w.mkts e.j) (w.leg e true) 2) px aw w =
      (handPipe e (legCloseCap (w.mkts e.j) (w.leg e true) 2) (w.leg e true).rawBasis 2 w).map
        (fun w2 => (w2, false, true)) := by
  obtain ⟨hs, hR, hoi, hrM, hceq⟩ := legCloseCap_eq _ _ 2 hcap
  simp only [show (2 : Nat) ≠ 1 by decide, ite_false] at hoi hrM hceq
  generalize hqd : legCloseCap (w.mkts e.j) (w.leg e true) 2 = q at *
  have hq0 : q ≠ 0 := Nat.pos_iff_ne_zero.mp hcap
  have hB : legCloseCap (w.mkts e.j) (w.leg e false) 1 = 0 := legCloseCap_off _ _ _ hbook
  unfold pureTradeNettedCore
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hq0 h; exact h hj)]
  dsimp only
  rw [hB, hqd, Nat.min_zero, Nat.min_zero, ite_eq_right (Nat.lt_irrefl 0), Nat.sub_zero]
  dsimp only
  have hplan : hoPlan e q w = (3, q) := by
    unfold hoPlan; dsimp only; rw [hB, hqd, ite_eq_right (Nat.lt_irrefl 0), ite_eq_left hcap, Nat.min_self]
  rw [ite_eq_left hcap, hplan]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_left rfl]
  have hcore : pureTradeCore e 3 q px aw w = handPipe e q (w.leg e true).rawBasis 2 w := by
    unfold pureTradeCore
    rw [ite_eq_right (by intro h; rcases h with h | h; exact hq0 h; exact h hj), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left (Or.inr rfl)]
    have := tcHand_full e 3 q px (w.leg e true).rawBasis w hst
      (by simpa using hoi) (by rw [hceq]; simpa using capN_le _ _ _) (by simpa using hs)
      (by simp only [show (3 : Nat) ≠ 2 by decide, ite_false]; rw [hceq]; exact scr_full _ _ _ hrM hR hle) rfl hpx
    simpa using this
  rw [hcore]
  cases handPipe e q (w.leg e true).rawBasis 2 w with
  | none => rfl
  | some w2 => simp

/-! ### On success the holder is flat -/

theorem debitLeg_raw (e : Env) (b : Bool) (x : Nat) (w w' : World) (h : debitLeg e b x w = some w') :
    (w'.leg e b).rawBasis = (w.leg e b).rawBasis - x := by
  unfold debitLeg at h
  dsimp only at h
  split at h
  · have hs := syncLeg_shape _ _ _ _ h
    simp only [shape, Prod.mk.injEq] at hs
    obtain ⟨_, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hs
    cases b
    · rw [h2, leg_put]; rfl
    · rw [h1, leg_put]; rfl
  · cases h

theorem freeLeg_raw (e : Env) (b : Bool) (w w' : World) (h : freeLeg e b w = some w') :
    (w'.leg e b).rawBasis = (w.leg e b).rawBasis := by
  unfold freeLeg at h
  dsimp only at h
  split at h
  · cases h; rw [leg_put, ite_eq_left rfl]; rename_i hz; exact hz.2.1.symm
  · cases h; rfl

/-- Whatever `handPipe` returns, the holder (party `true`) holds raw 0 in this market: she is flat. -/
theorem handPipe_flat (e : Env) (q r side : Nat) (w0 w' : World) (hr : (w0.leg e true).rawBasis = r)
    (h : handPipe e q r side w0 = some w') : (w'.leg e true).rawBasis = 0 := by
  unfold handPipe at h
  obtain ⟨w1, h1, h⟩ := kc_some h
  obtain ⟨w2, h2, h⟩ := kc_some h
  obtain ⟨w3, h3, h⟩ := kc_some h
  obtain ⟨w4, h4, h⟩ := kc_some h
  obtain ⟨w5, h5, h⟩ := kc_some h
  obtain ⟨w6, h6, h7⟩ := kc_some h
  have hs : shape e w2 = shape e w0 := by rw [settleLeg_shape _ _ _ _ h2, settleLeg_shape _ _ _ _ h1]
  simp only [shape, Prod.mk.injEq] at hs
  have hr2 : (w2.leg e true).rawBasis = r := by rw [hs.2.1.2, hr]
  have hr3 : (w3.leg e true).rawBasis = 0 := by rw [debitLeg_raw _ _ _ _ _ h3, hr2, Nat.sub_self]
  have hr4 : (w4.leg e true).rawBasis = 0 := by rw [show true = !false from rfl, chargeFee_other _ _ _ _ _ h4]; exact hr3
  have hr5 : (w5.leg e true).rawBasis = 0 := by rw [show true = !false from rfl, creditLeg_other _ _ _ _ _ _ h5]; exact hr4
  have hr6 : (w6.leg e true).rawBasis = 0 := by rw [requireIm_eq _ _ _ _ h6]; exact hr5
  rw [freeLeg_raw _ _ _ _ h7, hr6]

/-- THE SOLO EXIT (long holder, Core side): if Core's mode 4 returns at all, the holder is flat. -/
theorem long_exit_flat (e : Env) (w w' : World) (px : Nat) (aw b1 b2 : Bool) (hj : e.j < 8)
    (hbook : (w.leg e true).side ≠ 2) (hcap : 0 < legCloseCap (w.mkts e.j) (w.leg e false) 1)
    (hle : (w.leg e false).rawBasis ≤ (w.mkts e.j).rawBasisLong)
    (hst : ((w.mkts e.j).status = 0 ∧ oracleFresh (w.mkts e.j) e.cur) ∨ (w.mkts e.j).status = 1)
    (hpx : px = (w.mkts e.j).markPrice)
    (h : pureTradeNettedCore e (legCloseCap (w.mkts e.j) (w.leg e false) 1) px aw w = some (w', b1, b2)) :
    (w'.leg e false).rawBasis = 0 := by
  rw [netted_long_exit e w px aw hj hbook hcap hle hst hpx] at h
  cases hp : handPipe e (legCloseCap (w.mkts e.j) (w.leg e false) 1) (w.leg e false).rawBasis 1 (swapW w) with
  | none => rw [hp] at h; cases h
  | some w2 =>
    rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    have := handPipe_flat e _ _ 1 (swapW w) w2 (by simp) hp
    simpa using this

/-- THE SOLO EXIT (short holder, Core side). -/
theorem short_exit_flat (e : Env) (w w' : World) (px : Nat) (aw b1 b2 : Bool) (hj : e.j < 8)
    (hbook : (w.leg e false).side ≠ 1) (hcap : 0 < legCloseCap (w.mkts e.j) (w.leg e true) 2)
    (hle : (w.leg e true).rawBasis ≤ (w.mkts e.j).rawBasisShort)
    (hst : ((w.mkts e.j).status = 0 ∧ oracleFresh (w.mkts e.j) e.cur) ∨ (w.mkts e.j).status = 1)
    (hpx : px = (w.mkts e.j).markPrice)
    (h : pureTradeNettedCore e (legCloseCap (w.mkts e.j) (w.leg e true) 2) px aw w = some (w', b1, b2)) :
    (w'.leg e true).rawBasis = 0 := by
  rw [netted_short_exit e w px aw hj hbook hcap hle hst hpx] at h
  cases hp : handPipe e (legCloseCap (w.mkts e.j) (w.leg e true) 2) (w.leg e true).rawBasis 2 w with
  | none => rw [hp] at h; cases h
  | some w2 =>
    rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    exact handPipe_flat e _ _ 2 w w2 rfl hp

/-! ### v7 (1): a book never ends on the other side

`Pres e b s f`: the step `f` never moves party `b`'s leg onto side `s` (from any other side). In Op 11 mode 4 the BUYER (party
`true`) never ends short and the SELLER (party `false`) never ends long (`buyer_never_short`, `seller_never_long`); a mode-4
order within both parties' close caps is a pure mode 1 that only debits (`exact_close_sides`). The RC uses LP_L as the
buyer of every non-exact fill and as the seller only of exact ones (the opposite-book route `useOpp` and `Net`), and the
mirror for LP_S, so LP_L stays long or flat and LP_S short or flat. -/

def Pres (e : Env) (b : Bool) (s : Nat) (f : St) : Prop :=
  ∀ w w', f w = some w' → (w.leg e b).side ≠ s → (w'.leg e b).side ≠ s

theorem pres_kc {e b s} {f g : St} (hf : Pres e b s f) (hg : Pres e b s g) : Pres e b s (f ⟫ g) := by
  intro w w' h hs
  obtain ⟨w1, h1, h2⟩ := kc_some h
  exact hg _ _ h2 (hf _ _ h1 hs)

theorem pres_withVal {α : Type} {e b s} (v : World → Option α) {g : α → St} (hg : ∀ a, Pres e b s (g a)) :
    Pres e b s (withVal v g) := by
  intro w w' h hs
  unfold withVal at h
  cases hv : v w with
  | none => rw [hv] at h; cases h
  | some a => rw [hv] at h; exact hg a _ _ h hs

theorem pres_guardW {e b s} (c : World → Prop) [∀ w, Decidable (c w)] {f : St} (hf : Pres e b s f) :
    Pres e b s (guardW c f) := by
  intro w w' h hs
  unfold guardW at h
  split at h
  · exact hf _ _ h hs
  · cases h

theorem pres_viaSwap {e b s} {f : St} (hf : Pres e (!b) s f) : Pres e b s (viaSwap f) := by
  intro w w' h hs
  unfold viaSwap at h
  cases hw : f (swapW w) with
  | none => rw [hw] at h; cases h
  | some w2 =>
    rw [hw] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    have := hf _ _ hw (by cases b <;> simpa using hs)
    cases b <;> simpa using this

theorem pres_id {e b s} {f : St} (hf : ∀ w w', f w = some w' → w'.leg e b = w.leg e b) : Pres e b s f := by
  intro w w' h hs; rw [hf _ _ h]; exact hs

theorem pres_shape {e b s} {f : St} (hf : ∀ w w', f w = some w' → shape e w' = shape e w) : Pres e b s f := by
  intro w w' h hs
  have := hf _ _ h
  simp only [shape, Prod.mk.injEq] at this
  obtain ⟨_, ⟨h1, _⟩, ⟨h2, _⟩⟩ := this
  cases b
  · rw [h2]; exact hs
  · rw [h1]; exact hs

theorem pres_settleLeg (e : Env) (b b' : Bool) (s : Nat) : Pres e b s (settleLeg e b') :=
  pres_shape (fun _ _ h => settleLeg_shape _ _ _ _ h)

theorem pres_syncLeg (e : Env) (b b' : Bool) (s : Nat) : Pres e b s (syncLeg e b') :=
  pres_shape (fun _ _ h => syncLeg_shape _ _ _ _ h)

theorem pres_debitLeg (e : Env) (b b' : Bool) (s x : Nat) (hs0 : s ≠ 0) : Pres e b s (debitLeg e b' x) := by
  intro w w' h hs
  unfold debitLeg at h
  dsimp only at h
  split at h
  · have := pres_syncLeg e b b' s _ _ h
    apply this
    rw [leg_put]
    split
    · rename_i hb; subst hb; dsimp only; split
      · intro h0; exact hs0 h0.symm
      · exact hs
    · exact hs
  · cases h

theorem pres_creditLeg (e : Env) (b b' : Bool) (s side x : Nat) (hsd : b' = b → side ≠ s) :
    Pres e b s (creditLeg e b' side x) := by
  intro w w' h hs
  unfold creditLeg at h
  dsimp only at h
  split at h
  · apply pres_syncLeg e b b' s _ _ h
    rw [leg_put]
    split
    · rename_i hb; subst hb
      dsimp only; split
      · exact hsd rfl
      · rename_i hl hl0; rcases hl with hl | hl
        · exact absurd hl hl0
        · rw [hl]; exact hsd rfl
    · exact hs
  · cases h

theorem pres_chargeFee (e : Env) (b b' : Bool) (s q : Nat) : Pres e b s (chargeFee e b' q) := by
  apply pres_id
  intro w w' h
  unfold chargeFee at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h; rw [leg_setDex, leg_setMkt, leg_put]; split <;> simp_all) | cases h

theorem pres_xferCap (e : Env) (b : Bool) (s : Nat) (payer : Bool) (sp : Nat) : Pres e b s (xferCap payer sp) := by
  apply pres_id
  intro w w' h
  unfold xferCap at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; cases b <;> cases payer <;> rfl
    · cases h

theorem applySpread_cases (e : Env) (a clamp : Bool) (q px : Nat) (w w' : World) (h : applySpread e a clamp q px w = some w') :
    w' = w ∨ ∃ p sp, xferCap p sp w = some w' := by
  unfold applySpread at h
  simp only [] at h
  by_cases h0 : px = 0 ∨ px = (w.mkts e.j).markPrice
  · simp only [h0, ite_true] at h; cases h; exact Or.inl rfl
  · simp only [h0, ite_false] at h
    by_cases hc : clamp = true ∧ ¬((if (w.mkts e.j).markPrice < px then px - (w.mkts e.j).markPrice else (w.mkts e.j).markPrice - px) ≤ (w.mkts e.j).markPrice * ((w.mkts e.j).imBps - (w.mkts e.j).mmBps) / BPS)
    · simp only [hc] at h; cases h
    · simp only [hc, ite_false] at h; exact Or.inr ⟨_, _, h⟩

theorem pres_applySpread (e : Env) (b : Bool) (s : Nat) (a clamp : Bool) (q px : Nat) : Pres e b s (applySpread e a clamp q px) := by
  intro w w' h hs
  rcases applySpread_cases e a clamp q px w w' h with rfl | ⟨p, sp, hx⟩
  · exact hs
  · exact pres_xferCap e b s p sp _ _ hx hs

theorem pres_requireIm (e : Env) (b b' : Bool) (s : Nat) : Pres e b s (requireIm e b') :=
  pres_id (fun _ _ h => by rw [requireIm_eq _ _ _ _ h])

theorem pres_imAfterClose (e : Env) (b : Bool) (s px : Nat) : Pres e b s (imAfterClose e px) := by
  apply pres_id
  intro w w' h
  unfold imAfterClose at h
  dsimp only at h
  split at h
  · split at h <;> rw [requireIm_eq _ _ _ _ h]
  · cases h; rfl

theorem pres_sellerCheck (e : Env) (b : Bool) (s mode px : Nat) : Pres e b s (sellerCheck e mode px) := by
  apply pres_id
  intro w w' h
  unfold sellerCheck at h
  dsimp only at h
  split at h
  · rw [requireIm_eq _ _ _ _ h]
  · cases h; rfl

theorem pres_freeLeg (e : Env) (b b' : Bool) (s : Nat) (hs0 : s ≠ 0) : Pres e b s (freeLeg e b') := by
  intro w w' h hs
  unfold freeLeg at h
  dsimp only at h
  split at h
  · cases h; rw [leg_put]; split
    · exact fun h0 => hs0 h0.symm
    · exact hs
  · cases h; exact hs

theorem pres_setMktStep (e : Env) (b : Bool) (s : Nat) (f : St)
    (hf : ∀ w w', f w = some w' → ∃ m, w' = w.setMkt e m) : Pres e b s f := by
  apply pres_id
  intro w w' h
  obtain ⟨m, rfl⟩ := hf _ _ h
  exact leg_setMkt _ _ _ _

theorem pres_openMkt (e : Env) (b : Bool) (s q aL aS : Nat) : Pres e b s (openMkt e q aL aS) := by
  apply pres_setMktStep
  intro w w' h
  unfold openMkt at h
  dsimp only at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem pres_reduceMkt (e : Env) (b : Bool) (s q rL rS : Nat) : Pres e b s (reduceMkt e q rL rS) := by
  apply pres_setMktStep
  intro w w' h
  unfold reduceMkt at h
  dsimp only at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem pres_tcOpen (e : Env) (b : Bool) (s q px : Nat) (h1 : b = true → 1 ≠ s) (h2 : b = false → 2 ≠ s) :
    Pres e b s (tcOpen e q px) := by
  unfold tcOpen tcOpenBody
  apply pres_guardW
  refine pres_kc (pres_settleLeg _ _ _ _) (pres_kc (pres_settleLeg _ _ _ _) (pres_kc (pres_applySpread _ _ _ _ _ _ _) ?_))
  apply pres_withVal
  intro r
  refine pres_kc (pres_openMkt _ _ _ _ _ _) (pres_kc (pres_chargeFee _ _ _ _ _) (pres_kc (pres_chargeFee _ _ _ _ _)
    (pres_kc (pres_creditLeg _ _ _ _ _ _ ?_) (pres_kc (pres_creditLeg _ _ _ _ _ _ ?_)
    (pres_kc (pres_requireIm _ _ _ _) (pres_requireIm _ _ _ _))))))
  · intro hb; exact h1 hb.symm
  · intro hb; exact h2 hb.symm

theorem pres_tcClose (e : Env) (b : Bool) (s q px : Nat) (aw : Bool) (hs0 : s ≠ 0) : Pres e b s (tcClose e q px aw) := by
  unfold tcClose tcCloseBody
  apply pres_guardW
  refine pres_kc (pres_settleLeg _ _ _ _) (pres_kc (pres_settleLeg _ _ _ _) ?_)
  apply pres_withVal
  intro r
  exact pres_kc (pres_reduceMkt _ _ _ _ _ _) (pres_kc (pres_debitLeg _ _ _ _ _ hs0) (pres_kc (pres_debitLeg _ _ _ _ _ hs0)
    (pres_kc (pres_applySpread _ _ _ _ _ _ _) (pres_kc (pres_imAfterClose _ _ _ _)
    (pres_kc (pres_freeLeg _ _ _ _ hs0) (pres_freeLeg _ _ _ _ hs0))))))

theorem pres_tcHand (e : Env) (b : Bool) (s mode q px : Nat) (hs0 : s ≠ 0)
    (hrecv : b = false → (if mode = 2 then 1 else 2) ≠ s) : Pres e b s (tcHand e mode q px) := by
  unfold tcHand tcHandBody
  apply pres_guardW
  refine pres_kc (pres_settleLeg _ _ _ _) (pres_kc (pres_settleLeg _ _ _ _) ?_)
  apply pres_withVal
  intro x
  apply pres_guardW
  exact pres_kc (pres_debitLeg _ _ _ _ _ hs0) (pres_kc (pres_applySpread _ _ _ _ _ _ _) (pres_kc (pres_chargeFee _ _ _ _ _)
    (pres_kc (pres_creditLeg _ _ _ _ _ _ (fun hb => hrecv hb.symm)) (pres_kc (pres_requireIm _ _ _ _)
    (pres_kc (pres_sellerCheck _ _ _ _ _) (pres_freeLeg _ _ _ _ hs0))))))

theorem pres_pureTradeCore (e : Env) (b : Bool) (s mode q px : Nat) (aw : Bool) (hs0 : s ≠ 0)
    (hopen : mode = 0 → (b = true → 1 ≠ s) ∧ (b = false → 2 ≠ s))
    (hhand : (mode = 2 ∨ mode = 3) → b = false → (if mode = 2 then 1 else 2) ≠ s) :
    Pres e b s (pureTradeCore e mode q px aw) := by
  intro w w' h hs
  unfold pureTradeCore at h
  split at h
  · cases h
  · split at h
    · rename_i h0; exact pres_tcOpen e b s q px (hopen h0).1 (hopen h0).2 _ _ h hs
    · split at h
      · exact pres_tcClose e b s q px aw hs0 _ _ h hs
      · split at h
        · rename_i hm; exact pres_tcHand e b s mode q px hs0 (hhand hm) _ _ h hs
        · cases h

/-- The hand-off stage of mode 4 for any plan `p`. -/
theorem hand_stage_pres (e : Env) (b : Bool) (s : Nat) (px : Nat) (aw : Bool) (p : Nat × Nat) (w1 w2 : World) (hs0 : s ≠ 0)
    (hrecv : b = true → 1 ≠ s)
    (hw : (if p.1 = 2 then viaSwap (pureTradeCore e 2 p.2 px aw) w1 else if p.1 = 3 then pureTradeCore e 3 p.2 px aw w1
           else some w1) = some w2)
    (hs : (w1.leg e b).side ≠ s) (hrecv3 : b = false → 2 ≠ s) : (w2.leg e b).side ≠ s := by
  split at hw
  · exact pres_viaSwap (pres_pureTradeCore e (!b) s 2 _ px aw hs0 (fun h => absurd h (by decide))
      (by intro _ hb; cases b <;> simp_all)) _ _ hw hs
  · split at hw
    · exact pres_pureTradeCore e b s 3 _ px aw hs0 (fun h => absurd h (by decide)) (by intro _ hb; simpa using hrecv3 hb) _ _ hw hs
    · cases hw; exact hs

/-- The netting stage of mode 4 (a mode 1 through the swap, or nothing). -/
theorem net_stage_pres (e : Env) (b : Bool) (s c px : Nat) (aw : Bool) (w w1 : World) (hs0 : s ≠ 0)
    (hw : (if 0 < c then viaSwap (pureTradeCore e 1 c px aw) w else some w) = some w1)
    (hs : (w.leg e b).side ≠ s) : (w1.leg e b).side ≠ s := by
  split at hw
  · exact pres_viaSwap (pres_pureTradeCore e (!b) s 1 _ px aw hs0 (fun h => absurd h (by decide)) (by intro h; rcases h with h | h <;> cases h)) _ _ hw hs
  · cases hw; exact hs

/-- The opening stage of mode 4 (party `true` opens long, party `false` short). -/
theorem open_stage_pres (e : Env) (b : Bool) (s r px : Nat) (aw : Bool) (w2 w' : World) (b1 b2 c1 c2 : Bool) (hs0 : s ≠ 0)
    (h1 : b = true → 1 ≠ s) (h2 : b = false → 2 ≠ s)
    (hw : (if 0 < r then (pureTradeCore e 0 r px aw w2).map (fun w3 => (w3, true, true)) else some (w2, c1, c2)) = some (w', b1, b2))
    (hs : (w2.leg e b).side ≠ s) : (w'.leg e b).side ≠ s := by
  split at hw
  · cases hw3 : pureTradeCore e 0 r px aw w2 with
    | none => rw [hw3] at hw; cases hw
    | some w3 =>
      rw [hw3] at hw; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, _, _⟩ := hw
      exact pres_pureTradeCore e b s 0 _ px aw hs0 (fun _ => ⟨h1, h2⟩) (by intro h; rcases h with h | h <;> cases h) _ _ hw3 hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, _, _⟩ := hw; exact hs

/-- Op 11 mode 4 never moves party `b` onto side `s` when neither a hand-off into `b` nor `b`'s open lands on `s`. -/
theorem netted_pres (e : Env) (b : Bool) (s q px : Nat) (aw : Bool) (w w' : World) (b1 b2 : Bool) (hs0 : s ≠ 0)
    (h1 : b = true → 1 ≠ s) (h2 : b = false → 2 ≠ s)
    (h : pureTradeNettedCore e q px aw w = some (w', b1, b2)) (hs : (w.leg e b).side ≠ s) : (w'.leg e b).side ≠ s := by
  unfold pureTradeNettedCore at h
  simp only [] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i w1 hw1
      have p1 := net_stage_pres e b s _ px aw w w1 hs0 hw1 hs
      split at h
      · cases h
      · rename_i w2 hw2
        have p2 := hand_stage_pres e b s px aw _ w1 w2 hs0 h1 hw2 p1 h2
        exact open_stage_pres e b s _ px aw w2 w' b1 b2 _ _ hs0 h1 h2 h p2

/-- Op 11 mode 4: the BUYER (party `true`) never ends short. -/
theorem buyer_never_short (e : Env) (q px : Nat) (aw : Bool) (w w' : World) (b1 b2 : Bool)
    (h : pureTradeNettedCore e q px aw w = some (w', b1, b2)) (hs : (w.leg e true).side ≠ 2) : (w'.leg e true).side ≠ 2 :=
  netted_pres e true 2 q px aw w w' b1 b2 (by decide) (fun _ => by decide) (fun h => by cases h) h hs

/-- Op 11 mode 4: the SELLER (party `false`) never ends long. -/
theorem seller_never_long (e : Env) (q px : Nat) (aw : Bool) (w w' : World) (b1 b2 : Bool)
    (h : pureTradeNettedCore e q px aw w = some (w', b1, b2)) (hs : (w.leg e false).side ≠ 1) : (w'.leg e false).side ≠ 1 :=
  netted_pres e false 1 q px aw w w' b1 b2 (by decide) (fun h => by cases h) (fun _ => by decide) h hs

/-- Op 11 mode 4 with `q` within the buyer's short close cap and the seller's long close cap is ONE mode 1 (nothing handed,
    nothing opened): every side only shrinks (to flat or unchanged). The RC sends such orders only: the opposite-book route
    (`useOpp`: `qty ≤ capT ∧ qty ≤ capOpp`) and `Net` (`q ≤ min capL capS`). -/
theorem exact_close_pres (e : Env) (b : Bool) (s q px : Nat) (aw : Bool) (w w' : World) (b1 b2 : Bool) (hs0 : s ≠ 0)
    (hq1 : q ≤ legCloseCap (w.mkts e.j) (w.leg e true) 2) (hq2 : q ≤ legCloseCap (w.mkts e.j) (w.leg e false) 1)
    (h : pureTradeNettedCore e q px aw w = some (w', b1, b2)) (hs : (w.leg e b).side ≠ s) : (w'.leg e b).side ≠ s := by
  unfold pureTradeNettedCore at h
  simp only [] at h
  have hc : min q (min (legCloseCap (w.mkts e.j) (w.leg e true) 2) (legCloseCap (w.mkts e.j) (w.leg e false) 1)) = q := by
    omega
  rw [hc, Nat.sub_self] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i w1 hw1
      have p1 := net_stage_pres e b s q px aw w w1 hs0 hw1 hs
      rw [ite_eq_right (Nat.lt_irrefl 0)] at h
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h
      simp only [Nat.sub_self, Nat.lt_irrefl, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, _⟩ := h; exact p1

/-! ## The solo-exit theorem: the RC's route decision composed with Core (decision PROD-010)

A holder's reduce-only close-all sends `qty = capT` (her close cap; the handler clamps a reduce-only order to `capT`). The
handler's runtime decision `useOpp` picks the opposite book only when the exact simulation of THAT Core call landed
(`simOk`); otherwise `bookIsLong` gives the book on her own side, and Core's Op 11 mode 4 on that input is exactly the
hand-off pipeline (no side / OI / maxOi / rounding / dust check left), after which she is flat. `capT` is the handler's
U64 close cap; `hT` states it equals Core's `legCloseCap` (the runtime kernel computes the same formula, K:246). -/

/-- ADL floor ⇒ no dust for RC legs: a leg of at least `RAW_MIN` = 1000 raw on a side whose raw total is at most
    1000·oi (Toly: `adl ≥ ADL_MIN` on ACTIVE, Verify/TypedAdlSafety.lean:49) has Core close cap ≥ 1. RC fills never leave a
    leg in (0, 1000) raw (`ExitV7.legMin_iff`, error 1034). -/
theorem cap_pos_of_raw_min (m : PureMarket) (l : PureLeg) (tgt : Nat) (hside : l.side = tgt) (hmin : 1000 ≤ l.rawBasis)
    (hraw : 0 < (if tgt = 1 then m.rawBasisLong else m.rawBasisShort))
    (hfloor : (if tgt = 1 then m.rawBasisLong else m.rawBasisShort) ≤ 1000 * (if tgt = 1 then m.oiLong else m.oiShort)) :
    0 < legCloseCap m l tgt := by
  generalize ho : (if tgt = 1 then m.oiLong else m.oiShort) = oi at hfloor
  generalize hr : (if tgt = 1 then m.rawBasisLong else m.rawBasisShort) = raw at hraw hfloor
  have hoi : 0 < oi := by
    cases Nat.eq_zero_or_pos oi with
    | inl h => subst h; omega
    | inr h => exact h
  have hdiv := Companions.RiskController.ExitV7.cap_ge_raw_div_1000 l.rawBasis oi raw hraw hfloor
  have h1 : 1 ≤ l.rawBasis / 1000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  unfold legCloseCap
  simp only [ho, hr]
  rw [ite_eq_right (by intro h; rcases h with h | h | h | h <;> omega)]
  split <;> omega

/-- The long-holder solo exit with the cap condition discharged from the RC's min leg and the ADL floor. -/
theorem solo_exit_long_raw_min (e : Env) (w : World) (px : Nat) (aw : Bool) (hj : e.j < 8)
    (hbook : (w.leg e true).side ≠ 2)
    (hside : (w.leg e false).side = 1) (hmin : 1000 ≤ (w.leg e false).rawBasis)
    (hfloor : (w.mkts e.j).rawBasisLong ≤ 1000 * (w.mkts e.j).oiLong)
    (hle : (w.leg e false).rawBasis ≤ (w.mkts e.j).rawBasisLong)
    (hst : ((w.mkts e.j).status = 0 ∧ oracleFresh (w.mkts e.j) e.cur) ∨ (w.mkts e.j).status = 1)
    (hpx : px = (w.mkts e.j).markPrice) :
    pureTradeNettedCore e (legCloseCap (w.mkts e.j) (w.leg e false) 1) px aw w =
      (handPipe e (legCloseCap (w.mkts e.j) (w.leg e false) 1) (w.leg e false).rawBasis 1 (swapW w)).map
        (fun w2 => (swapW w2, true, false)) :=
  netted_long_exit e w px aw hj hbook
    (cap_pos_of_raw_min _ _ 1 hside hmin (by simp only [ite_true]; omega) (by simpa using hfloor)) hle hst hpx

/-- The short-holder mirror of `solo_exit_long_raw_min`. -/
theorem solo_exit_short_raw_min (e : Env) (w : World) (px : Nat) (aw : Bool) (hj : e.j < 8)
    (hbook : (w.leg e false).side ≠ 1)
    (hside : (w.leg e true).side = 2) (hmin : 1000 ≤ (w.leg e true).rawBasis)
    (hfloor : (w.mkts e.j).rawBasisShort ≤ 1000 * (w.mkts e.j).oiShort)
    (hle : (w.leg e true).rawBasis ≤ (w.mkts e.j).rawBasisShort)
    (hst : ((w.mkts e.j).status = 0 ∧ oracleFresh (w.mkts e.j) e.cur) ∨ (w.mkts e.j).status = 1)
    (hpx : px = (w.mkts e.j).markPrice) :
    pureTradeNettedCore e (legCloseCap (w.mkts e.j) (w.leg e true) 2) px aw w =
      (handPipe e (legCloseCap (w.mkts e.j) (w.leg e true) 2) (w.leg e true).rawBasis 2 w).map
        (fun w2 => (w2, false, true)) :=
  netted_short_exit e w px aw hj hbook
    (cap_pos_of_raw_min _ _ 2 hside hmin (by simp only [show (2:Nat) ≠ 1 from by decide, ite_false]; omega)
      (by simpa using hfloor)) hle hst hpx

open Companions.RiskController (useOpp bookIsLong)

/-- Long holder (the taker sells; Core party `false` = holder, party `true` = the RC's buyer book). -/
theorem solo_exit_long (e : Env) (w : World) (px : Nat) (aw : Bool) (hj : e.j < 8)
    (hbook : (w.leg e true).side ≠ 2)
    (hcap : 0 < legCloseCap (w.mkts e.j) (w.leg e false) 1)
    (hle : (w.leg e false).rawBasis ≤ (w.mkts e.j).rawBasisLong)
    (hst : ((w.mkts e.j).status = 0 ∧ oracleFresh (w.mkts e.j) e.cur) ∨ (w.mkts e.j).status = 1)
    (hpx : px = (w.mkts e.j).markPrice)
    (simOk : Bool) (capT capOpp : UInt64) (hT : capT.toNat = legCloseCap (w.mkts e.j) (w.leg e false) 1) :
    (useOpp true simOk capT capT capOpp = true →
        simOk = true ∧ capT.toNat ≤ capOpp.toNat ∧ bookIsLong false true = false) ∧
    (useOpp true simOk capT capT capOpp = false →
        bookIsLong false false = true ∧
        pureTradeNettedCore e capT.toNat px aw w =
          (handPipe e capT.toNat (w.leg e false).rawBasis 1 (swapW w)).map (fun w2 => (swapW w2, true, false)) ∧
        ∀ w' b1 b2, pureTradeNettedCore e capT.toNat px aw w = some (w', b1, b2) → (w'.leg e false).rawBasis = 0) := by
  refine ⟨fun h => ?_, fun _ => ⟨rfl, ?_, ?_⟩⟩
  · have := Companions.RiskController.ExitV7.opp_only_sim true simOk capT capT capOpp h
    exact ⟨this.2.2.2, this.2.2.1, rfl⟩
  · rw [hT]; exact netted_long_exit e w px aw hj hbook hcap hle hst hpx
  · intro w' b1 b2 h; rw [hT] at h; exact long_exit_flat e w w' px aw b1 b2 hj hbook hcap hle hst hpx h

/-- Short holder (the taker buys; Core party `true` = holder, party `false` = the RC's seller book). -/
theorem solo_exit_short (e : Env) (w : World) (px : Nat) (aw : Bool) (hj : e.j < 8)
    (hbook : (w.leg e false).side ≠ 1)
    (hcap : 0 < legCloseCap (w.mkts e.j) (w.leg e true) 2)
    (hle : (w.leg e true).rawBasis ≤ (w.mkts e.j).rawBasisShort)
    (hst : ((w.mkts e.j).status = 0 ∧ oracleFresh (w.mkts e.j) e.cur) ∨ (w.mkts e.j).status = 1)
    (hpx : px = (w.mkts e.j).markPrice)
    (simOk : Bool) (capT capOpp : UInt64) (hT : capT.toNat = legCloseCap (w.mkts e.j) (w.leg e true) 2) :
    (useOpp true simOk capT capT capOpp = true →
        simOk = true ∧ capT.toNat ≤ capOpp.toNat ∧ bookIsLong true true = true) ∧
    (useOpp true simOk capT capT capOpp = false →
        bookIsLong true false = false ∧
        pureTradeNettedCore e capT.toNat px aw w =
          (handPipe e capT.toNat (w.leg e true).rawBasis 2 w).map (fun w2 => (w2, false, true)) ∧
        ∀ w' b1 b2, pureTradeNettedCore e capT.toNat px aw w = some (w', b1, b2) → (w'.leg e true).rawBasis = 0) := by
  refine ⟨fun h => ?_, fun _ => ⟨rfl, ?_, ?_⟩⟩
  · have := Companions.RiskController.ExitV7.opp_only_sim true simOk capT capT capOpp h
    exact ⟨this.2.2.2, this.2.2.1, rfl⟩
  · rw [hT]; exact netted_short_exit e w px aw hj hbook hcap hle hst hpx
  · intro w' b1 b2 h; rw [hT] at h; exact short_exit_flat e w w' px aw b1 b2 hj hbook hcap hle hst hpx h

end Companions.RiskControllerExit
