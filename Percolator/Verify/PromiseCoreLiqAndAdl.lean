import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.AbstractCensorshipBounds
import Percolator.Verify.TypedAdlSafety
import LeanSVM.Verify.Hygiene

/-!
# Core promises: liquidation, ADL and the bad-debt waterfall

Each theorem says whether it is a compiled fact (about the Core handlers or kernels) or generic arithmetic.

1. **A portfolio with zero target-leg shortfall and portfolio-wide maintenance coverage**
   (`capital + Σ_k (lockedMm_k + creditedLegPnl_k) ≥ totalMm`) **is immune to liquidation**
   (compiled `handleLiquidate`, over the leg `findLegLoop` picks and all active sibling legs).
2. **The waterfall conserves value** (generic arithmetic, plus compiled firewall and buffer kernels).
3. **ADL is monotone and bounded** (arithmetic over the `TypedAdlSafety` model), with the dust-leg boundary.
4. **Reduce-only never increases risk** (generic arithmetic, plus the compiled close kernel).
-/

namespace Percolator.Verify.PromiseCoreLiqAndAdl

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open WireAuto.CpiBufAuto
open Percolator Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs (Frame Ctx bucketSum Cons5 MktPnlSolvent)
open Percolator.Verify.TypedAdlSafety (ceilDivN effQtyCeilNat marginReqN le_ceilDivN_mul ceilDivN_le_of_le_mul)

/-! ## 1. Healthy positions are immune to liquidation (compiled `handleLiquidate`) -/

/-- Equity of a leg: free capital, the leg's own locked margin, and its positive PnL. -/
def legEquity (h : PortfolioHeader) (l : Leg) : Nat := h.capital.toNat + l.lockedMm.toNat + l.posPnl.toNat

/-- The portfolio-level guard of `handleLiquidate`: an uncovered shortfall on the target leg, or
    portfolio equity (`sumPortfolioEqLoop`) below total maintenance margin (`sumPortfolioMmLoop`). -/
def LiqGuard (shortfall : UInt64) (pData fc slot : UInt64) (afterFresh : SvmState) (freeCap : UInt64) : Prop :=
  0 < shortfall.toNat ∨
    ∃ totMm portEq sEq,
      sumPortfolioMmLoop pData 0 0 afterFresh = .ok totMm afterFresh ∧
      sumPortfolioEqLoop pData fc slot 0 freeCap afterFresh = .ok portEq sEq ∧
      portEq < totMm

/-- Leg slot selected by `handleLiquidate`: `findLegLoop` on the market id (read at `parsed`) from `0`, `< MAX_LEGS`. -/
def Selected (mkt victim : AccountView) (parsed pre : SvmState) (i : UInt64) : Prop :=
  findLegLoop (AccountView.dataPtr victim) (parsed.readU64 (AccountView.dataPtr mkt + Market.marketIdOff)) 0 pre =
    .ok i pre ∧ i < MAX_LEGS

/-- **Compiled.** Every successful `handleLiquidate` settles the leg its own `findLegLoop` SELECTED (`Selected`)
    on its own victim account at its own clock sample, with the bankruptcy flag `mode == 0` read from its own
    instruction data, verifies freshness, and passes the portfolio-level guard (`LiqGuard`). -/
theorem compiled_liquidate_passes_guard {input : Ptr} {s post : SvmState}
    (h : handleLiquidate input s = .ok () post) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid trail : Ptr)
      (parsed pre settled afterFresh : SvmState) (i slot shortfall trailCnt : UInt64),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed ∧
      Percolator.Core.Kernels.getClockSlot parsed = .ok slot pre ∧ Selected mkt victim parsed pre i ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        i slot ((if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) == 0) pre = .ok shortfall settled ∧
      liqTrail (parsed.readU64 input) (if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) tokProg
        (liqArrState settled mkt) = .ok (trail, trailCnt) (liqArrState settled mkt) ∧
      checkAllLegsFreshLoop (AccountView.dataPtr victim) (settled.stackSp - 8 - 40) slot 0 false
        (liqFreshState settled mkt pid trail trailCnt) = .ok () afterFresh ∧
      LiqGuard shortfall (AccountView.dataPtr victim) (settled.stackSp - 8 - 40) slot afterFresh
        (PortfolioHeader.read settled (AccountView.dataPtr victim)).capital := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, trail, parsed, pre, settled, afterFresh,
    slot, i, shortfall, trailCnt, _, _, hParse, hClock, hFind, hLt, hSettle, hTrail, hFresh, _, hGuard, _⟩ :=
    handleLiquidate_spec h
  refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, trail, parsed, pre, settled, afterFresh,
    i, slot, shortfall, trailCnt, hParse, hClock, ⟨hFind, hLt⟩, hSettle, hTrail, hFresh, ?_⟩
  rcases hGuard with hSf | hPort
  · exact Or.inl (UInt64.lt_iff_toNat_lt.mp hSf)
  · exact Or.inr hPort

/-- The guard is violated whenever there is no shortfall and portfolio equity covers total maintenance margin. -/
theorem liqGuard_iff_not_healthy (shortfall : UInt64) (pData fc slot : UInt64)
    (afterFresh : SvmState) (freeCap : UInt64) :
    LiqGuard shortfall pData fc slot afterFresh freeCap ↔
      ¬ (shortfall.toNat = 0 ∧
        ∀ totMm portEq sEq,
          sumPortfolioMmLoop pData 0 0 afterFresh = .ok totMm afterFresh →
          sumPortfolioEqLoop pData fc slot 0 freeCap afterFresh = .ok portEq sEq →
          totMm ≤ portEq) := by
  unfold LiqGuard
  constructor
  · rintro (hPos | ⟨totMm, portEq, sEq, hMm, hEq, hLt⟩) ⟨hSf0, hGe⟩
    · omega
    · exact UInt64.not_le.mpr hLt (hGe totMm portEq sEq hMm hEq)
  · intro hNot
    by_cases hSf0 : shortfall.toNat = 0
    · right
      exact Classical.byContradiction fun hNo =>
        hNot ⟨hSf0, fun totMm portEq sEq hMm hEq =>
          UInt64.not_lt.mp fun hLt => hNo ⟨totMm, portEq, sEq, hMm, hEq, hLt⟩⟩
    · exact Or.inl (Nat.pos_of_ne_zero hSf0)

/-- **Promise (compiled).** Take the accounts this very input parses to, the clock it samples, the ONE leg slot
    `i` its `findLegLoop` selects and the bankruptcy flag its instruction data encodes. If settling that leg
    leaves no shortfall and portfolio equity (`sumPortfolioEqLoop`) covers total maintenance margin
    (`sumPortfolioMmLoop`), `handleLiquidate` fails. -/
theorem healthy_position_immune_to_liquidation {input : Ptr} {s : SvmState}
    (healthy : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid trail : Ptr) (parsed pre settled afterFresh : SvmState) (i slot shortfall trailCnt : UInt64),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed →
      Percolator.Core.Kernels.getClockSlot parsed = .ok slot pre → Selected mkt victim parsed pre i →
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        i slot ((if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) == 0) pre = .ok shortfall settled →
      liqTrail (parsed.readU64 input) (if slice.len > 1 then parsed.readU8 (slice.ptr + 1) else 0) tokProg
        (liqArrState settled mkt) = .ok (trail, trailCnt) (liqArrState settled mkt) →
      checkAllLegsFreshLoop (AccountView.dataPtr victim) (settled.stackSp - 8 - 40) slot 0 false
        (liqFreshState settled mkt pid trail trailCnt) = .ok () afterFresh →
      shortfall.toNat = 0 ∧
      ∀ totMm portEq sEq,
        sumPortfolioMmLoop (AccountView.dataPtr victim) 0 0 afterFresh = .ok totMm afterFresh →
        sumPortfolioEqLoop (AccountView.dataPtr victim) (settled.stackSp - 8 - 40) slot 0
          (PortfolioHeader.read settled (AccountView.dataPtr victim)).capital afterFresh = .ok portEq sEq →
        totMm ≤ portEq)
    (post : SvmState) : handleLiquidate input s ≠ .ok () post := by
  intro run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hParse, hClock, hSel, hSettle, hTrail,
    hFresh, hGuard⟩ := compiled_liquidate_passes_guard run
  exact (liqGuard_iff_not_healthy _ _ _ _ _ _).mp hGuard
    (healthy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hParse hClock hSel hSettle hTrail hFresh)

/-! ## 2. The bad-debt waterfall conserves value -/

/-- How a loss is split across the tiers. `haircut` is the residual socialized by ADL. -/
structure Split where
  fromEquity : Nat
  fromInsurance : Nat
  fromBuffer : Nat
  haircut : Nat

/-- Generic waterfall: portfolio equity, then the insurance pool, then the bankruptcy buffer.
    Whatever is left is the ADL haircut. -/
def waterfall (loss equity insurance buffer : Nat) : Split where
  fromEquity := min loss equity
  fromInsurance := min (loss - min loss equity) insurance
  fromBuffer := min (loss - min loss equity - min (loss - min loss equity) insurance) buffer
  haircut := loss - min loss equity - min (loss - min loss equity) insurance -
    min (loss - min loss equity - min (loss - min loss equity) insurance) buffer

/-- **Promise (generic arithmetic).** The tiers plus the haircut account for the whole loss, no
    tier pays more than it holds, total backing falls by exactly what was paid, a haircut only
    appears once every tier is exhausted, and winners' claims (never more than the losers' loss)
    stay fully backed by what was actually paid once the haircut is applied. -/
theorem liquidation_waterfall_conserves_value (loss equity insurance buffer gain : Nat) (hGain : gain ≤ loss) :
    let w := waterfall loss equity insurance buffer
    w.fromEquity + w.fromInsurance + w.fromBuffer + w.haircut = loss ∧
    w.fromEquity ≤ equity ∧ w.fromInsurance ≤ insurance ∧ w.fromBuffer ≤ buffer ∧
    (equity - w.fromEquity) + (insurance - w.fromInsurance) + (buffer - w.fromBuffer) + (loss - w.haircut) =
      equity + insurance + buffer ∧
    (0 < w.haircut → w.fromEquity = equity ∧ w.fromInsurance = insurance ∧ w.fromBuffer = buffer) ∧
    gain - w.haircut ≤ w.fromEquity + w.fromInsurance + w.fromBuffer := by
  simp only [waterfall]
  omega

/-- **Compiled (`settleFirewallLoss`).** The loss firewall keeps the DEX bucket sum, the vault identity and
    market PnL solvency, and lets a shortfall escape only in bankruptcy mode after the portfolio's free capital
    and the leg's own lock are both zero. Compiled equity tier: PnL burn, free capital, then the leg lock. -/
theorem compiled_firewall_exhausts_equity_first {d m p lp : Ptr} (f : Frame d m p lp) {posPnl loss : UInt64}
    {ab : Bool} {s s' : SvmState} {ret : UInt64 × UInt64}
    (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret s') :
    bucketSum (Dex.read s' d) = bucketSum (Dex.read s d) ∧ (Cons5 (Dex.read s d) → Cons5 (Dex.read s' d)) ∧
    (MktPnlSolvent (Market.read s m) → MktPnlSolvent (Market.read s' m)) ∧
    (ret.2 ≠ 0 → ab = true ∧ (PortfolioHeader.read s' p).capital = 0 ∧ (Leg.read s' lp).lockedMm = 0) := by
  obtain ⟨-, -, hab, -, D', M', H', L', c, -, -, -, -, -, -, hb, h5, hs, hz⟩ :=
    Specs.settleFirewallLoss_spec f posPnl loss ab s s' ret rfl rfl rfl rfl h
  rw [c.rd, c.rm, c.rh, c.rl]
  exact ⟨hb, h5, hs, fun hne => ⟨hab hne, hz hne⟩⟩

/-- **Compiled (`writeOffShortfall`).** The buffer tier pays `min shortfall buffer`, only in bankruptcy mode,
    with the DEX bucket sum unchanged. The compiled bankruptcy path draws nothing directly from the insurance
    pool (it only fronts winner PnL and is repaid by later loser credits), so that `waterfall` tier is zero. -/
theorem compiled_buffer_absorbs_shortfall {d m p lp : Ptr} (f : Frame d m p lp) {sf ret : UInt64} {ab : Bool}
    {s s' : SvmState} (h : writeOffShortfall d m sf ab s = .ok ret s') :
    ret = sf ∧ bucketSum (Dex.read s' d) = bucketSum (Dex.read s d) ∧ (sf ≠ 0 → ab = true) ∧
    (Market.read s' m).buffer = (Market.read s m).buffer - Specs.minU sf (Market.read s m).buffer := by
  obtain ⟨hr, hab, D', M', c, -, rfl, hb, -, -⟩ := Specs.writeOff_unified (p := p) (lp := lp) f sf ret ab
    ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩ h
  rw [c.rd, c.rm]
  exact ⟨hr, hb, hab, rfl⟩

/-! ## 3. ADL scale is monotone and bounded -/

private theorem ceil_mono {x y d : Nat} (hd : 0 < d) (h : x ≤ y) : ceilDivN x d ≤ ceilDivN y d :=
  ceilDivN_le_of_le_mul hd (Nat.le_trans h (le_ceilDivN_mul hd))

/-- Required margin is monotone in the effective quantity. -/
theorem marginReqN_mono {e' e : Nat} (p bps : Nat) (h : e' ≤ e) : marginReqN e' p bps ≤ marginReqN e p bps := by
  unfold marginReqN
  split
  · exact Nat.zero_le _
  · rw [ite_eq_right (by omega)]
    exact ceil_mono (by decide) (Nat.mul_le_mul_right _ (ceil_mono (by decide) (Nat.mul_le_mul_right _ h)))

/-- A leg's ADL-scaled effective quantity never exceeds its raw basis. -/
theorem eff_le_raw (rawB oi raw : Nat) (hoi : oi ≤ raw) : effQtyCeilNat rawB oi raw ≤ rawB := by
  unfold effQtyCeilNat
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · exact ceilDivN_le_of_le_mul (by omega) (Nat.mul_le_mul_left _ hoi)

/-- **Promise (arithmetic over the `TypedAdlSafety` model).** When ADL shrinks a side's open interest from `oi`
    to `oi'` with raw basis fixed, the scale `ADL_ONE * oi / raw` only moves down and never exceeds `ADL_ONE`.
    A bystander leg `rawB` on that side sees its effective quantity and required margin only shrink, never above
    its raw basis, and while the scale stays above `ADL_MIN` its raw basis is at most 1000 effective units. -/
theorem adl_scale_monotone_and_bounded (rawB oi oi' raw p bps : Nat) (hraw : 0 < raw) (hoi : oi ≤ raw)
    (hShrink : oi' ≤ oi) (hMin : ADL_MIN.toNat ≤ ADL_ONE.toNat * oi' / raw) :
    ADL_ONE.toNat * oi' / raw ≤ ADL_ONE.toNat * oi / raw ∧ ADL_ONE.toNat * oi / raw ≤ ADL_ONE.toNat ∧
    effQtyCeilNat rawB oi' raw ≤ effQtyCeilNat rawB oi raw ∧ effQtyCeilNat rawB oi raw ≤ rawB ∧
    rawB ≤ 1000 * effQtyCeilNat rawB oi' raw ∧
    marginReqN (effQtyCeilNat rawB oi' raw) p bps ≤ marginReqN (effQtyCeilNat rawB oi raw) p bps := by
  have hEff : effQtyCeilNat rawB oi' raw ≤ effQtyCeilNat rawB oi raw := by
    by_cases hFull : raw ≤ oi
    · rw [show effQtyCeilNat rawB oi raw = rawB by simp [effQtyCeilNat, hFull, Nat.ne_of_gt hraw]]
      exact eff_le_raw rawB oi' raw (Nat.le_trans hShrink hoi)
    · rw [show effQtyCeilNat rawB oi raw = ceilDivN (rawB * oi) raw by
          simp [effQtyCeilNat, hFull, Nat.ne_of_gt hraw],
        show effQtyCeilNat rawB oi' raw = ceilDivN (rawB * oi') raw by
          simp [effQtyCeilNat, show ¬ raw ≤ oi' by omega, Nat.ne_of_gt hraw]]
      exact ceil_mono hraw (Nat.mul_le_mul_left _ hShrink)
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_left _ hShrink),
    Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left ADL_ONE.toNat hoi),
    hEff, eff_le_raw rawB oi raw hoi,
    TypedAdlSafety.rawB_le_thousand_eff rawB oi' raw hraw
      (TypedAdlSafety.raw_le_thousand_oi_of_adl_min oi' raw hraw hMin),
    marginReqN_mono p bps hEff⟩

/-- **Dust-leg boundary (generic arithmetic).** After a partial ADL a small leg can have floor close cap zero
    (`rawB * oi < raw`) while its ceil effective quantity is still one unit. Dropping its raw basis without
    reducing open interest would raise `oi / raw` for every other leg, so on `STATUS_ACTIVE` it is never silently
    deleted. It is flattened by `handleClearDeadLeg` (dead side while active, or any leg at wind-down). -/
theorem dust_leg_keeps_exposure_and_deletion_inflates (rawB oi raw : Nat) (hLeg : 0 < rawB) (hOi : 0 < oi)
    (hDust : rawB * oi < raw) :
    rawB * oi / raw = 0 ∧ effQtyCeilNat rawB oi raw = 1 ∧
    ADL_ONE.toNat * oi / raw ≤ ADL_ONE.toNat * oi / (raw - rawB) := by
  have hPos : 0 < rawB * oi := Nat.mul_pos hLeg hOi
  have hLt : oi < raw := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left oi hLeg) hDust
  refine ⟨Nat.div_eq_of_lt hDust, ?_, Nat.div_le_div_left (Nat.sub_le _ _) (by
    have := Nat.le_mul_of_pos_right rawB hOi
    omega)⟩
  rw [show effQtyCeilNat rawB oi raw = (rawB * oi + raw - 1) / raw by
    simp [effQtyCeilNat, ceilDivN, show ¬ raw ≤ oi by omega, show raw ≠ 0 by omega]]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Concrete dust leg (one raw unit, side scaled to a third): cap zero, effective one, deletion strictly inflates. -/
theorem dust_leg_witness :
    1 * 1 / 3 = 0 ∧ effQtyCeilNat 1 1 3 = 1 ∧ ADL_ONE.toNat * 1 / 3 < ADL_ONE.toNat * 1 / (3 - 1) := by
  decide

/-! ## 4. Reduce-only never increases risk -/

/-- **Promise (generic arithmetic).** Closing `red` raw units of a leg (`red ≤ rLeg`), while the
    side's open interest does not grow, never increases the leg's raw size, its ADL-scaled
    effective size, or the margin required for it at any price and margin rate. -/
theorem reduce_only_never_increases_risk (rLeg rMkt oi oi' red p bps : Nat) (hRed : red ≤ rLeg)
    (hLeg : rLeg ≤ rMkt) (hRem : red < rMkt) (hOi : oi' ≤ oi) :
    rLeg - red ≤ rLeg ∧
    ceilDivN ((rLeg - red) * oi') (rMkt - red) ≤ ceilDivN (rLeg * oi) rMkt ∧
    marginReqN (ceilDivN ((rLeg - red) * oi') (rMkt - red)) p bps ≤ marginReqN (ceilDivN (rLeg * oi) rMkt) p bps := by
  have hSize : ceilDivN ((rLeg - red) * oi') (rMkt - red) ≤ ceilDivN (rLeg * oi) rMkt := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hRed
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hRem)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    have hM := le_ceilDivN_mul (x := (red + a) * oi) (d := red + c) (by omega)
    have h1 : a * oi' * c ≤ a * oi * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left a hOi)
    have h2 : a * oi' * red ≤ c * oi * red :=
      Nat.mul_le_mul_right red (Nat.mul_le_mul (by omega) hOi)
    have h3 := Nat.mul_le_mul_right c hM
    refine ceilDivN_le_of_le_mul (by omega) (Nat.le_of_mul_le_mul_right (c := red + c) ?_ (by omega))
    grind
  exact ⟨Nat.sub_le _ _, hSize, marginReqN_mono p bps hSize⟩

/-- **Compiled (`sideCapAndRedU64`).** The close kernel removes a positive raw amount within the leg and the side,
    so the leg's raw size strictly decreases, and the side's scale `oi / raw` is not lowered by the close. -/
theorem compiled_close_strictly_reduces_position {oi rMkt rLeg qty red : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : sideCapAndRedU64 oi rMkt rLeg qty s = .ok red s') :
    rLeg.toNat - red.toNat < rLeg.toNat ∧ red.toNat ≤ rMkt.toNat ∧ qty.toNat ≤ oi.toNat ∧
    oi.toNat * (rMkt.toNat - red.toNat) ≤ (oi.toNat - qty.toNat) * rMkt.toNat := by
  obtain ⟨hq, -, hpos, hle, hm, -⟩ := AbstractCensorshipBounds.sideCapAndRedU64_spec hSp h
  exact ⟨by omega, hm, hq, (AbstractCensorshipBounds.postAdl_close_preserves_adl_min hSp h).1⟩

end Percolator.Verify.PromiseCoreLiqAndAdl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreLiqAndAdl."
