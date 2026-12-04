/-
  Percolator.Verify.T4Fronting
  **T4 (`fronting_bounded` — Insurance Fronting Guards, Cumulative Cap & Senior Repayment)**:
  Directly on compiled `Percolator.Program.creditMarketFromLoser`,
  `Percolator.Program.realizeFrontedPnl`, and `Percolator.Program.realizeWinnerPnl`
  using `LeanSVM.Verify` (`FieldSpan` `decide`, `WritesWithin`, `Specs`, `mulDiv64_ok_spec`):
    1. `creditMarketFromLoser_repays_fronted_first`:
       Every loser payment `capDeb` repays `MktOff.insFronted` strictly SENIOR to `MktOff.realizedPool`!
       Exact transitions: `repay = min(capDeb, insFronted)`, `insFronted' = insFronted - repay`,
       `ins' = ins + repay`, `realizedPool' = realizedPool + (capDeb - repay)`, and
       `ins' + insFronted' = ins + insFronted`.
    2. `realizeFrontedPnl_exact_transition`:
       `fromIns ≤ availIns`, `ins' + insFronted' = ins + insFronted` (`I_m + F_m` conserved!),
       `ins' = ins - fromIns`, `insFronted' = insFronted + fromIns`, and `fromIns = 0` whenever
       `availIns = 0`.
    3. `fronting_bounded` (Master T4 Theorem on `Program.realizeWinnerPnl`):
       `MktOff.insurance` decreases (`ins' < ins`) ONLY when ALL FIVE guards hold simultaneously:
         - `maxFrontBps > 0`,
         - `status == STATUS_ACTIVE`,
         - `adlLong == ADL_ONE ∧ adlShort == ADL_ONE`,
         - NOT inside a saturated outage catch-up ramp (`rampSlot == 0 ∨ curSlot < rampSlot ∨ curSlot - rampSlot > RAMP_FRONT_COOLDOWN`),
         - `deficitMode == 0 ∧ ¬(rPool ≥ totPnl ∧ totPnl > 0)`.
       AND whenever fronting occurs:
         - `ins' + insFronted' = ins + insFronted` (exact total insurance NAV conserved!),
         - `insFronted' ≤ ⌊(ins + insFronted) * maxFrontBps / BPS_DEN⌋` (exact cumulative fronting cap!).
    4. `zero_maxFrontBps_insurance_monotone`:
       When `maxFrontBps = 0` (mainnet deployment fact), `realizeWinnerPnl` NEVER decrements
       `MktOff.insurance` (`ins' = ins` unconditionally!).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions

namespace Percolator.Verify.T4

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify

/-! ### 1. Disjointness Helper for `(dData, mData, fData)` -/

structure FrontingLayout (d m f : Ptr) : Prop where
  dNW : d.toNat + DexOff.size.toNat < 2 ^ 64
  mNW : m.toNat + MktOff.size.toNat < 2 ^ 64
  fNW : f.toNat + PflOff.size.toNat < 2 ^ 64
  dm  : spansDisjoint d DexOff.size m MktOff.size
  df  : spansDisjoint d DexOff.size f PflOff.size
  mf  : spansDisjoint m MktOff.size f PflOff.size
  mHi : STACK_MEM_HI.toNat ≤ m.toNat

private theorem readU64_mkt_after_dex (hL : FrontingLayout d m f) (s : SvmState)
    (offD offM v : UInt64) (hoD : offD.toNat + 8 ≤ DexOff.size.toNat) (hoM : offM.toNat + 8 ≤ MktOff.size.toNat) :
    (s.writeU64 (d + offD) v).readU64 (m + offM) = s.readU64 (m + offM) := by
  have hdNW := hL.dNW; have hmNW := hL.mNW
  have h1 := u64_add_toNat_noWrap (a := d) (b := offD) (by omega)
  have h2 := u64_add_toNat_noWrap (a := m) (b := offM) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  apply readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
  unfold spansDisjoint; rcases hL.dm with hd | hd
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem readU64_mkt_after_pfl (hL : FrontingLayout d m f) (s : SvmState)
    (offF offM v : UInt64) (hoF : offF.toNat + 8 ≤ PflOff.size.toNat) (hoM : offM.toNat + 8 ≤ MktOff.size.toNat) :
    (s.writeU64 (f + offF) v).readU64 (m + offM) = s.readU64 (m + offM) := by
  have hfNW := hL.fNW; have hmNW := hL.mNW
  have h1 := u64_add_toNat_noWrap (a := f) (b := offF) (by omega)
  have h2 := u64_add_toNat_noWrap (a := m) (b := offM) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  apply readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
  unfold spansDisjoint; rcases hL.mf with hd | hd
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

private theorem readU64_mkt_field (hL : FrontingLayout d m f) (s : SvmState)
    (offR offW v : UInt64) (hd : FieldSpan.disjoint ⟨offR, 8⟩ ⟨offW, 8⟩ = true)
    (hoR : offR.toNat + 8 ≤ MktOff.size.toNat) (hoW : offW.toNat + 8 ≤ MktOff.size.toNat) :
    (s.writeU64 (m + offW) v).readU64 (m + offR) = s.readU64 (m + offR) := by
  have hmNW := hL.mNW
  exact readU64_writeU64_field_disj s m offR offW v hd (by omega) (by omega)

/-! ### 2. `creditMarketFromLoser`: Senior Repayment of `insFronted` -/

/-- **THEOREM (`creditMarketFromLoser_repays_fronted_first`)**:
    Directly on compiled `Program.creditMarketFromLoser`:
    Every loser payment `capDeb` repays `insFronted` to `insurance` strictly BEFORE crediting
    `realizedPool`:
      - `repay = min(capDeb, insFronted)`,
      - `insFronted' = insFronted - repay`,
      - `ins' = ins + repay`,
      - `realizedPool' = realizedPool + (capDeb - repay)`,
      - `ins' + insFronted' = ins + insFronted` (NAV conserved!). -/
theorem creditMarketFromLoser_repays_fronted_first
    {d m f capDeb : UInt64} {s s' : SvmState}
    (hL : FrontingLayout d m f)
    (hok : Program.creditMarketFromLoser d m capDeb s = .ok () s') :
    let ins0 := (s.readU64 (m + MktOff.insurance)).toNat
    let fr0  := (s.readU64 (m + MktOff.insFronted)).toNat
    let rp0  := (s.readU64 (m + MktOff.realizedPool)).toNat
    let repay := min capDeb.toNat fr0
    (s'.readU64 (m + MktOff.insFronted)).toNat = fr0 - repay ∧
    (s'.readU64 (m + MktOff.insurance)).toNat = ins0 + repay ∧
    (s'.readU64 (m + MktOff.realizedPool)).toNat = rp0 + (capDeb.toNat - repay) ∧
    (s'.readU64 (m + MktOff.insurance)).toNat + (s'.readU64 (m + MktOff.insFronted)).toNat = ins0 + fr0 := by
  unfold Program.creditMarketFromLoser at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨fronted, s1, h1, k1⟩
  rcases (loadU64_ok_iff _ _ _ _ _).mp h1 with ⟨hfr, hs1⟩; subst hfr; subst s1
  let repayU : UInt64 := if capDeb < s.readU64 (m + MktOff.insFronted) then capDeb else s.readU64 (m + MktOff.insFronted)
  have hRepNat : repayU.toNat = min capDeb.toNat (s.readU64 (m + MktOff.insFronted)).toNat := by
    dsimp only [repayU]; by_cases hlt : capDeb < s.readU64 (m + MktOff.insFronted)
    · have hltN := UInt64.lt_iff_toNat_lt.mp hlt; simp only [hlt, ↓reduceIte]; omega
    · have hgeN : (s.readU64 (m + MktOff.insFronted)).toNat ≤ capDeb.toNat :=
        UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hlt)
      simp only [hlt, ↓reduceIte]; omega
  have hTail : ∀ (s2 : SvmState),
      (s2.readU64 (m + MktOff.insFronted)).toNat = (s.readU64 (m + MktOff.insFronted)).toNat - repayU.toNat →
      (s2.readU64 (m + MktOff.insurance)).toNat = (s.readU64 (m + MktOff.insurance)).toNat + repayU.toNat →
      s2.readU64 (m + MktOff.realizedPool) = s.readU64 (m + MktOff.realizedPool) →
      (if (capDeb - repayU) > 0 then do
          Program.addU64At m MktOff.realizedPool (capDeb - repayU)
          Program.addU64At d DexOff.totalResidual (capDeb - repayU)
        else pure ()) s2 = .ok () s' →
      (s'.readU64 (m + MktOff.insFronted)).toNat = (s.readU64 (m + MktOff.insFronted)).toNat - min capDeb.toNat (s.readU64 (m + MktOff.insFronted)).toNat ∧
      (s'.readU64 (m + MktOff.insurance)).toNat = (s.readU64 (m + MktOff.insurance)).toNat + min capDeb.toNat (s.readU64 (m + MktOff.insFronted)).toNat ∧
      (s'.readU64 (m + MktOff.realizedPool)).toNat = (s.readU64 (m + MktOff.realizedPool)).toNat + (capDeb.toNat - min capDeb.toNat (s.readU64 (m + MktOff.insFronted)).toNat) ∧
      (s'.readU64 (m + MktOff.insurance)).toNat + (s'.readU64 (m + MktOff.insFronted)).toNat =
        (s.readU64 (m + MktOff.insurance)).toNat + (s.readU64 (m + MktOff.insFronted)).toNat := by
    intro s2 hF2 hI2 hR2 k2
    have hToRNat : (capDeb - repayU).toNat = capDeb.toNat - repayU.toNat :=
      u64_sub_toNat_noWrap (by omega)
    by_cases hRgt : capDeb - repayU > 0
    · simp only [hRgt, ↓reduceIte] at k2
      rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, b1, hb1, kb1⟩
      rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hb1 with ⟨hRpNo, rfl⟩
      rcases (prog_addU64At_ok_iff _ _ _ _ _).mp kb1 with ⟨_, rfl⟩
      let vR := s2.readU64 (m + MktOff.realizedPool) + (capDeb - repayU)
      have hF3 := readU64_mkt_field hL s2 MktOff.insFronted MktOff.realizedPool vR (by decide) (by decide) (by decide)
      have hI3 := readU64_mkt_field hL s2 MktOff.insurance MktOff.realizedPool vR (by decide) (by decide) (by decide)
      let s2' := s2.writeU64 (m + MktOff.realizedPool) vR
      let vD := s2'.readU64 (d + DexOff.totalResidual) + (capDeb - repayU)
      have hFD := readU64_mkt_after_dex hL s2' DexOff.totalResidual MktOff.insFronted vD (by decide) (by decide)
      have hID := readU64_mkt_after_dex hL s2' DexOff.totalResidual MktOff.insurance vD (by decide) (by decide)
      have hRD := readU64_mkt_after_dex hL s2' DexOff.totalResidual MktOff.realizedPool vD (by decide) (by decide)
      have hFfin : ((s2'.writeU64 (d + DexOff.totalResidual) vD).readU64 (m + MktOff.insFronted)).toNat = (s.readU64 (m + MktOff.insFronted)).toNat - repayU.toNat := by
        rw [hFD, hF3, hF2]
      have hIfin : ((s2'.writeU64 (d + DexOff.totalResidual) vD).readU64 (m + MktOff.insurance)).toNat = (s.readU64 (m + MktOff.insurance)).toNat + repayU.toNat := by
        rw [hID, hI3, hI2]
      have hRfin : ((s2'.writeU64 (d + DexOff.totalResidual) vD).readU64 (m + MktOff.realizedPool)).toNat = (s.readU64 (m + MktOff.realizedPool)).toNat + (capDeb.toNat - repayU.toNat) := by
        rw [hRD, SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hRpNo, hR2, hToRNat]
      rw [hRepNat] at hFfin hIfin hRfin
      exact ⟨hFfin, hIfin, hRfin, by rw [hIfin, hFfin]; omega⟩
    · simp only [hRgt, ↓reduceIte, pure_ok_iff] at k2
      rcases k2 with ⟨_, hs'⟩; subst hs'
      have h0 : (capDeb - repayU).toNat = 0 := by
        have h00 : (0 : UInt64).toNat = 0 := rfl
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hRgt); omega
      rw [← hRepNat]
      exact ⟨hF2, hI2, by rw [hR2]; omega, by omega⟩
  change (if repayU > 0 then do
            Program.subU64At m MktOff.insFronted repayU
            Program.addU64At m MktOff.insurance repayU
            Program.addU64At d DexOff.totalInsurance repayU
            if (capDeb - repayU) > 0 then do
              Program.addU64At m MktOff.realizedPool (capDeb - repayU)
              Program.addU64At d DexOff.totalResidual (capDeb - repayU)
            else pure ()
          else if (capDeb - repayU) > 0 then do
            Program.addU64At m MktOff.realizedPool (capDeb - repayU)
            Program.addU64At d DexOff.totalResidual (capDeb - repayU)
          else pure ()) s = .ok () s' at k1
  by_cases hgt : repayU > 0
  · simp only [hgt, ↓reduceIte] at k1
    rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, a1, ha1, ka1⟩
    rcases (prog_subU64At_ok_iff _ _ _ _ _).mp ha1 with ⟨hSubLe, rfl⟩
    rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩
    rcases (prog_addU64At_ok_iff _ _ _ _ _).mp ha2 with ⟨hAddNo, rfl⟩
    rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨_, a3, ha3, ka3⟩
    rcases (prog_addU64At_ok_iff _ _ _ _ _).mp ha3 with ⟨_, rfl⟩
    let vF1 := s.readU64 (m + MktOff.insFronted) - repayU
    let stA1 := s.writeU64 (m + MktOff.insFronted) vF1
    let vI2 := stA1.readU64 (m + MktOff.insurance) + repayU
    let stA2 := stA1.writeU64 (m + MktOff.insurance) vI2
    have hI1 := readU64_mkt_field hL s MktOff.insurance MktOff.insFronted vF1 (by decide) (by decide) (by decide)
    have hF2 := readU64_mkt_field hL stA1 MktOff.insFronted MktOff.insurance vI2 (by decide) (by decide) (by decide)
    have hR1 := readU64_mkt_field hL s MktOff.realizedPool MktOff.insFronted vF1 (by decide) (by decide) (by decide)
    have hR2 := readU64_mkt_field hL stA1 MktOff.realizedPool MktOff.insurance vI2 (by decide) (by decide) (by decide)
    exact hTail _
      (by rw [readU64_mkt_after_dex hL stA2 DexOff.totalInsurance MktOff.insFronted _ (by decide) (by decide),
              hF2, SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hSubLe])
      (by rw [readU64_mkt_after_dex hL stA2 DexOff.totalInsurance MktOff.insurance _ (by decide) (by decide),
              SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hAddNo, hI1])
      (by rw [readU64_mkt_after_dex hL stA2 DexOff.totalInsurance MktOff.realizedPool _ (by decide) (by decide), hR2, hR1])
      ka3
  · simp only [hgt, ↓reduceIte] at k1
    have h0 : repayU.toNat = 0 := by
      have h00 : (0 : UInt64).toNat = 0 := rfl
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hgt); omega
    exact hTail s (by omega) (by omega) rfl k1

/-! ### 3. `realizeFrontedPnl`: Exact Bounded Insurance Draw & NAV Conservation -/

/-- **THEOREM (`realizeFrontedPnl_exact_transition`)**:
    Directly on compiled `Program.realizeFrontedPnl`:
    1. `fromIns ≤ availIns`,
    2. `ins' = ins - fromIns` and `insFronted' = insFronted + fromIns`,
    3. `ins' + insFronted' = ins + insFronted` (exact NAV conserved!),
    4. When `availIns = 0`, `ins' = ins` and `insFronted' = insFronted`. -/
theorem realizeFrontedPnl_exact_transition
    {d m f posPnl rPool totPnl availIns ret : UInt64} {s s' : SvmState}
    (hL : FrontingLayout d m f)
    (hok : Program.realizeFrontedPnl d m f posPnl rPool totPnl availIns s = .ok ret s') :
    ∃ fromIns : Nat,
      fromIns ≤ availIns.toNat ∧
      fromIns ≤ (s.readU64 (m + MktOff.insurance)).toNat ∧
      (s'.readU64 (m + MktOff.insurance)).toNat = (s.readU64 (m + MktOff.insurance)).toNat - fromIns ∧
      (s'.readU64 (m + MktOff.insFronted)).toNat = (s.readU64 (m + MktOff.insFronted)).toNat + fromIns ∧
      (s'.readU64 (m + MktOff.insurance)).toNat + (s'.readU64 (m + MktOff.insFronted)).toNat =
        (s.readU64 (m + MktOff.insurance)).toNat + (s.readU64 (m + MktOff.insFronted)).toNat := by
  unfold Program.realizeFrontedPnl at hok
  rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨totAvail, s1, h1, k1⟩
  rcases (checkedAdd64_ok_iff _ _ _ _ _).mp h1 with ⟨hNoOv, hta, hTaNat, hs1⟩; subst hta; subst s1
  by_cases hCond : (decide (rPool + availIns ≥ totPnl) && decide (posPnl ≤ totPnl)) = true
  · simp only [hCond, ↓reduceIte] at k1
    rcases Bool.and_eq_true _ _ |>.mp hCond with ⟨hGeB, hLeB⟩
    have hGe : totPnl.toNat ≤ rPool.toNat + availIns.toNat := by
      have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeB); omega
    have hLe : posPnl.toNat ≤ totPnl.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLeB)
    let fromR : UInt64 := if posPnl < rPool then posPnl else rPool
    let fromInsU : UInt64 := posPnl - fromR
    have hFromRNat : fromR.toNat = min posPnl.toNat rPool.toNat := by
      dsimp only [fromR]; by_cases hlt : posPnl < rPool
      · have := UInt64.lt_iff_toNat_lt.mp hlt; simp only [hlt, ↓reduceIte]; omega
      · have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hlt); simp only [hlt, ↓reduceIte]; omega
    have hFromInsNat : fromInsU.toNat = posPnl.toNat - fromR.toNat :=
      u64_sub_toNat_noWrap (by omega)
    have hFromInsLeAvail : fromInsU.toNat ≤ availIns.toNat := by omega
    have hAfterFromIns : ∀ (s3 : SvmState),
        fromInsU.toNat ≤ (s.readU64 (m + MktOff.insurance)).toNat →
        (s3.readU64 (m + MktOff.insurance)).toNat = (s.readU64 (m + MktOff.insurance)).toNat - fromInsU.toNat →
        (s3.readU64 (m + MktOff.insFronted)).toNat = (s.readU64 (m + MktOff.insFronted)).toNat + fromInsU.toNat →
        (do Program.addU64At f PflOff.capital posPnl
            Program.addU64At d DexOff.totalCapital posPnl
            Program.subU64At m MktOff.totalPosPnl posPnl
            pure (0 : UInt64)) s3 = .ok ret s' →
        ∃ fromIns : Nat,
          fromIns ≤ availIns.toNat ∧
          fromIns ≤ (s.readU64 (m + MktOff.insurance)).toNat ∧
          (s'.readU64 (m + MktOff.insurance)).toNat = (s.readU64 (m + MktOff.insurance)).toNat - fromIns ∧
          (s'.readU64 (m + MktOff.insFronted)).toNat = (s.readU64 (m + MktOff.insFronted)).toNat + fromIns ∧
          (s'.readU64 (m + MktOff.insurance)).toNat + (s'.readU64 (m + MktOff.insFronted)).toNat =
            (s.readU64 (m + MktOff.insurance)).toNat + (s.readU64 (m + MktOff.insFronted)).toNat := by
      intro s3 hLeI hI3 hF3 k3
      rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨_, s4, h4, k4⟩
      rcases (prog_addU64At_ok_iff _ _ _ _ _).mp h4 with ⟨_, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨_, s5, h5, k5⟩
      rcases (prog_addU64At_ok_iff _ _ _ _ _).mp h5 with ⟨_, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s6, h6, k6⟩
      rcases (prog_subU64At_ok_iff _ _ _ _ _).mp h6 with ⟨_, rfl⟩
      rcases (pure_ok_iff _ _ _ _).mp k6 with ⟨_, hs'⟩; subst s'
      let vC := s3.readU64 (f + PflOff.capital) + posPnl
      let st4 := s3.writeU64 (f + PflOff.capital) vC
      let vTC := st4.readU64 (d + DexOff.totalCapital) + posPnl
      let st5 := st4.writeU64 (d + DexOff.totalCapital) vTC
      let vTP := st5.readU64 (m + MktOff.totalPosPnl) - posPnl
      let st6 := st5.writeU64 (m + MktOff.totalPosPnl) vTP
      have hPresM : ∀ off : UInt64, FieldSpan.disjoint ⟨off, 8⟩ ⟨MktOff.totalPosPnl, 8⟩ = true →
          off.toNat + 8 ≤ MktOff.size.toNat →
          st6.readU64 (m + off) = s3.readU64 (m + off) := fun off hd ho => by
        rw [readU64_mkt_field hL st5 off MktOff.totalPosPnl vTP hd ho (by decide),
            readU64_mkt_after_dex hL st4 DexOff.totalCapital off vTC (by decide) ho,
            readU64_mkt_after_pfl hL s3 PflOff.capital off vC (by decide) ho]
      have hIfin := hPresM MktOff.insurance (by decide) (by decide)
      have hFfin := hPresM MktOff.insFronted (by decide) (by decide)
      exact ⟨fromInsU.toNat, hFromInsLeAvail, hLeI, by rw [hIfin]; exact hI3, by rw [hFfin]; exact hF3,
        by rw [hIfin, hFfin]; omega⟩
    have hAfterFromR : ∀ (s2 : SvmState),
        s2.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) →
        s2.readU64 (m + MktOff.insFronted) = s.readU64 (m + MktOff.insFronted) →
        (if fromInsU > 0 then do
            Program.subU64At m MktOff.insurance fromInsU
            Program.subU64At d DexOff.totalInsurance fromInsU
            Program.addU64At m MktOff.insFronted fromInsU
            Program.addU64At f PflOff.capital posPnl
            Program.addU64At d DexOff.totalCapital posPnl
            Program.subU64At m MktOff.totalPosPnl posPnl
            pure (0 : UInt64)
          else do
            Program.addU64At f PflOff.capital posPnl
            Program.addU64At d DexOff.totalCapital posPnl
            Program.subU64At m MktOff.totalPosPnl posPnl
            pure (0 : UInt64)) s2 = .ok ret s' →
        ∃ fromIns : Nat,
          fromIns ≤ availIns.toNat ∧
          fromIns ≤ (s.readU64 (m + MktOff.insurance)).toNat ∧
          (s'.readU64 (m + MktOff.insurance)).toNat = (s.readU64 (m + MktOff.insurance)).toNat - fromIns ∧
          (s'.readU64 (m + MktOff.insFronted)).toNat = (s.readU64 (m + MktOff.insFronted)).toNat + fromIns ∧
          (s'.readU64 (m + MktOff.insurance)).toNat + (s'.readU64 (m + MktOff.insFronted)).toNat =
            (s.readU64 (m + MktOff.insurance)).toNat + (s.readU64 (m + MktOff.insFronted)).toNat := by
      intro s2 hI2 hF2 k2
      by_cases hfi : fromInsU > 0
      · simp only [hfi, ↓reduceIte] at k2
        rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨_, b1, hb1, kb1⟩
        rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hb1 with ⟨hSubI, rfl⟩
        rcases (bind_ok_iff _ _ _ _ _).mp kb1 with ⟨_, b2, hb2, kb2⟩
        rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hb2 with ⟨_, rfl⟩
        rcases (bind_ok_iff _ _ _ _ _).mp kb2 with ⟨_, b3, hb3, kb3⟩
        rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hb3 with ⟨hAddF, rfl⟩
        let vI1 := s2.readU64 (m + MktOff.insurance) - fromInsU
        let stB1 := s2.writeU64 (m + MktOff.insurance) vI1
        let vTI := stB1.readU64 (d + DexOff.totalInsurance) - fromInsU
        let stB2 := stB1.writeU64 (d + DexOff.totalInsurance) vTI
        let vF2 := stB2.readU64 (m + MktOff.insFronted) + fromInsU
        have hF1 := readU64_mkt_field hL s2 MktOff.insFronted MktOff.insurance vI1 (by decide) (by decide) (by decide)
        have hF2' := readU64_mkt_after_dex hL stB1 DexOff.totalInsurance MktOff.insFronted vTI (by decide) (by decide)
        have hI2' := readU64_mkt_after_dex hL stB1 DexOff.totalInsurance MktOff.insurance vTI (by decide) (by decide)
        have hI3 := readU64_mkt_field hL stB2 MktOff.insurance MktOff.insFronted vF2 (by decide) (by decide) (by decide)
        exact hAfterFromIns _ (by rw [← hI2]; exact hSubI)
          (by rw [hI3, hI2', SvmState.readU64_writeU64_same, u64_sub_toNat_noWrap hSubI, hI2])
          (by rw [SvmState.readU64_writeU64_same, u64_add_toNat_noWrap hAddF, hF2', hF1, hF2])
          kb3
      · simp only [hfi, ↓reduceIte] at k2
        have h0 : fromInsU.toNat = 0 := by
          have h00 : (0 : UInt64).toNat = 0 := rfl
          have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hfi); omega
        exact hAfterFromIns s2 (by omega) (by rw [hI2]; omega) (by rw [hF2]; omega) k2
    by_cases hfr : fromR > 0
    · simp only [fromR, fromInsU] at hfr hAfterFromR ⊢
      simp only [hfr, ↓reduceIte] at k1
      rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨_, a1, ha1, ka1⟩
      rcases (prog_subU64At_ok_iff _ _ _ _ _).mp ha1 with ⟨_, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩
      rcases (prog_subU64At_ok_iff _ _ _ _ _).mp ha2 with ⟨_, rfl⟩
      exact hAfterFromR _
        (by rw [readU64_mkt_after_dex hL _ DexOff.totalResidual MktOff.insurance _ (by decide) (by decide),
                readU64_mkt_field hL s MktOff.insurance MktOff.realizedPool _ (by decide) (by decide) (by decide)])
        (by rw [readU64_mkt_after_dex hL _ DexOff.totalResidual MktOff.insFronted _ (by decide) (by decide),
                readU64_mkt_field hL s MktOff.insFronted MktOff.realizedPool _ (by decide) (by decide) (by decide)])
        ka2
    · simp only [fromR, fromInsU] at hfr hAfterFromR ⊢
      simp only [hfr, ↓reduceIte] at k1
      exact hAfterFromR s rfl rfl k1
  · simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at k1
    rcases k1 with ⟨_, rfl⟩
    exact ⟨0, Nat.zero_le _, Nat.zero_le _, by omega, by omega, rfl⟩

/-! ### 4. Master T4 Theorem (`fronting_bounded` & `zero_maxFrontBps_insurance_monotone`) -/

/-- **THEOREM T4 (`fronting_bounded` — Insurance Fronting Guards & Cumulative Cap)**:
    Directly on compiled `Program.realizeWinnerPnl d m f posPnl curSlot forceH`:
    1. `MktOff.insurance` NEVER increases above `ins0` and ALWAYS conserves `ins' + insFronted' = ins0 + fr0`!
    2. `MktOff.insurance` decreases (`ins' < ins0`) ONLY when ALL fronting guards hold:
       - `maxFrontBps > 0`
       - `status == STATUS_ACTIVE`
       - `adlLong == ADL_ONE ∧ adlShort == ADL_ONE`
       - outside saturated ramp (`rampSlot == 0 ∨ curSlot < rampSlot ∨ curSlot - rampSlot > RAMP_FRONT_COOLDOWN`)
       - `deficitMode == 0`
       AND the new cumulative fronted balance obeys the exact BPS cap:
         `insFronted' ≤ ⌊(ins0 + fr0) * maxFrontBps / BPS_DEN⌋`! -/
theorem fronting_bounded
    {d m f posPnl curSlot ret : UInt64} {forceH : Bool} {s s' : SvmState}
    (hL : FrontingLayout d m f)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hok : Program.realizeWinnerPnl d m f posPnl curSlot forceH s = .ok ret s') :
    let ins0 := (s.readU64 (m + MktOff.insurance)).toNat
    let fr0  := (s.readU64 (m + MktOff.insFronted)).toNat
    let ins1 := (s'.readU64 (m + MktOff.insurance)).toNat
    let fr1  := (s'.readU64 (m + MktOff.insFronted)).toNat
    let mfb  := (s.readU16 (m + MktOff.maxFrontBps)).toNat
    let ramp := s.readU64 (m + MktOff.lastRampSlot)
    ins1 ≤ ins0 ∧
    ins1 + fr1 = ins0 + fr0 ∧
    (ins1 < ins0 →
      0 < mfb ∧
      s.readU8 (m + MktOff.status) = STATUS_ACTIVE ∧
      s.readU64 (m + MktOff.adlLong) = ADL_ONE ∧
      s.readU64 (m + MktOff.adlShort) = ADL_ONE ∧
      s.readU8 (m + MktOff.deficitMode) = 0 ∧
      (ramp = 0 ∨ curSlot < ramp ∨ curSlot - ramp > RAMP_FRONT_COOLDOWN) ∧
      fr1 ≤ ((ins0 + fr0) * mfb) / BPS_DEN.toNat) := by
  have hPay4 : ∀ (pay : UInt64) (a1 st2 : SvmState) (r : UInt64) (cont : SolanaM UInt64),
      a1.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) →
      a1.readU64 (m + MktOff.insFronted) = s.readU64 (m + MktOff.insFronted) →
      (∀ (stA stB : SvmState),
        stA.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) →
        stA.readU64 (m + MktOff.insFronted) = s.readU64 (m + MktOff.insFronted) →
        cont stA = .ok r stB →
        stB.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) ∧
        stB.readU64 (m + MktOff.insFronted) = s.readU64 (m + MktOff.insFronted)) →
      (if pay > 0 then do
          Program.subU64At m MktOff.realizedPool pay
          Program.subU64At d DexOff.totalResidual pay
          Program.addU64At f PflOff.capital pay
          Program.addU64At d DexOff.totalCapital pay
          cont
        else cont) a1 = .ok r st2 →
      st2.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) ∧
      st2.readU64 (m + MktOff.insFronted) = s.readU64 (m + MktOff.insFronted) := by
    intro pay a1 st2 r cont hIa hFa hCont hRun
    by_cases hgt : pay > 0
    · simp only [hgt, ↓reduceIte] at hRun
      rcases (bind_ok_iff _ _ _ _ _).mp hRun with ⟨_, c1, hc1, kc1⟩
      rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hc1 with ⟨_, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp kc1 with ⟨_, c2, hc2, kc2⟩
      rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hc2 with ⟨_, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp kc2 with ⟨_, c3, hc3, kc3⟩
      rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hc3 with ⟨_, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp kc3 with ⟨_, c4, hc4, kc4⟩
      rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hc4 with ⟨_, rfl⟩
      exact hCont _ st2
        (by rw [readU64_mkt_after_dex hL _ DexOff.totalCapital MktOff.insurance _ (by decide) (by decide),
                readU64_mkt_after_pfl hL _ PflOff.capital MktOff.insurance _ (by decide) (by decide),
                readU64_mkt_after_dex hL _ DexOff.totalResidual MktOff.insurance _ (by decide) (by decide),
                readU64_mkt_field hL a1 MktOff.insurance MktOff.realizedPool _ (by decide) (by decide) (by decide), hIa])
        (by rw [readU64_mkt_after_dex hL _ DexOff.totalCapital MktOff.insFronted _ (by decide) (by decide),
                readU64_mkt_after_pfl hL _ PflOff.capital MktOff.insFronted _ (by decide) (by decide),
                readU64_mkt_after_dex hL _ DexOff.totalResidual MktOff.insFronted _ (by decide) (by decide),
                readU64_mkt_field hL a1 MktOff.insFronted MktOff.realizedPool _ (by decide) (by decide) (by decide), hFa])
        kc4
    · simp only [hgt, ↓reduceIte] at hRun
      exact hCont a1 st2 hIa hFa hRun
  have hHaircutPres : ∀ (pp rp tp pay : UInt64) (a1 : SvmState),
      Program.haircutPayoutU64 pp rp tp s = .ok pay a1 →
      a1.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) ∧
      a1.readU64 (m + MktOff.insFronted) = s.readU64 (m + MktOff.insFronted) := by
    intro pp rp tp pay a1 ha1
    have hMem1 : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → a1.mem x = s.mem x := by
      unfold Program.haircutPayoutU64 at ha1
      by_cases hz : (tp == 0 || pp == 0 || rp == 0) = true
      · simp only [hz, ↓reduceIte, pure_ok_iff] at ha1; rcases ha1 with ⟨_, ha1eq⟩; subst a1; intro _ _; rfl
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at ha1
        have ⟨_, _, _, hMd⟩ := Math.mulDiv64_ok_spec pp (if rp < tp then rp else tp) tp pay s a1 (by omega) ha1
        intro x hx; exact hMd x (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSpHi hx)))
    have hRa1 : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        a1.readU64 (m + off) = s.readU64 (m + off) := fun off ho => by
      have ha := u64_add_toNat_noWrap (a := m) (b := off) (by have := hL.mNW; omega)
      exact readU64_eq_of_memEqRange (by have := hL.mNW; omega) (fun x hx => hMem1 x (by unfold inSpan at hx; have := hL.mHi; omega))
    exact ⟨hRa1 MktOff.insurance (by decide), hRa1 MktOff.insFronted (by decide)⟩
  have hUnchGoal : s'.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) →
      s'.readU64 (m + MktOff.insFronted) = s.readU64 (m + MktOff.insFronted) →
      (let ins0 := (s.readU64 (m + MktOff.insurance)).toNat
       let fr0  := (s.readU64 (m + MktOff.insFronted)).toNat
       let ins1 := (s'.readU64 (m + MktOff.insurance)).toNat
       let fr1  := (s'.readU64 (m + MktOff.insFronted)).toNat
       let mfb  := (s.readU16 (m + MktOff.maxFrontBps)).toNat
       let ramp := s.readU64 (m + MktOff.lastRampSlot)
       ins1 ≤ ins0 ∧
       ins1 + fr1 = ins0 + fr0 ∧
       (ins1 < ins0 →
         0 < mfb ∧
         s.readU8 (m + MktOff.status) = STATUS_ACTIVE ∧
         s.readU64 (m + MktOff.adlLong) = ADL_ONE ∧
         s.readU64 (m + MktOff.adlShort) = ADL_ONE ∧
         s.readU8 (m + MktOff.deficitMode) = 0 ∧
         (ramp = 0 ∨ curSlot < ramp ∨ curSlot - ramp > RAMP_FRONT_COOLDOWN) ∧
         fr1 ≤ ((ins0 + fr0) * mfb) / BPS_DEN.toNat)) := fun hI hF =>
    ⟨by rw [hI]; exact Nat.le_refl _, by rw [hI, hF], fun hlt => by rw [hI] at hlt; exact absurd hlt (Nat.lt_irrefl _)⟩
  unfold Program.realizeWinnerPnl at hok
  by_cases hp0 : (posPnl == 0) = true
  · simp only [hp0, ↓reduceIte, pure_ok_iff] at hok; rcases hok with ⟨_, hs'⟩; subst hs'; exact hUnchGoal rfl rfl
  · simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hok
    rcases (bind_ok_iff _ _ _ _ _).mp hok with ⟨rPool, s1, h1, k1⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h1 with ⟨hrp, hs1⟩; subst hrp; subst s1
    rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨totPnl, s2, h2, k2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp h2 with ⟨htp, hs2⟩; subst htp; subst s2
    rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨defMode, s3, h3, k3⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h3 with ⟨hdm, hs3⟩; subst hdm; subst s3
    by_cases hDef : (s.readU8 (m + MktOff.deficitMode) != 0 || (forceH && decide (s.readU64 (m + MktOff.realizedPool) < s.readU64 (m + MktOff.totalPosPnl)))) = true
    · simp only [hDef, ↓reduceIte] at k3
      have hAfterOpen : ∀ (b : Bool),
          (if b = true then pure posPnl else do
            let pay ← Program.haircutPayoutU64 posPnl (s.readU64 (m + MktOff.realizedPool)) (s.readU64 (m + MktOff.totalPosPnl))
            if pay > 0 then do
              Program.subU64At m MktOff.realizedPool pay
              Program.subU64At d DexOff.totalResidual pay
              Program.addU64At f PflOff.capital pay
              Program.addU64At d DexOff.totalCapital pay
            Program.subU64At m MktOff.totalPosPnl posPnl
            if (← loadU64 m MktOff.totalPosPnl) == 0 then storeU8 m MktOff.deficitMode 0
            return 0) s = .ok ret s' →
          s'.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) ∧
          s'.readU64 (m + MktOff.insFronted) = s.readU64 (m + MktOff.insFronted) := fun b hb => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb
          rcases (bind_ok_iff _ _ _ _ _).mp hb with ⟨pay, a1, ha1, ka1⟩
          have ⟨hI1, hF1⟩ := hHaircutPres posPnl _ _ pay a1 ha1
          exact hPay4 pay a1 s' ret _ hI1 hF1 (fun stA stB hIA hFA hCont => by
            rcases (bind_ok_iff _ _ _ _ _).mp hCont with ⟨_, a3, ha3, ka3⟩
            rcases (prog_subU64At_ok_iff _ _ _ _ _).mp ha3 with ⟨_, rfl⟩
            let stA1 := stA.writeU64 (m + MktOff.totalPosPnl) (stA.readU64 (m + MktOff.totalPosPnl) - posPnl)
            have hI3 : stA1.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) := by
              rw [readU64_mkt_field hL stA MktOff.insurance MktOff.totalPosPnl _ (by decide) (by decide) (by decide), hIA]
            have hF3 : stA1.readU64 (m + MktOff.insFronted) = s.readU64 (m + MktOff.insFronted) := by
              rw [readU64_mkt_field hL stA MktOff.insFronted MktOff.totalPosPnl _ (by decide) (by decide) (by decide), hFA]
            rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨remT, a4, ha4, ka4⟩
            rcases (loadU64_ok_iff _ _ _ _ _).mp ha4 with ⟨hrem, ha4eq⟩; subst hrem; subst a4
            by_cases h0 : (stA1.readU64 (m + MktOff.totalPosPnl) == 0) = true
            · simp only [stA1] at h0 ⊢
              simp only [h0, ↓reduceIte] at ka4
              rcases (bind_ok_iff _ _ _ _ _).mp ka4 with ⟨_, a5, ha5, ka5⟩
              rcases (storeU8_ok_iff _ _ _ _ _ _).mp ha5 with ⟨_, rfl⟩
              rcases (pure_ok_iff _ _ _ _).mp ka5 with ⟨_, rfl⟩
              have hmNW := hL.mNW
              have hbo1 : MktOff.insurance.toNat + 8 ≤ MktOff.size.toNat := by decide
              have hbo2 : MktOff.insFronted.toNat + 8 ≤ MktOff.size.toNat := by decide
              have hbo3 : MktOff.deficitMode.toNat + 1 ≤ MktOff.size.toNat := by decide
              exact ⟨by rw [readU64_writeU8_field_disj stA1 m MktOff.insurance MktOff.deficitMode 0 (by decide) (by omega) (by omega), hI3],
                     by rw [readU64_writeU8_field_disj stA1 m MktOff.insFronted MktOff.deficitMode 0 (by decide) (by omega) (by omega), hF3]⟩
            · simp only [stA1] at h0
              simp only [h0, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at ka4
              rcases ka4 with ⟨_, hstB⟩; subst hstB; exact ⟨hI3, hF3⟩) ka1
        · simp only [↓reduceIte, pure_ok_iff] at hb; rcases hb with ⟨_, hs'⟩; subst hs'; exact ⟨rfl, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨rL, a1, ha1, ka1⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha1 with ⟨hrl, ha1eq⟩; subst hrl; subst a1
      by_cases hrL : s.readU64 (m + MktOff.rawBasisLong) > 0
      · simp only [hrL, decide_true, Bool.true_or] at ka1
        have hEq := hAfterOpen true ka1; exact hUnchGoal hEq.1 hEq.2
      · simp only [hrL, decide_false, Bool.false_or] at ka1
        rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨rS, a2, ha2, ka2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨hrs, ha2eq⟩; subst hrs; subst a2
        have hEq := hAfterOpen (decide (s.readU64 (m + MktOff.rawBasisShort) > 0)) ka2
        exact hUnchGoal hEq.1 hEq.2
    · simp only [hDef, Bool.false_eq_true, ↓reduceIte] at k3
      have hDef0 : s.readU8 (m + MktOff.deficitMode) = 0 := by
        have hN : (s.readU8 (m + MktOff.deficitMode) != 0) = false := by
          cases hb : (s.readU8 (m + MktOff.deficitMode) != 0)
          · rfl
          · exfalso; apply hDef; simp [hb]
        exact Classical.byContradiction (fun hne => by have := bne_iff_ne.mpr hne; rw [hN] at this; cases this)
      by_cases hSol : (decide (s.readU64 (m + MktOff.realizedPool) ≥ s.readU64 (m + MktOff.totalPosPnl)) && decide (s.readU64 (m + MktOff.totalPosPnl) > 0)) = true
      · simp only [hSol, ↓reduceIte] at k3
        rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨pay, a1, ha1, ka1⟩
        have ⟨hI1, hF1⟩ := hHaircutPres posPnl _ _ pay a1 ha1
        have hEq := hPay4 pay a1 s' ret _ hI1 hF1 (fun stA stB hIA hFA hCont => by
          rcases (bind_ok_iff _ _ _ _ _).mp hCont with ⟨_, a3, ha3, ka3⟩
          rcases (prog_subU64At_ok_iff _ _ _ _ _).mp ha3 with ⟨_, rfl⟩
          rcases (pure_ok_iff _ _ _ _).mp ka3 with ⟨_, rfl⟩
          exact ⟨by rw [readU64_mkt_field hL stA MktOff.insurance MktOff.totalPosPnl _ (by decide) (by decide) (by decide), hIA],
                 by rw [readU64_mkt_field hL stA MktOff.insFronted MktOff.totalPosPnl _ (by decide) (by decide) (by decide), hFA]⟩) ka1
        exact hUnchGoal hEq.1 hEq.2
      · simp only [hSol, Bool.false_eq_true, ↓reduceIte] at k3
        rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨mfb, a1, ha1, ka1⟩; rcases (loadU16_ok_iff _ _ _ _ _).mp ha1 with ⟨hmfb, ha1eq⟩; subst hmfb; subst a1
        rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨rs, a2, ha2, ka2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨hrs, ha2eq⟩; subst hrs; subst a2
        by_cases hG1 : (decide (s.readU16 (m + MktOff.maxFrontBps) > 0) &&
            decide (s.readU64 (m + MktOff.totalPosPnl) > 0) &&
            (s.readU64 (m + MktOff.lastRampSlot) == 0 ||
             decide (curSlot < s.readU64 (m + MktOff.lastRampSlot)) ||
             decide (curSlot - s.readU64 (m + MktOff.lastRampSlot) > RAMP_FRONT_COOLDOWN))) = true
        · simp only [hG1, Bool.true_and] at ka2
          rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨st8, a3, ha3, ka3⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp ha3 with ⟨hst8, ha3eq⟩; subst hst8; subst a3
          by_cases hG2 : (s.readU8 (m + MktOff.status) == STATUS_ACTIVE) = true
          · simp only [hG2, Bool.true_and] at ka3
            rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨aL, a4, ha4, ka4⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha4 with ⟨hal, ha4eq⟩; subst hal; subst a4
            by_cases hG3 : (s.readU64 (m + MktOff.adlLong) == ADL_ONE) = true
            · simp only [hG3, Bool.true_and] at ka4
              rcases (bind_ok_iff _ _ _ _ _).mp ka4 with ⟨aS, a5, ha5, ka5⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha5 with ⟨has, ha5eq⟩; subst has; subst a5
              by_cases hG4 : (s.readU64 (m + MktOff.adlShort) == ADL_ONE) = true
              · simp only [hG4, ↓reduceIte] at ka5
                rcases (bind_ok_iff _ _ _ _ _).mp ka5 with ⟨ins, c1, hc1, kc1⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp hc1 with ⟨hins, hc1eq⟩; subst hins; subst c1
                rcases (bind_ok_iff _ _ _ _ _).mp kc1 with ⟨fr, c2, hc2, kc2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp hc2 with ⟨hfr, hc2eq⟩; subst hfr; subst c2
                rcases (bind_ok_iff _ _ _ _ _).mp kc2 with ⟨nav, c3, hc3, kc3⟩
                rcases (checkedAdd64_ok_iff _ _ _ _ _).mp hc3 with ⟨hNavNo, hnav, hNavNat, hc3eq⟩; subst hnav; subst c3
                have ⟨capIns, c4, hc4Spec, kc4⟩ :
                    ∃ (capIns : UInt64) (c4 : SvmState),
                      (capIns.toNat ≤ ((s.readU64 (m + MktOff.insurance)).toNat + (s.readU64 (m + MktOff.insFronted)).toNat) * (s.readU16 (m + MktOff.maxFrontBps)).toNat / BPS_DEN.toNat ∧
                       c4.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) ∧
                       c4.readU64 (m + MktOff.insFronted) = s.readU64 (m + MktOff.insFronted)) ∧
                      Program.realizeFrontedPnl d m f posPnl (s.readU64 (m + MktOff.realizedPool))
                        (s.readU64 (m + MktOff.totalPosPnl))
                        (if capIns > s.readU64 (m + MktOff.insFronted) then
                          if capIns - s.readU64 (m + MktOff.insFronted) < s.readU64 (m + MktOff.insurance) then
                            capIns - s.readU64 (m + MktOff.insFronted)
                          else s.readU64 (m + MktOff.insurance)
                        else 0) c4 = .ok ret s' := by
                  by_cases hFull : ((s.readU16 (m + MktOff.maxFrontBps)).toUInt64 == BPS_DEN) = true
                  · simp only [hFull, ↓reduceIte] at kc3
                    rcases (bind_ok_iff _ _ _ _ _).mp kc3 with ⟨capIns, c4, hc4, kc4⟩
                    rcases (pure_ok_iff _ _ _ _).mp hc4 with ⟨hcap, hc4eq⟩; subst hcap; subst c4
                    have hEqBps : (s.readU16 (m + MktOff.maxFrontBps)).toNat = BPS_DEN.toNat := by
                      have h1 := beq_iff_eq.mp hFull
                      have h2 : ((s.readU16 (m + MktOff.maxFrontBps)).toUInt64).toNat = (s.readU16 (m + MktOff.maxFrontBps)).toNat :=
                        UInt16.toNat_toUInt64 _
                      rw [← h2, h1]
                    refine ⟨_, s, ⟨?_, rfl, rfl⟩, kc4⟩
                    rw [hEqBps, Nat.mul_div_cancel _ (by decide)]; omega
                  · simp only [hFull, Bool.false_eq_true, ↓reduceIte] at kc3
                    rcases (bind_ok_iff _ _ _ _ _).mp kc3 with ⟨capIns, c4, hc4, kc4⟩
                    have ⟨_, hVal, _, hMd⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hc4
                    have hRc4 : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
                        c4.readU64 (m + off) = s.readU64 (m + off) := fun off ho => by
                      have ha := u64_add_toNat_noWrap (a := m) (b := off) (by have := hL.mNW; omega)
                      exact readU64_eq_of_memEqRange (by have := hL.mNW; omega)
                        (fun x hx => hMd x (Or.inr (UInt64.le_iff_toNat_le.mpr (by unfold inSpan at hx; have := hL.mHi; omega))))
                    have h16 : ((s.readU16 (m + MktOff.maxFrontBps)).toUInt64).toNat = (s.readU16 (m + MktOff.maxFrontBps)).toNat :=
                      UInt16.toNat_toUInt64 _
                    exact ⟨capIns, c4, ⟨by rw [hVal, hNavNat, h16]; exact Nat.le_refl _, hRc4 MktOff.insurance (by decide), hRc4 MktOff.insFronted (by decide)⟩, kc4⟩
                obtain ⟨fromIns, hFiLe, hFiLeI, hI1, hF1, hSum⟩ := realizeFrontedPnl_exact_transition hL kc4
                rw [hc4Spec.2.1] at hFiLeI hI1 hSum
                rw [hc4Spec.2.2] at hF1 hSum
                have hAvailLe : (if capIns > s.readU64 (m + MktOff.insFronted) then
                    (let remCap := capIns - s.readU64 (m + MktOff.insFronted); if remCap < s.readU64 (m + MktOff.insurance) then remCap else s.readU64 (m + MktOff.insurance))
                    else 0).toNat + (s.readU64 (m + MktOff.insFronted)).toNat ≤
                    if capIns > s.readU64 (m + MktOff.insFronted) then capIns.toNat else (s.readU64 (m + MktOff.insFronted)).toNat := by
                  by_cases hgt : capIns > s.readU64 (m + MktOff.insFronted)
                  · simp only [hgt, ↓reduceIte]
                    have hgtN := UInt64.lt_iff_toNat_lt.mp hgt
                    have hsub := u64_sub_toNat_noWrap (a := capIns) (b := s.readU64 (m + MktOff.insFronted)) (by omega)
                    by_cases hmin : capIns - s.readU64 (m + MktOff.insFronted) < s.readU64 (m + MktOff.insurance)
                    · simp only [hmin, ↓reduceIte]; omega
                    · simp only [hmin, ↓reduceIte]
                      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hmin); omega
                  · simp only [hgt, ↓reduceIte]; exact Nat.le_of_eq (Nat.zero_add _)
                rcases Bool.and_eq_true _ _ |>.mp hG1 with ⟨hG1a, hRampB⟩
                rcases Bool.and_eq_true _ _ |>.mp hG1a with ⟨hMfbB, _⟩
                have hMfbPos : 0 < (s.readU16 (m + MktOff.maxFrontBps)).toNat :=
                  UInt16.lt_iff_toNat_lt.mp (of_decide_eq_true hMfbB)
                have hRampProp : s.readU64 (m + MktOff.lastRampSlot) = 0 ∨
                    curSlot < s.readU64 (m + MktOff.lastRampSlot) ∨
                    curSlot - s.readU64 (m + MktOff.lastRampSlot) > RAMP_FRONT_COOLDOWN := by
                  rcases Bool.or_eq_true _ _ |>.mp hRampB with h12 | h3
                  · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
                    · exact Or.inl (beq_iff_eq.mp h1)
                    · exact Or.inr (Or.inl (of_decide_eq_true h2))
                  · exact Or.inr (Or.inr (of_decide_eq_true h3))
                refine ⟨by omega, hSum, fun hLt => ⟨hMfbPos, beq_iff_eq.mp hG2, beq_iff_eq.mp hG3,
                  beq_iff_eq.mp hG4, hDef0, hRampProp, ?_⟩⟩
                have hFiPos : 0 < fromIns := by omega
                by_cases hgt : capIns > s.readU64 (m + MktOff.insFronted)
                · simp only [hgt, ↓reduceIte] at hAvailLe hFiLe; omega
                · simp only [hgt, ↓reduceIte] at hFiLe; change fromIns ≤ 0 at hFiLe; omega
              · simp only [hG4, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at ka5; rcases ka5 with ⟨_, rfl⟩; exact hUnchGoal rfl rfl
            · simp only [hG3, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ka4; rcases ka4 with ⟨_, rfl⟩; exact hUnchGoal rfl rfl
          · simp only [hG2, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ka3; rcases ka3 with ⟨_, rfl⟩; exact hUnchGoal rfl rfl
        · simp only [hG1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ka2; rcases ka2 with ⟨_, rfl⟩; exact hUnchGoal rfl rfl

/-- **COROLLARY (`zero_maxFrontBps_insurance_monotone`)**:
    When `maxFrontBps = 0` (mainnet deployment fact), `realizeWinnerPnl` NEVER draws from
    `MktOff.insurance` (`ins' = ins` and `insFronted' = insFronted` unconditionally!). -/
theorem zero_maxFrontBps_insurance_monotone
    {d m f posPnl curSlot ret : UInt64} {forceH : Bool} {s s' : SvmState}
    (hL : FrontingLayout d m f)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hZero : s.readU16 (m + MktOff.maxFrontBps) = 0)
    (hok : Program.realizeWinnerPnl d m f posPnl curSlot forceH s = .ok ret s') :
    (s'.readU64 (m + MktOff.insurance)).toNat = (s.readU64 (m + MktOff.insurance)).toNat ∧
    (s'.readU64 (m + MktOff.insFronted)).toNat = (s.readU64 (m + MktOff.insFronted)).toNat := by
  have ⟨hLe, hSum, hImp⟩ := fronting_bounded hL hSpLo hSpHi hok
  have hEq : (s'.readU64 (m + MktOff.insurance)).toNat = (s.readU64 (m + MktOff.insurance)).toNat := by
    apply Classical.byContradiction
    intro hne
    have hPos := (hImp (by omega)).1
    rw [hZero] at hPos; exact absurd hPos (by decide)
  exact ⟨hEq, by omega⟩

/-! ### 4. Per-Share NAV Ratio Arithmetic & `DeploymentFacts` Fronting Cap Bound -/

/-- Transitivity of per-share NAV ratio `I₀ / S₀ ≤ I₁ / S₁ ≤ I₂ / S₂` when `S₁ > 0`. -/
theorem nav_ratio_trans {I₀ S₀ I₁ S₁ I₂ S₂ : Nat}
    (h01 : I₀ * S₁ ≤ I₁ * S₀) (h12 : I₁ * S₂ ≤ I₂ * S₁) (hS1 : 0 < S₁) :
    I₀ * S₂ ≤ I₂ * S₀ := by
  have hmul : (I₀ * S₂) * S₁ ≤ (I₂ * S₀) * S₁ := by
    calc (I₀ * S₂) * S₁
        = (I₀ * S₁) * S₂ := by rw [Nat.mul_right_comm]
      _ ≤ (I₁ * S₀) * S₂ := Nat.mul_le_mul_right S₂ h01
      _ = (I₁ * S₂) * S₀ := by rw [Nat.mul_right_comm]
      _ ≤ (I₂ * S₁) * S₀ := Nat.mul_le_mul_right S₀ h12
      _ = (I₂ * S₀) * S₁ := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right hmul hS1

/-- Positive initial insurance + positive final shares + non-decreasing NAV ratio ⇒ positive final insurance. -/
theorem nav_ratio_pos_ins {I₀ S₀ I₁ S₁ : Nat}
    (hI0 : 0 < I₀) (hS1 : 0 < S₁) (hNav : I₀ * S₁ ≤ I₁ * S₀) : 0 < I₁ := by
  have hPos : 0 < I₀ * S₁ := Nat.mul_pos hI0 hS1
  have h1 : 0 < I₁ * S₀ := Nat.lt_of_lt_of_le hPos hNav
  rcases Nat.eq_zero_or_pos I₁ with h0 | hp
  · simp [h0] at h1
  · exact hp

/-- Non-decreasing per-share NAV (`I₀ * S₁ ≤ I₁ * S₀`) implies exact floored on-chain redemption
    payout `⌊sh * I / S⌋` is non-decreasing for EVERY fixed share balance `sh`! -/
theorem nav_ratio_redemption_monotone {I₀ S₀ I₁ S₁ : Nat} (sh : Nat)
    (hS0 : 0 < S₀) (hS1 : 0 < S₁) (hNav : I₀ * S₁ ≤ I₁ * S₀) :
    (sh * I₀) / S₀ ≤ (sh * I₁) / S₁ :=
  nav_monotone_implies_redemption_monotone sh I₀ S₀ I₁ S₁ hS0 hS1 hNav

/-- **GENERAL `maxFrontBps > 0` T4 BOUND LINKED TO `DeploymentFacts` (`deployed_fronting_cap_bound`)**:
    Directly on compiled `Percolator.Program.realizeWinnerPnl`, linked to `df.maxFrontBpsBound`:
    Whenever a deployed market has `maxFrontBps ≤ df.maxFrontBpsBound`:
      1. If `df.maxFrontBpsBound = 0`, `insurance` NEVER decreases (`ins' = ins`),
      2. For general `df.maxFrontBpsBound ≥ 0`, whenever fronting occurs (`ins' < ins`),
         total insurance NAV `ins + insFronted` is conserved AND cumulative fronting obeys
         `insFronted' ≤ ⌊(ins + insFronted) * df.maxFrontBpsBound / BPS_DEN⌋`! -/
theorem deployed_fronting_cap_bound
    (df : DeploymentFacts)
    {d m f want curSlot : UInt64} {forceH : Bool} {s s' : SvmState} {paid : UInt64}
    (hL : FrontingLayout d m f)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMfbLe : (s.readU16 (m + MktOff.maxFrontBps)).toNat ≤ df.maxFrontBpsBound.toNat)
    (hok : Program.realizeWinnerPnl d m f want curSlot forceH s = .ok paid s') :
    let ins0 := (s.readU64 (m + MktOff.insurance)).toNat
    let ins1 := (s'.readU64 (m + MktOff.insurance)).toNat
    let fr0  := (s.readU64 (m + MktOff.insFronted)).toNat
    let fr1  := (s'.readU64 (m + MktOff.insFronted)).toNat
    (df.maxFrontBpsBound = 0 → ins1 = ins0) ∧
    (ins1 < ins0 →
      ins1 + fr1 = ins0 + fr0 ∧
      fr1 ≤ ((ins0 + fr0) * df.maxFrontBpsBound.toNat) / BPS_DEN.toNat) := by
  have hT4 := fronting_bounded hL hSpLo hSpHi hok
  refine ⟨fun hB0 => ?_, fun hLt => ?_⟩
  · have hMfb0 : s.readU16 (m + MktOff.maxFrontBps) = 0 := by
      have : (s.readU16 (m + MktOff.maxFrontBps)).toNat = 0 := by
        rw [hB0] at hMfbLe; exact Nat.eq_zero_of_le_zero hMfbLe
      cases h : s.readU16 (m + MktOff.maxFrontBps) with
      | ofBitVec bv => congr 1; exact BitVec.eq_of_toNat_eq (by simpa [h] using this)
    exact (zero_maxFrontBps_insurance_monotone hL hSpLo hSpHi hMfb0 hok).1
  · have hFr := hT4.2.2 hLt
    have hCap := hFr.2.2.2.2.2.2
    refine ⟨hT4.2.1, Nat.le_trans hCap ?_⟩
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hMfbLe)

end Percolator.Verify.T4
