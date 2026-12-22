/-
  Percolator.Verify.AbstractKernelSpecs
  Leg freshness against a market, `MktRel`, fronted / winner PnL realization and shortfall write-off.
  `InsRel` is the insurance-ledger relation of a market step (`insurance + insFronted` conserved outside `RESOLVED`,
  a net repayment or a fronting that ends within `maxFrontBps`). It is a field of `MktRel`, so every settlement
  kernel carries it: `creditMarketFromLoser` by `InsRel.repay`, `realizeWinnerPnl` by `InsRel.front` (its cap is
  `frontOk_avail`), the `ACTIVE` to `WINDDOWN` flip of `settleAndRefreshLeg` by `InsRel.setStatus`.
-/
import Percolator.Verify.AbstractKernelSpecsCtx
namespace Percolator.Core.Kernels.Specs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields)
def kSideOf (M : Market) (side : UInt8) : UInt64 := if side == SIDE_LONG then M.kLong else M.kShort
private theorem rd_ite (s : SvmState) (m a b : UInt64) (c : Bool) :
    s.readU64 (m + if c = true then a else b) = if c then s.readU64 (m + a) else s.readU64 (m + b) := by
  cases c
  all_goals rfl
theorem verifyLegFreshAgainstMkt_spec (pfl lp mkt progId cur : UInt64) (rl : Bool) (s s' : SvmState)
    (h : verifyLegFreshAgainstMkt pfl lp mkt progId cur rl s = .ok () s') :
    let M := Market.read s (AccountView.dataPtr mkt)
    let L := Leg.read s lp
    (L.bankruptMark = 0 ∧ L.entryK = kSideOf M L.side ∧ (M.lastOracleSlot ≠ cur ∨ L.postOracle = 1) ∧
      let oiSide := if L.side == SIDE_LONG then M.oiLong else M.oiShort
      let rawSide := if L.side == SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      ∃ s1 effRaw s2 expMm0, effQtyCeil L.rawBasis oiSide rawSide s = .ok effRaw s1 ∧
        computeMarginWithAdlFloor effRaw oiSide rawSide M.markPrice M.mmBps M.minMm s1 = .ok expMm0 s2 ∧
        (Leg.read s2 lp).cachedMm = (if L.rawBasis > 0 && expMm0 < M.minMm then M.minMm else expMm0) ∧
        (rl = true → ∃ s3 expIm0, computeMarginWithAdlFloor effRaw oiSide rawSide M.markPrice M.imBps M.minMm s2 =
            .ok expIm0 s3 ∧
          (Leg.read s3 lp).cachedIm = (if L.rawBasis > 0 && expIm0 < M.minMm then M.minMm else expIm0))) ∨
    (L.bankruptMark ≠ 0 ∧ rl = false ∧ kSideOf M L.side < L.entryK ∧ ∃ s1 loss,
      mulDiv64CeilSat L.rawBasis (L.entryK - kSideOf M L.side) (POS_SCALE * K_SCALE) s = .ok loss s1 ∧
      (Leg.read s1 lp).posPnl.toNat + (PortfolioHeader.read s1 pfl).capital.toNat +
        (Leg.read s1 lp).lockedMm.toNat < loss.toNat) := by
  intro M L
  unfold verifyLegFreshAgainstMkt at h
  svm_peel_branches h
  · simp only [rd_ite] at h hreq_3
    bdn eff sA hA
    bdn e0 sB hB
    svm_peel_body h
    refine Or.inl ⟨hreq_2, hreq_3, by simpa [bne_iff_ne] using hreq_4,
      sA, eff, sB, e0, hA, hB, by assumption, fun hrl => ?_⟩
    rw [ite_eq_left hrl] at h
    bdn i0 sC hC
    svm_symexec h
    exact ⟨sC, i0, hC, hreq_6.trans (by simp only [Bool.and_eq_true, decide_eq_true_eq, L, M])⟩
  · simp only [rd_ite] at h hreq_2
    bdn loss sL hL
    svm_symexec h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbranch
    refine Or.inr ⟨hbranch.1, by simpa using hbranch.2, hreq_2, _, loss, hL, ?_⟩
    exact toNat_add_eq hadd ▸ toNat_add_eq hadd_1 ▸ UInt64.lt_iff_toNat_lt.mp hreq_3
/-! ### 9. Winner realization, shortfall & `writeOffShortfall` -/
def MktPnlSolvent (M : Market) : Prop := M.totalPosPnl.toNat + M.insFronted.toNat ≤ M.realizedPool.toNat
/-- Fields preserved by settlement, including the identifiers used at transaction commit and the four oracle
    fields (`markPrice`, `lastOracleSlot`, `kLong`, `kShort`). -/
def settlementKeys (D : Dex) (M : Market) :=
  (D.magic, D.quoteMint, D.vaultPda, M.magic, M.dex, M.maxFrontBps, M.resolvedNum, M.resolvedDen, mktFrozenFields M,
    M.markPrice, M.lastOracleSlot, M.kLong, M.kShort)

theorem ld_le (a b : UInt64) : (minU a b).toNat ≤ b.toNat := by simp [minU_toNat, Nat.min_le_right]
/-- Insurance-ledger step of a market record: `RESOLVED` is neither entered nor left and the fronting cap rate and
    the insurance authority are kept. Outside `RESOLVED`, `insurance + insFronted` is conserved and the step is
    either a net repayment or leaves `insFronted` within the `maxFrontBps` share of the sum. Inside `RESOLVED`, a zero
    `insFronted` stays zero and `insurance` does not fall while an insurance authority is set. -/
structure InsRel (M M' : Market) : Prop where
  st : M'.status = STATUS_RESOLVED ↔ M.status = STATUS_RESOLVED
  keys : (M'.maxFrontBps, M'.insuranceAuth) = (M.maxFrontBps, M.insuranceAuth)
  live : M.status ≠ STATUS_RESOLVED →
    M'.insurance.toNat + M'.insFronted.toNat = M.insurance.toNat + M.insFronted.toNat ∧
    ((M.insurance.toNat ≤ M'.insurance.toNat ∧ M'.insFronted.toNat ≤ M.insFronted.toNat) ∨
      M'.insFronted.toNat * BPS_DEN.toNat ≤
        (M'.insurance.toNat + M'.insFronted.toNat) * M.maxFrontBps.toNat)
  res : M.status = STATUS_RESOLVED → (M.insFronted.toNat = 0 → M'.insFronted.toNat = 0) ∧
    (M.insuranceAuth ≠ Pubkey.zero → M.insurance.toNat ≤ M'.insurance.toNat)

/-- A step that keeps the five insurance-ledger fields. -/
theorem InsRel.ofEq {M M' : Market} (h : (M'.status, M'.insurance, M'.insFronted, M'.maxFrontBps, M'.insuranceAuth) =
    (M.status, M.insurance, M.insFronted, M.maxFrontBps, M.insuranceAuth)) : InsRel M M' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using h
  have i := congrArg UInt64.toNat e2
  have f := congrArg UInt64.toNat e3
  exact ⟨by rw [e1], by rw [e4, e5], fun _ => ⟨by rw [i, f], .inl ⟨Nat.le_of_eq i.symm, Nat.le_of_eq f⟩⟩,
    fun _ => ⟨f.trans, fun _ => Nat.le_of_eq i.symm⟩⟩
theorem InsRel.refl {M : Market} : InsRel M M := .ofEq rfl
/-- A step that conserves `insurance + insFronted` and is a net repayment, or a fronting outside `RESOLVED`
    that ends within the cap. -/
theorem InsRel.move {M M' : Market} (st : M'.status = STATUS_RESOLVED ↔ M.status = STATUS_RESOLVED)
    (keys : (M'.maxFrontBps, M'.insuranceAuth) = (M.maxFrontBps, M.insuranceAuth))
    (sum : M'.insurance.toNat + M'.insFronted.toNat = M.insurance.toNat + M.insFronted.toNat)
    (mv : (M.insurance.toNat ≤ M'.insurance.toNat ∧ M'.insFronted.toNat ≤ M.insFronted.toNat) ∨
      (M.status ≠ STATUS_RESOLVED ∧ M'.insFronted.toNat * BPS_DEN.toNat ≤
        (M'.insurance.toNat + M'.insFronted.toNat) * M.maxFrontBps.toNat)) : InsRel M M' :=
  ⟨st, keys, fun _ => ⟨sum, mv.imp_right And.right⟩, fun hr => mv.elim
    (fun h => ⟨fun h0 => Nat.eq_zero_of_le_zero (h0 ▸ h.2), fun _ => h.1⟩) fun h => absurd hr h.1⟩
/-- Repaying `r ≤ insFronted` into `insurance`. -/
theorem InsRel.repay {M M' : Market} {r : UInt64} (hs : M'.status = M.status)
    (hk : (M'.maxFrontBps, M'.insuranceAuth) = (M.maxFrontBps, M.insuranceAuth))
    (hr : r.toNat ≤ M.insFronted.toNat) (hb : M.insurance.toNat + r.toNat < 2 ^ 64)
    (hI : M'.insurance = M.insurance + r) (hF : M'.insFronted = M.insFronted - r) : InsRel M M' := by
  have h1 : M'.insurance.toNat = M.insurance.toNat + r.toNat := hI ▸ toNat_add_eq hb
  have h2 : M'.insFronted.toNat = M.insFronted.toNat - r.toNat := hF ▸ toNat_sub_eq hr
  exact .move (by rw [hs]) hk (by omega) (.inl ⟨by omega, by omega⟩)
/-- Fronting `x` out of `insurance` is a no-op or, outside `RESOLVED`, ends within the cap without wrapping. -/
def FrontOk (M : Market) (x : UInt64) : Prop :=
  x = 0 ∨ (M.status ≠ STATUS_RESOLVED ∧ x.toNat ≤ M.insurance.toNat ∧ M.insFronted.toNat + x.toNat < 2 ^ 64 ∧
    (M.insFronted.toNat + x.toNat) * BPS_DEN.toNat ≤
      (M.insurance.toNat + M.insFronted.toNat) * M.maxFrontBps.toNat)
theorem InsRel.front {M M' : Market} {x : UInt64} (hs : M'.status = M.status)
    (hk : (M'.maxFrontBps, M'.insuranceAuth) = (M.maxFrontBps, M.insuranceAuth))
    (hI : M'.insurance = M.insurance - x) (hF : M'.insFronted = M.insFronted + x) (h : FrontOk M x) :
    InsRel M M' := by
  have hx : x.toNat ≤ M.insurance.toNat := h.elim (fun e => e ▸ Nat.zero_le _) (·.2.1)
  have ho : M.insFronted.toNat + x.toNat < 2 ^ 64 := h.elim (fun e => e ▸ M.insFronted.toNat_lt) (·.2.2.1)
  have h1 := toNat_sub_eq hx
  have h2 := toNat_add_eq ho
  have sum : M'.insurance.toNat + M'.insFronted.toNat = M.insurance.toNat + M.insFronted.toNat := by
    rw [hI, hF]
    omega
  refine .move (by rw [hs]) hk sum (h.imp (fun e => ?_) fun h => ⟨h.1, ?_⟩)
  · subst e
    exact ⟨Nat.le_of_eq (hI ▸ h1).symm, Nat.le_of_eq (hF ▸ h2)⟩
  · rw [sum, hF, h2]
    exact h.2.2.2
/-- The `availIns` of `realizeWinnerPnl` on an `ACTIVE` market whose cap `cap` is within the `maxFrontBps` share. -/
theorem frontOk_avail {M : Market} {cap x : UInt64} (hst : M.status = STATUS_ACTIVE)
    (hcap : cap.toNat * BPS_DEN.toNat ≤ (M.insurance.toNat + M.insFronted.toNat) * M.maxFrontBps.toNat)
    (hx : x.toNat ≤ (if cap > M.insFronted then
      (if cap - M.insFronted < M.insurance then cap - M.insFronted else M.insurance) else 0).toNat) : FrontOk M x := by
  by_cases h0 : x = 0
  · exact .inl h0
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun h => h0 (UInt64.toNat_inj.mp h)
  split at hx
  · have lt : M.insFronted.toNat < cap.toNat := UInt64.lt_iff_toNat_lt.mp ‹_›
    have sub := toNat_sub_eq (Nat.le_of_lt lt)
    have le : x.toNat ≤ cap.toNat - M.insFronted.toNat ∧ x.toNat ≤ M.insurance.toNat := by
      split at hx
      · exact ⟨sub ▸ hx, Nat.le_of_lt (Nat.lt_of_le_of_lt hx (UInt64.lt_iff_toNat_lt.mp ‹_›))⟩
      · exact ⟨Nat.le_trans hx (sub ▸ Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr ‹_›)), hx⟩
    exact .inr ⟨hst ▸ by decide, le.2, Nat.lt_of_le_of_lt (by omega) cap.toNat_lt,
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hcap⟩
  · exact absurd hx (Nat.not_le_of_gt pos)
/-- Rewriting `status` between two values other than `RESOLVED`. -/
theorem InsRel.setStatus {M : Market} {v : UInt8} (h : M.status ≠ STATUS_RESOLVED) (hv : v ≠ STATUS_RESOLVED) :
    InsRel M { M with status := v } :=
  ⟨⟨fun e => absurd e hv, fun e => absurd e h⟩, rfl, fun _ => ⟨rfl, .inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩,
    fun e => absurd e h⟩
theorem InsRel.trans {M M1 M2 : Market} (a : InsRel M M1) (b : InsRel M1 M2) : InsRel M M2 := by
  obtain ⟨k1, k2⟩ := Prod.mk.inj a.keys
  refine ⟨b.st.trans a.st, b.keys.trans a.keys, fun h => ?_, fun h => ?_⟩
  · obtain ⟨s1, m1⟩ := a.live h
    obtain ⟨s2, m2⟩ := b.live (mt a.st.mp h)
    refine ⟨s2.trans s1, ?_⟩
    rw [k1] at m2
    rcases m2 with m2 | m2
    · rcases m1 with m1 | m1
      · exact .inl ⟨Nat.le_trans m1.1 m2.1, Nat.le_trans m2.2 m1.2⟩
      · exact .inr (Nat.le_trans (Nat.mul_le_mul_right _ m2.2) (s2 ▸ m1))
    · exact .inr m2
  · obtain ⟨f1, i1⟩ := a.res h
    obtain ⟨f2, i2⟩ := b.res (a.st.mpr h)
    exact ⟨f2 ∘ f1, fun hA => Nat.le_trans (i1 hA) (i2 (k2 ▸ hA))⟩

/-- `InsRel` after a step that keeps the five insurance-ledger fields. -/
theorem InsRel.after {M M1 M2 : Market} (b : InsRel M1 M2)
    (h : (M1.status, M1.insurance, M1.insFronted, M1.maxFrontBps, M1.insuranceAuth) =
      (M.status, M.insurance, M.insFronted, M.maxFrontBps, M.insuranceAuth)) : InsRel M M2 := (InsRel.ofEq h).trans b

structure MktRel (D D' : Dex) (M M' : Market) (stable : Prop := True) : Prop where
  inv : MktGlobalInv M → MktGlobalInv M'
  keys : settlementKeys D' M' = settlementKeys D M
  status : stable → M'.status = M.status
  mono : BufStatusMonoM M M'
  ins : InsRel M M'
  badDebt : ∃ sf : UInt64, (stable → sf = 0) ∧
    M'.buffer = M.buffer - minU sf M.buffer ∧
    M'.cumBadDebtPaid = M.cumBadDebtPaid + minU sf M.buffer
  dex : DexTrace (fun k => k = .pnl ∨ k = .loser ∨ (k = .badDebt ∧ ¬ stable)) D D'

theorem minU_zero_left (x : UInt64) : minU 0 x = 0 := by simp [minU]
private theorem minU_split (x y : UInt64) :
    (minU x y).toNat + (x - minU x y).toNat = x.toNat ∧ minU x y + (x - minU x y) = x := by
  have hLe : (minU x y).toNat ≤ x.toNat := by grind [minU_toNat]
  have hSub := toNat_sub_eq hLe
  have hSum : (minU x y).toNat + (x - minU x y).toNat = x.toNat := by omega
  exact ⟨hSum, UInt64.toNat_inj.mp ((toNat_add_eq (hSum.symm ▸ x.toNat_lt)).trans hSum)⟩
theorem MktRel.refl {D : Dex} {M : Market} {stable : Prop} : MktRel D D M M stable :=
  ⟨id, rfl, fun _ => rfl, .inl rfl, .refl,
    ⟨0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩, .refl _⟩
theorem MktRel.trans {D D1 D2 : Dex} {M M1 M2 : Market} {stable : Prop}
    (a : MktRel D D1 M M1 stable) (b : MktRel D1 D2 M1 M2) : MktRel D D2 M M2 stable := by
  obtain ⟨sf, hsf, hb1, hc1⟩ := a.badDebt
  obtain ⟨sf2, hsf2, hb2, hc2⟩ := b.badDebt
  exact ⟨b.inv ∘ a.inv, b.keys.trans a.keys, fun hs => (b.status trivial).trans (a.status hs),
    a.mono.trans b.mono, a.ins.trans b.ins,
    ⟨sf, hsf, by grind [minU_zero_left], by grind [minU_zero_left]⟩,
    a.dex.trans (b.dex.mono fun _ h => h.imp_right fun h => h.imp_right fun ⟨_, hF⟩ => absurd trivial hF)⟩

theorem MktRel.bufRel {D D' : Dex} {M M' : Market} {st : Prop} (rel : MktRel D D' M M' st)
    (hNs : M'.status ≠ STATUS_RESOLVED) : BufRel M M' := by
  obtain ⟨-, -, -, -, -, -, -, -, kf, -⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [settlementKeys, Prod.mk.injEq] using rel.keys
  obtain ⟨sf, zero, kBuf, kBad⟩ := rel.badDebt
  have hLe : (minU sf M.buffer).toNat ≤ M.buffer.toNat := by simp [minU_toNat, Nat.min_le_right]
  have hSub : M'.buffer.toNat ≤ M.buffer.toNat ∧ M'.cumBadDebtPaid = M.cumBadDebtPaid + (M.buffer - M'.buffer) := by
    rw [kBuf, kBad]
    have hB1 := toNat_sub_eq hLe
    have hB2 := toNat_sub_eq (show (M.buffer - minU sf M.buffer).toNat ≤ M.buffer.toNat from hB1 ▸ Nat.sub_le _ _)
    refine ⟨by omega, ?_⟩
    rw [show M.buffer - (M.buffer - minU sf M.buffer) = minU sf M.buffer from UInt64.toNat_inj.mp (by omega)]
  exact ⟨rel.ins.st.mpr, .inl rel.mono, congrArg (·.1.2.2.1) kf, fun _ => hSub, fun hr => absurd hr hNs⟩

set_option hygiene false in
local notation "frontedMkt% " M:max pos:max rPool:max =>
    { M with realizedPool := M.realizedPool - minU pos rPool,
             insurance := M.insurance - (pos - minU pos rPool),
             insFronted := M.insFronted + (pos - minU pos rPool),
             cumFronted := M.cumFronted + (pos - minU pos rPool),
             totalPosPnl := M.totalPosPnl - pos }
theorem credit_mkt_inv_spec {M : Market} {capDeb : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                          insurance := M.insurance + minU capDeb M.insFronted,
                          cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                          realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } := by
  obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
  exact ⟨h1, h2, h3, by grind [minU], fun hb => by simp [hz hb, minU], h6⟩
private theorem realizePnl_dex_step {D D' : Dex} {posPnl fromR fromIns : UInt64}
    (hD' : D' = { D with totalResidual := D.totalResidual - fromR,
                          totalInsurance := D.totalInsurance - fromIns,
                          totalCapital := D.totalCapital + posPnl })
    (hEq : fromR.toNat + fromIns.toNat = posPnl.toNat) (hSum : fromR + fromIns = posPnl)
    (hr : fromR.toNat ≤ D.totalResidual.toNat) (hi : fromIns.toNat ≤ D.totalInsurance.toNat)
    (hc : D.totalCapital.toNat + posPnl.toNat < 2 ^ 64) :
    DexTrace (fun k => k = .pnl) D D' := by
  subst hD'
  by_cases hp0 : posPnl = 0
  · subst hp0
    have h0 : (0 : UInt64).toNat = 0 := rfl
    obtain ⟨r0, i0⟩ : fromR = 0 ∧ fromIns = 0 := ⟨UInt64.toNat_inj.mp (by omega), UInt64.toNat_inj.mp (by omega)⟩
    subst r0 i0
    simp only [UInt64.sub_zero, UInt64.add_zero]
    exact .refl _
  · have hPos : 0 < fromR.toNat + fromIns.toNat := by grind [UInt64.toNat_inj]
    have hc' : D.totalCapital.toNat + fromR.toNat + fromIns.toNat < 2 ^ 64 := by
      rw [Nat.add_assoc, hEq]
      exact hc
    exact hSum ▸ .single ⟨.pnl, rfl, DexStep.realizePnl fromR fromIns hPos
      (UInt64.le_iff_toNat_le.mpr hr) (UInt64.le_iff_toNat_le.mpr hi) hc'⟩

theorem realizeFrontedPnl_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl rPool totPnl availIns ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : realizeFrontedPnl d m p posPnl rPool totPnl availIns s = .ok ret s') : rPool.toNat + availIns.toNat < 2 ^ 64 ∧
    ((ret = posPnl ∧ s' = s ∧ ¬ (totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ posPnl.toNat ≤ totPnl.toNat)) ∨
     (ret = 0 ∧ totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ posPnl.toNat ≤ totPnl.toNat ∧
      ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧
        D' = { D with totalResidual := D.totalResidual - minU posPnl rPool,
                      totalInsurance := D.totalInsurance - (posPnl - minU posPnl rPool),
                      totalCapital := D.totalCapital + posPnl } ∧
        M' = frontedMkt% M posPnl rPool ∧
        H' = { H with capital := H.capital + posPnl } ∧ posPnl.toNat ≤ M.totalPosPnl.toNat ∧
        H'.capital.toNat = H.capital.toNat + posPnl.toNat ∧ bucketSum D' = bucketSum D ∧
        D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
        DexTrace (fun k => k = .pnl) D D')) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeFrontedPnl at h
  ctx_peel h
  refine ⟨hn, ?_⟩
  by_cases hc : (decide (rPool + availIns ≥ totPnl) && decide (posPnl ≤ totPnl)) = true
  all_goals
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, toNat_add_eq hn] at hc
  · have hRn := minU_toNat posPnl rPool
    unfold minU at hRn ⊢
    generalize (if posPnl < rPool then posPnl else rPool) = fromR at h hRn ⊢
    have hsub := toNat_sub_eq (show fromR.toNat ≤ posPnl.toNat by omega)
    generalize posPnl - fromR = fromIns at h hsub ⊢
    have := D.totalCapital.toNat_lt
    by_cases h1 : fromR > 0
    all_goals
      by_cases h2 : fromIns > 0
      all_goals simp only [h1, h2, ↓reduceIte] at h
    all_goals
      ctx_peel h
      obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      try obtain rfl := u64_eq_zero_of_not_pos h1
      try obtain rfl := u64_eq_zero_of_not_pos h2
      try simp only at *
      refine Or.inr ⟨hr0, hc.1, hc.2, _, _, _, by simpa using c, rfl, rfl, rfl, by omega, ?_, ?_, rfl, ?_, ?_⟩
      all_goals
        try simp (disch := assumption) only [bucketSum, MktPnlSolvent, toNat_sub_eq, toNat_add_eq, UInt64.sub_zero,
          UInt64.add_zero, UInt64.toNat_zero] at hsub ⊢
        try omega
      obtain ⟨hMN, hMU⟩ := minU_split posPnl rPool
      have hMinLe : (minU posPnl rPool).toNat ≤ posPnl.toNat := minU_toNat posPnl rPool ▸ Nat.min_le_left _ _
      have hMNat := minU_toNat posPnl rPool
      have hSubEq := toNat_sub_eq hMinLe
      try simp only [UInt64.toNat_zero] at hRn hsub
      have hResLe : (minU posPnl rPool).toNat ≤ D.totalResidual.toNat := by
        rw [hMNat, ← hRn]
        first | exact UInt64.le_iff_toNat_le.mpr (by assumption) | exact Nat.zero_le _
      have hInsLe : (posPnl - minU posPnl rPool).toNat ≤ D.totalInsurance.toNat := by
        rw [hSubEq, hMNat, ← hRn, ← hsub]
        first | exact UInt64.le_iff_toNat_le.mpr (by assumption) | exact Nat.zero_le _
      refine realizePnl_dex_step (posPnl := posPnl) (fromR := minU posPnl rPool)
        (fromIns := posPnl - minU posPnl rPool) ?_ hMN hMU hResLe hInsLe (by assumption)
      congr 1
      all_goals
        apply UInt64.toNat_inj.mp
        try rw [toNat_sub_eq hInsLe]
        try rw [toNat_sub_eq hResLe]
        first
          | omega
          | (rw [toNat_sub_eq (by assumption)]
             omega)
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inl ⟨rfl, rfl, hc⟩
def WinnerOut (s s' : SvmState) (d m p lp : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader)
    (L : Leg) (pos ret : UInt64) : Prop :=
  (ret = pos ∧ Ctx s s' d m p lp D M H L) ∨ (ret = 0 ∧ pos.toNat ≤ M.totalPosPnl.toNat ∧
    ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ H'.capital.toNat = H.capital.toNat + pos.toNat ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
      ((M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∧
        D' = { D with totalResidual := D.totalResidual - pos, totalCapital := D.totalCapital + pos } ∧
        M' = { M with realizedPool := M.realizedPool - pos, totalPosPnl := M.totalPosPnl - pos } ∧
        H' = { H with capital := H.capital + pos }) ∨
       (D' = { D with totalResidual := D.totalResidual - minU pos M.realizedPool,
                      totalInsurance := D.totalInsurance - (pos - minU pos M.realizedPool),
                      totalCapital := D.totalCapital + pos } ∧
        M' = frontedMkt% M pos M.realizedPool ∧ H' = { H with capital := H.capital + pos } ∧
        FrontOk M (pos - minU pos M.realizedPool))))
theorem frontedFinish {s s1 s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pos ret avail : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (hav : ∀ x : UInt64, x.toNat ≤ avail.toNat → FrontOk M x)
    (h : realizeFrontedPnl d m p pos M.realizedPool M.totalPosPnl avail s1 = .ok ret s') :
    WinnerOut s s' d m p lp D M H L pos ret ∧ DexTrace (fun k => k = .pnl) D (Dex.read s' d) := by
  obtain ⟨-, ⟨hr0, rfl, -⟩ | ⟨hr0, hle, hpt, D', M', H', c', hD, hM, hH, hpos, hcap, hb, hv, hsol, hdex⟩⟩ :=
    realizeFrontedPnl_spec f pos M.realizedPool M.totalPosPnl avail ret s1 s' c.rd c.rm c.rh c.rl h
  · exact ⟨Or.inl ⟨hr0, c⟩, c.rd ▸ .refl _⟩
  · have hmin := minU_toNat pos M.realizedPool
    have hsub := toNat_sub_eq (show (minU pos M.realizedPool).toNat ≤ pos.toNat by omega)
    exact ⟨Or.inr ⟨hr0, hpos, D', M', H', c.trans c', hcap, hb, hv, hsol, Or.inr ⟨hD, hM, hH, hav _ (by omega)⟩⟩,
      c'.rd ▸ hdex⟩
theorem realizeWinnerPnl_dex {d m p lp : Ptr} (f : Frame d m p lp) (posPnl ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (hSp : StackRoom s 8) (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    WinnerOut s s' d m p lp D M H L posPnl ret ∧ DexTrace (fun k => k = .pnl) D (Dex.read s' d) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeWinnerPnl at h
  split at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨Or.inl ⟨hr0.trans (eq_of_beq (by assumption)).symm, c⟩, hD ▸ .refl _⟩
  ctx_peel h
  split at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨Or.inl ⟨hr0, c⟩, hD ▸ .refl _⟩
  split at h
  · ctx_peel h
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    refine ⟨Or.inr ⟨hr0, by assumption, _, _, _, c, toNat_add_eq (by assumption), by grind [bucketSum], rfl,
      by grind [MktPnlSolvent], Or.inl ⟨by grind, rfl, rfl, rfl⟩⟩, ?_⟩
    rw [c.rd]
    exact realizePnl_dex_step (posPnl := posPnl) (fromR := posPnl) (fromIns := 0)
      (by simp only [UInt64.sub_zero]) (by simp only [UInt64.toNat_zero, Nat.add_zero]) (UInt64.add_zero _)
      (by assumption) (Nat.zero_le _) (by assumption)
  ctx_peel h
  split at h
  · ctx_peel h
    have hst : M.status = STATUS_ACTIVE := by simpa using ‹¬(M.status != STATUS_ACTIVE) = true›
    have nav : (if M.insurance > 18446744073709551615 - M.insFronted then 18446744073709551615
        else M.insurance + M.insFronted).toNat ≤ M.insurance.toNat + M.insFronted.toNat := by grind
    split at h
    all_goals bd
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk
      have hb : M.maxFrontBps.toNat = BPS_DEN.toNat := by
        simpa using congrArg UInt64.toNat (eq_of_beq ‹(M.maxFrontBps.toUInt64 == BPS_DEN) = true›)
      exact frontedFinish f posPnl ret _ c (fun _ hx => frontOk_avail hst (hb ▸ Nat.mul_le_mul_right _ nav) hx) h
    · have hv : v.toNat * BPS_DEN.toNat ≤ _ := (mulDiv64_step hSp hk).2.1 ▸ Nat.div_mul_le_self _ _
      rw [UInt16.toNat_toUInt64] at hv
      exact frontedFinish f posPnl ret _ (c.stackOnly f (mulDiv64_step hSp hk).2.2.2.1)
        (fun _ hx => frontOk_avail hst (Nat.le_trans hv (Nat.mul_le_mul_right _ nav)) hx) h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨Or.inl ⟨hr0, c⟩, hD ▸ .refl _⟩
theorem realizeWinnerPnl_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (hSp : StackRoom s 8) (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    WinnerOut s s' d m p lp D M H L posPnl ret :=
  (realizeWinnerPnl_dex f posPnl ret s s' hD hM hH hL hSp h).1
theorem realizeWinnerPnl_mf0 {d m p posPnl ret : UInt64} {s s' : SvmState}
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') (hr : ret = 0)
    (hm : (Market.read s m).maxFrontBps = 0) :
    (Market.read s m).totalPosPnl.toNat ≤ (Market.read s m).realizedPool.toNat ∨ posPnl = 0 := by
  have hm' : s.readU16 (m + Market.maxFrontBpsOff) = 0 := hm
  unfold realizeWinnerPnl at h
  svm_symexec +split h
  all_goals first
    | grind
    | exact Or.inl (UInt64.le_iff_toNat_le.mp hc_2.1)
theorem creditMarketFromLoser_bounds {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    M.realizedPool.toNat + (capDeb.toNat - (minU capDeb M.insFronted).toNat) < 2 ^ 64 ∧
    M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64 :=
  have hc := (creditMarketFromLoser_core f capDeb s s' hD hM hH hL h).2
  ⟨hc.1, hc.2.1⟩
theorem creditLoss_solv (rPool insF totPnl cap : UInt64)
    (hbR : rPool.toNat + (cap.toNat - (minU cap insF).toNat) < 2 ^ 64)
    (hs : totPnl.toNat + insF.toNat ≤ rPool.toNat) :
    totPnl.toNat + (insF - minU cap insF).toNat ≤ (rPool + (cap - minU cap insF)).toNat := by
  grind [minU]
theorem writeOffShortfall_spec {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : writeOffShortfall d m sf allowBankrupt s = .ok ret s') :
    ret = sf ∧ ((sf = 0 ∧ Ctx s s' d m p lp D M H L) ∨ (sf ≠ 0 ∧ allowBankrupt = true ∧
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧
    D' = { D with totalBuffer := D.totalBuffer - minU sf M.buffer,
                  totalInsurance := D.totalInsurance + minU (minU sf M.buffer) M.insFronted,
                  totalResidual := D.totalResidual + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
    M' = { M with buffer := M.buffer - minU sf M.buffer, cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                  insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                  insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                  cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                  realizedPool := M.realizedPool + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
    bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
    InsRel M M' ∧ DexTrace (fun k => k = .badDebt) D D')) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold writeOffShortfall at h
  split at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨hr0.trans (eq_of_beq ‹_›).symm, Or.inl ⟨eq_of_beq ‹_›, c⟩⟩
  · cases allowBankrupt
    · simp [bind_ok_iff, fail_ok_iff] at h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      have hne : sf ≠ 0 := fun hz => ‹¬_› (by simp [hz])
      rw [show (if sf < M.buffer then sf else M.buffer) = minU sf M.buffer from rfl] at h
      split at h
      · ctx_peel h
        bd
        obtain ⟨⟨D2, M2, c2, rfl, rfl, -, hsum⟩, hbR, hbI, hdI, hdR⟩ :=
          creditMarketFromLoser_core f _ _ _ c.rd c.rm c.rh c.rl hk
        obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        refine ⟨hr0, Or.inr ⟨hne, rfl, _, _, c.trans c2, rfl, rfl, by grind [bucketSum], rfl,
          fun hs => creditLoss_solv M.realizedPool M.insFronted M.totalPosPnl _ hbR hs,
          .repay rfl rfl (ld_le _ _) hbI rfl rfl, ?_⟩⟩
        have hcpos : 0 < (minU sf M.buffer).toNat := by grind [UInt64.lt_iff_toNat_lt]
        obtain ⟨hSumN, hsumU⟩ := minU_split (minU sf M.buffer) M.insFronted
        have hBufOk : (minU (minU sf M.buffer) M.insFronted).toNat +
            (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted).toNat ≤ D.totalBuffer.toNat := by
          rw [hSumN]
          assumption
        have hSt := DexStep.badDebtCover (D := D) (minU (minU sf M.buffer) M.insFronted)
          (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) (hSumN ▸ hcpos) hBufOk
          (by simpa only [show D2 = D from rfl] using hdI)
          (by simpa only [toNat_sub_eq (minU_toNat _ _ ▸ Nat.min_le_left _ _)] using hdR)
        rw [hsumU] at hSt
        exact .single ⟨.badDebt, rfl, hSt⟩
      · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        have hz : minU sf M.buffer = 0 := u64_eq_zero_of_not_pos ‹_›
        exact ⟨hr0, Or.inr ⟨hne, rfl, D, M, c, by simp [hz, minU_zero_left, InsRel.refl, LeanSVM.Verify.Star.refl]⟩⟩
/-! ### 10. `syncLegMargins` and exact `Σ` invariants -/
/-
  `syncLegMargins`: per-leg margin refresh, lock rebalance and cached-margin sums.
-/

def effNat (L : Leg) (M : Market) : Nat :=
  if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0 else
    let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
    let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
    if raw = 0 then 0 else if oi ≥ raw then L.rawBasis.toNat
      else (L.rawBasis.toNat * oi.toNat + raw.toNat - 1) / raw.toNat
def newMarginNat (L : Leg) (M : Market) (bps : UInt64) : Nat :=
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  if (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧
      marginAdlFloorNat (effNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat M.minMm.toNat < M.minMm.toNat
  then M.minMm.toNat else marginAdlFloorNat (effNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat M.minMm.toNat
def lockRebal (oldLock newMm cap tlm : UInt64) : UInt64 × UInt64 × UInt64 :=
  if oldLock > newMm then (newMm, cap + (oldLock - newMm), tlm - (oldLock - newMm))
  else if newMm > oldLock then
    (if minU (newMm - oldLock) cap > 0
     then (oldLock + minU (newMm - oldLock) cap, cap - minU (newMm - oldLock) cap, tlm + minU (newMm - oldLock) cap)
     else (oldLock, cap, tlm))
  else (oldLock, cap, tlm)
def LockFacts (oldLock newMm cap tlm : UInt64) : Prop :=
  (lockRebal oldLock newMm cap tlm).2.1.toNat + (lockRebal oldLock newMm cap tlm).2.2.toNat = cap.toNat + tlm.toNat ∧
  (lockRebal oldLock newMm cap tlm).2.2.toNat + oldLock.toNat = tlm.toNat + (lockRebal oldLock newMm cap tlm).1.toNat
theorem newMarginNat_flat {L : Leg} {M : Market} {bps : UInt64} (hf : L.side = SIDE_FLAT) :
    newMarginNat L M bps = 0 := by
  simp [newMarginNat, effNat, marginAdlFloorNat, hf]
theorem lockRebal_zero {oldLock cap tlm : UInt64} : (lockRebal oldLock 0 cap tlm).1 = 0 := by
  unfold lockRebal
  by_cases h : oldLock > 0
  · simp [h]
  · have hz : oldLock = 0 := u64_eq_zero_of_not_pos h
    simp [hz]
theorem syncFlatZero {L : Leg} {M : Market} {newMm newIm oldLock cap tlm : UInt64}
    (hsf : L.side = SIDE_FLAT)
    (hNm : newMm.toNat = newMarginNat L M M.mmBps) (hNi : newIm.toNat = newMarginNat L M M.imBps) :
    newMm = 0 ∧ newIm = 0 ∧ (lockRebal oldLock newMm cap tlm).1 = 0 := by
  have hN0 : newMm = 0 := UInt64.toNat_inj.mp (hNm.trans (newMarginNat_flat hsf))
  refine ⟨hN0, UInt64.toNat_inj.mp (hNi.trans (newMarginNat_flat hsf)), ?_⟩
  rw [hN0]
  exact lockRebal_zero
theorem newMargin_toNat {L : Leg} {M : Market} {bps eff n0 newMm : UInt64} (heff : eff.toNat = effNat L M)
    (hq : n0.toNat = marginAdlFloorNat eff.toNat (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat M.markPrice.toNat bps.toNat M.minMm.toNat)
    (hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
            then M.minMm else n0) = newMm) : newMm.toNat = newMarginNat L M bps := by
  grind [effNat, newMarginNat]
theorem tot_nat {tot old new : UInt64} (hn : (if tot ≥ old then tot - old else 0).toNat + new.toNat < 2 ^ 64)
    (hle : old.toNat ≤ tot.toNat) :
    ((if tot ≥ old then tot - old else 0) + new).toNat + old.toNat = tot.toNat + new.toNat := by
  grind
set_option hygiene false in
local macro "peel_k " e:ident hq:ident hs:ident " := " t:term : tactic => `(tactic| (
  ctx_peel h
  bdn $e _ hk
  obtain ⟨$hq, $hs⟩ := $t
  have c := c.stackOnly f ($hs).2.1))
theorem syncLegMargins_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    ∃ newMm newIm : UInt64, newMm.toNat = newMarginNat L M M.mmBps ∧ newIm.toNat = newMarginNat L M M.imBps ∧
      Ctx s s' d m p (legPtrAt p slotIdx) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm,
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm,
                 capital := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                 lockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm newMm H.capital H.totalLockedMm ∧
      (L.cachedMm.toNat ≤ H.totalMm.toNat →
        ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm).toNat + L.cachedMm.toNat =
          H.totalMm.toNat + newMm.toNat) ∧
      (L.cachedIm.toNat ≤ H.totalIm.toNat →
        ((if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm).toNat + L.cachedIm.toNat =
          H.totalIm.toNat + newIm.toNat) ∧
      (∃ sm : SvmState, StackStep s sm 40) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  obtain ⟨e1, e2⟩ := read_mkt_oi c.rm L.side
  unfold syncLegMargins at h
  peel_k eff hqEff hs := activeEffQty_spec (hSp.mono (by omega)) hk
  peel_k newMm0 hq1 hs1 := computeMarginWithAdlFloor_spec (hs.1.room_after (hSp.mono (by omega))) hk
  peel_k newIm0 hq2 hs2 := computeMarginWithAdlFloor_spec ((hs.1.trans hs1.1).room_after hSp) hk
  rw [e1, e2] at hqEff hq1 hq2
  have hq0 : eff.toNat = effNat L M := by grind [effNat, UInt64.pos_iff_ne_zero]
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (newMm0 < M.minMm)) = true
    then M.minMm else newMm0) = newMm at h
  generalize hNI : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (newIm0 < M.minMm)) = true
    then M.minMm else newIm0) = newIm at h
  ctx_peel h
  refine ⟨newMm, newIm, newMargin_toNat hq0 hq1 hNM, newMargin_toNat hq0 hq2 hNI, and_assoc.mp
    ⟨?_, tot_nat (by assumption), tot_nat (by assumption), _, (hs.1.trans hs1.1).trans hs2.1⟩⟩
  have hm := minU_toNat (newMm - L.lockedMm) H.capital
  simp only [LockFacts, lockRebal, minU] at hm ⊢
  by_cases hA : L.lockedMm > newMm
  case' neg =>
    by_cases hB : newMm > L.lockedMm
    case' pos => by_cases hT : (if newMm - L.lockedMm < H.capital then newMm - L.lockedMm else H.capital) > 0
  all_goals
    simp only [*, ↓reduceIte] at h ⊢
    ctx_peel h
    try simp only [hT, ↓reduceIte] at h ⊢
    ctx_peel h
    try fin
    try
      obtain ⟨r, w⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl h
      have c := c.wL f (by decide) (by decide) (c.rl ▸ r) w
    exact ⟨by simpa using c, by u64_arith, by u64_arith⟩
theorem ceilSat_frame {a b d q : UInt64} {s s' : SvmState}
    (h : mulDiv64CeilSat a b d s = .ok q s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [mulDiv64CeilSat]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)
theorem margin_frame {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') (hSp : StackRoom s 16) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  svm_symexec +split h using [computeMarginWithAdlFloor, computeMarginReq]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)

theorem syncLegMargins_frame {d m p : Ptr} (pf : PFrame d m p) {slotIdx curSlot : UInt64} (hi : slotIdx.toNat < 8)
    {s s' : SvmState} (h : syncLegMargins m p slotIdx curSlot s = .ok () s') (hSp : StackRoom s 40) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(p, PflOff.size), (legPtrAt p slotIdx, Leg.size)]) s s' ∧
      StackStep s s' 40 := by
  have vp := pf.vp
  have vl := (pf.leg hi).vl
  svm_symexec +split h using [syncLegMargins, activeEffQty, effQtyCeil, margin_frame]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by svm_step_compose)
def legSum (f : Leg → UInt64) (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat).sum
abbrev sumCachedMm (s : SvmState) (p : Ptr) : Nat := legSum Leg.cachedMm s p
abbrev sumCachedIm (s : SvmState) (p : Ptr) : Nat := legSum Leg.cachedIm s p
abbrev sumLockedMm (s : SvmState) (p : Ptr) : Nat := legSum Leg.lockedMm s p
theorem sum_update (g g' : Nat → Nat) (i : Nat) :
    ∀ n, i < n → (∀ j, j < n → j ≠ i → g' j = g j) →
      ((List.range n).map g').sum + g i = ((List.range n).map g).sum + g' i := by
  intro n hi h
  simpa only [TypedArrayAuto.natSum_eq_list_sum] using TypedArrayAuto.natSum_update g g' hi h
theorem le_sum (g : Nat → Nat) (i : Nat) (hi : i < 8) : g i ≤ ((List.range 8).map g).sum :=
  TypedArrayAuto.natSum_eq_list_sum g 8 ▸ TypedArrayAuto.elem_le_natSum g hi
theorem ofNat_toNat' {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat = j :=
  UInt64.toNat_ofNat_of_lt' (show j < 2 ^ 64 by omega)
theorem legSum_ge (f : Leg → UInt64) (s : SvmState) (p : Ptr) {i : UInt64} (hi : i.toNat < 8) :
    (f (Leg.read s (legPtrAt p i))).toNat ≤ legSum f s p := by
  simpa only [UInt64.ofNat_toNat, legSum] using
    le_sum (fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat) i.toNat hi
theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by rwa [ofNat_toNat' hj]
theorem ofNat_ne {j : Nat} {i : UInt64} (hj : j < 8) (hne : j ≠ i.toNat) : UInt64.ofNat j ≠ i :=
  fun e => hne (by rw [← e, ofNat_toNat' hj])
theorem legSum_upd (f : Leg → UInt64) {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D M H L) :
    legSum f s' p + (f (Leg.read s (legPtrAt p i))).toNat =
      legSum f s p + (f (Leg.read s' (legPtrAt p i))).toNat := by
  simpa only [UInt64.ofNat_toNat, legSum] using sum_update _
    (fun j => (f (Leg.read s' (legPtrAt p (UInt64.ofNat j)))).toNat) i.toNat 8 hi
    (fun j hj hne => congrArg (f · |>.toNat) (Ctx.other_leg pf hi (ofNat_lt8 hj) (ofNat_ne hj hne).symm c))
theorem syncLegMargins_sums {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    ((PortfolioHeader.read s p).totalMm.toNat = sumCachedMm s p →
      (PortfolioHeader.read s' p).totalMm.toNat = sumCachedMm s' p) ∧
    ((PortfolioHeader.read s p).totalIm.toNat = sumCachedIm s p →
      (PortfolioHeader.read s' p).totalIm.toNat = sumCachedIm s' p) ∧
    ((PortfolioHeader.read s p).totalLockedMm.toNat = sumLockedMm s p →
      (PortfolioHeader.read s' p).totalLockedMm.toNat = sumLockedMm s' p) ∧
    (PortfolioHeader.read s' p).capital.toNat + (PortfolioHeader.read s' p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨newMm, newIm, -, -, c, hLF, hMt, hIt, -⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  have hsum (gf : Leg → UInt64) (oldTot newTot : UInt64)
      (hNew : newTot.toNat + (gf (Leg.read s (legPtrAt p slotIdx))).toNat =
        oldTot.toNat + (gf (Leg.read s' (legPtrAt p slotIdx))).toNat) (hT : oldTot.toNat = legSum gf s p) :
      newTot.toNat = legSum gf s' p := by grind [legSum_upd gf pf hi c]
  rw [c.rl] at hsum
  refine ⟨fun hT => c.rh ▸ hsum Leg.cachedMm _ _ (hMt (hT ▸ legSum_ge Leg.cachedMm s p hi)) hT,
    fun hT => c.rh ▸ hsum Leg.cachedIm _ _ (hIt (hT ▸ legSum_ge Leg.cachedIm s p hi)) hT,
    fun hT => c.rh ▸ hsum Leg.lockedMm _ _ hLF.2 hT, c.rh ▸ hLF.1,
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
/-! ### 11. `settleFirewallLoss` -/
/-
  `settleFirewallLoss` step model, firewall accounting, saturating gain credit and winner normalization.
-/
theorem ite_bind_unit {β : Type} (c : Prop) [Decidable c] (A : SolanaM Unit) (k : Unit → SolanaM β) :
    ((if c then A else pure ()) >>= k) = (if c then A >>= k else k ()) := by
  grind
def burnStep (m : Ptr) (pb : UInt64) : SolanaM Unit :=
  if pb > 0 then (Market.sub_totalPosPnl m pb >>= fun _ => pure ()) else pure ()
def freeStep (p : Ptr) (freeCap fd : UInt64) : SolanaM Unit :=
  if fd > 0 then PortfolioHeader.set_capital p (freeCap - fd) else pure ()
def lockStep (p lp : Ptr) (legLock ld : UInt64) : SolanaM Unit :=
  if ld > 0 then
    (Leg.set_lockedMm lp (legLock - ld) >>= fun _ =>
      PortfolioHeader.sub_totalLockedMm p ld >>= fun _ => pure ())
  else pure ()
def capStep (d m : Ptr) (capDeb : UInt64) : SolanaM Unit :=
  if capDeb > 0 then (Dex.sub_totalCapital d capDeb >>= fun _ => creditMarketFromLoser d m capDeb) else pure ()
def sflModel (d m p lp : Ptr) (posPnl loss : UInt64) (ab : Bool) : SolanaM (UInt64 × UInt64) := do
  let pb := if loss < posPnl then loss else posPnl
  burnStep m pb
  let freeCap ← PortfolioHeader.get_capital p
  let fd := if loss - pb < freeCap then loss - pb else freeCap
  freeStep p freeCap fd
  let legLock ← Leg.get_lockedMm lp
  let ld := if (loss - pb) - fd < legLock then (loss - pb) - fd else legLock
  lockStep p lp legLock ld
  let sf ← writeOffShortfall d m (((loss - pb) - fd) - ld) ab
  capStep d m (fd + ld)
  return (posPnl - pb, sf)
theorem sfl_eq_model (d m p lp : Ptr) (posPnl loss : UInt64) (ab : Bool) :
    settleFirewallLoss d m p lp posPnl loss ab = sflModel d m p lp posPnl loss ab := by
  unfold settleFirewallLoss sflModel burnStep freeStep lockStep capStep
  simp only [ite_bind_unit, bind_assoc, pure_bind]
theorem burnStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pb : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : burnStep m pb s = .ok () s1) :
    ∃ M', Ctx s0 s1 d m p lp D M' H L ∧ M' = { M with totalPosPnl := M.totalPosPnl - pb } ∧
      pb.toNat ≤ M.totalPosPnl.toNat := by
  unfold burnStep at h
  split at h
  all_goals
    ctx_peel h
    fin
  · exact ⟨_, c, rfl, by omega⟩
  · exact ⟨M, c, by simp [u64_eq_zero_of_not_pos ‹_›]⟩
theorem freeStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (freeCap fd : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hfc : freeCap = H.capital) (h : freeStep p freeCap fd s = .ok () s1) :
    ∃ H', Ctx s0 s1 d m p lp D M H' L ∧ H' = { H with capital := H.capital - fd } := by
  unfold freeStep at h
  subst hfc
  split at h
  · obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ f.vp h
    exact ⟨_, c.wH f (by decide) (by decide) (c.rh ▸ r) w, rfl⟩
  · fin
    exact ⟨_, c, by simp [u64_eq_zero_of_not_pos ‹_›]⟩
theorem lockStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (legLock ld : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hll : legLock = L.lockedMm) (h : lockStep p lp legLock ld s = .ok () s1) :
    ∃ H' L', Ctx s0 s1 d m p lp D M H' L' ∧ H' = { H with totalLockedMm := H.totalLockedMm - ld } ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧ (ld > 0 → ld.toNat ≤ H.totalLockedMm.toNat) := by
  unfold lockStep at h
  subst hll
  split at h
  all_goals
    ctx_peel h
    fin
  · exact ⟨_, _, c, rfl, rfl, fun _ => by omega⟩
  · exact ⟨_, _, c, by simp [u64_eq_zero_of_not_pos ‹_›], by simp [u64_eq_zero_of_not_pos ‹_›], (absurd · ‹_›)⟩
theorem capStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : capStep d m capDeb s = .ok () s1) :
    ∃ D' M', Ctx s0 s1 d m p lp D' M' H L ∧ capDeb.toNat ≤ D.totalCapital.toNat ∧
      D' = { D with totalCapital := D.totalCapital - capDeb,
                    totalInsurance := D.totalInsurance + minU capDeb M.insFronted,
                    totalResidual := D.totalResidual + (capDeb - minU capDeb M.insFronted) } ∧
      M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                    insurance := M.insurance + minU capDeb M.insFronted,
                    cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                    realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
      InsRel M M' ∧ DexTrace (fun k => k = .loser) D D' := by
  unfold capStep at h
  split at h
  · ctx_peel h
    obtain ⟨⟨D2, M2, c2, rfl, rfl, -, hsum⟩, hbR, hbI, hdI, hdR⟩ :=
      creditMarketFromLoser_core f capDeb _ _ c.rd c.rm c.rh c.rl h
    refine ⟨_, _, c.trans c2, by assumption, rfl, rfl, by grind [bucketSum], rfl,
      fun hs => creditLoss_solv M.realizedPool M.insFronted M.totalPosPnl _ hbR hs,
      .repay rfl rfl (ld_le _ _) hbI rfl rfl, ?_⟩
    have hcpos : 0 < capDeb.toNat := by grind [UInt64.lt_iff_toNat_lt]
    obtain ⟨hSumN, hsumU⟩ := minU_split capDeb M.insFronted
    have hCapOk : (minU capDeb M.insFronted).toNat +
        (capDeb - minU capDeb M.insFronted).toNat ≤ D.totalCapital.toNat := by
      rw [hSumN]
      assumption
    have hSt := DexStep.settleLoser (D := D) (minU capDeb M.insFronted) (capDeb - minU capDeb M.insFronted)
      (hSumN ▸ hcpos) hCapOk (by simpa using hdI)
      (by simpa only [toNat_sub_eq (minU_toNat _ _ ▸ Nat.min_le_left _ _)] using hdR)
    rw [hsumU] at hSt
    exact .single ⟨.loser, rfl, hSt⟩
  · fin
    obtain rfl := u64_eq_zero_of_not_pos ‹_›
    exact ⟨D, M, c, by simp [minU_zero_left, InsRel.refl, LeanSVM.Verify.Star.refl]⟩
theorem writeOff_unified {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64)
    (allowBankrupt : Bool) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : writeOffShortfall d m sf allowBankrupt s = .ok ret s1) :
    ret = sf ∧ (sf ≠ 0 → allowBankrupt = true) ∧ ∃ D' M', Ctx s0 s1 d m p lp D' M' H L ∧
    D' = { D with totalBuffer := D.totalBuffer - minU sf M.buffer,
                  totalInsurance := D.totalInsurance + minU (minU sf M.buffer) M.insFronted,
                  totalResidual := D.totalResidual + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
    M' = { M with buffer := M.buffer - minU sf M.buffer, cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                  insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                  insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                  cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                  realizedPool := M.realizedPool + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
    bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
    InsRel M M' ∧ DexTrace (fun k => k = .badDebt) D D' := by
  obtain ⟨hr, ⟨rfl, c2⟩ | ⟨hne, hab, D', M', c2, hD, hM, hb, hv, hs, hdex⟩⟩ :=
    writeOffShortfall_spec f sf ret allowBankrupt s s1 c.rd c.rm c.rh c.rl h
  · exact ⟨hr, fun h => absurd rfl h, D, M, c.trans c2, by simp [minU_zero_left, InsRel.refl, LeanSVM.Verify.Star.refl]⟩
  · exact ⟨hr, fun _ => hab, _, _, c.trans c2, hD, hM, hb, hv, hs, hdex⟩
section Firewall
variable {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp posPnl loss allowBankrupt s = .ok ret s')
include f hD hM hH hL h
set_option hygiene false in
local notation "FirewallAccounting" =>
    let pb := minU loss posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    ret.1 = posPnl - pb ∧ ret.2 = ((loss - pb) - fd) - ld ∧ (ret.2 ≠ 0 → allowBankrupt = true) ∧
    pb.toNat ≤ M.totalPosPnl.toNat ∧ ∃ D' M' H' L', Ctx s s' d m p lp D' M' H' L' ∧
      H' = { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld } ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧ D'.totalCapital = D.totalCapital - (fd + ld) ∧
      D'.vaultBalance = D.vaultBalance ∧ D'.totalRewards = D.totalRewards ∧ M'.totalPosPnl = M.totalPosPnl - pb ∧
      bucketSum D' = bucketSum D ∧ (Cons5 D → Cons5 D') ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
      (ret.2 ≠ 0 → H'.capital = 0 ∧ L'.lockedMm = 0)

theorem firewall_outcome : FirewallAccounting ∧ MktRel D (Dex.read s' d) M (Market.read s' m) (ret.2 = 0) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model, sflModel] at h
  bd
  obtain ⟨M1, c, rfl, hpbLe⟩ := burnStep_spec f _ c hk
  ctx_peel h
  bd
  obtain ⟨H2, c, rfl⟩ := freeStep_spec f _ _ c rfl hk
  ctx_peel h
  bd
  obtain ⟨H3, L3, c, rfl, rfl, _⟩ := lockStep_spec f _ _ c rfl hk
  bd
  obtain ⟨rfl, hab, D2, M2, c, rfl, rfl, hb2, hv2, hs2, hi2, hd2⟩ := writeOff_unified f _ _ allowBankrupt c hk
  bd
  obtain ⟨D3, M3, c, _, rfl, rfl, hb3, hv3, hs3, hi3, hd3⟩ := capStep_spec f _ c hk
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  have hi : InsRel M _ := (hi2.trans hi3).after rfl
  refine ⟨⟨rfl, rfl, hab, hpbLe, _, _, _, _, c, rfl, rfl, rfl, rfl, rfl, rfl, hb3.trans hb2,
      fun h5 => (hb3.trans hb2).trans (h5.trans (congrArg UInt64.toNat (hv3.trans hv2)).symm),
      fun hs => hs3 (hs2 (by grind [MktPnlSolvent])), fun hne => by grind [minU]⟩,
    c.rd ▸ c.rm ▸ ⟨fun hI => credit_mkt_inv_spec (credit_mkt_inv_spec hI), rfl, fun _ => rfl, .inl rfl, hi,
      ⟨_, id, rfl, rfl⟩, ?_⟩⟩
  refine Star.trans ?_ (hd3.mono fun _ hk => Or.inr (Or.inl hk))
  let pb := if loss < posPnl then loss else posPnl
  let fd := if loss - pb < H.capital then loss - pb else H.capital
  let ld := if (loss - pb) - fd < L.lockedMm then (loss - pb) - fd else L.lockedMm
  by_cases hrem : ((loss - pb) - fd) - ld = 0
  · change DexTrace (fun k => k = .pnl ∨ k = .loser ∨ (k = .badDebt ∧ ¬ (((loss - pb) - fd) - ld = 0))) D
      { D with totalBuffer := D.totalBuffer - minU (((loss - pb) - fd) - ld) M.buffer,
                 totalInsurance := D.totalInsurance + minU (minU (((loss - pb) - fd) - ld) M.buffer) M.insFronted,
                 totalResidual := D.totalResidual + (minU (((loss - pb) - fd) - ld) M.buffer -
                   minU (minU (((loss - pb) - fd) - ld) M.buffer) M.insFronted) }
    rw [hrem]
    simp only [minU_zero_left, UInt64.sub_zero, UInt64.add_zero]
    exact .refl _
  · exact hd2.mono fun _ hk => Or.inr (Or.inr ⟨hk, hrem⟩)

theorem settleFirewallLoss_spec : FirewallAccounting :=
  (firewall_outcome f posPnl loss allowBankrupt s s' ret hD hM hH hL h).1
end Firewall
/-! ### 12. `settleAndRefreshLeg` -/
theorem storeU8_sp {q o : UInt64} {v : UInt8} {s s' : SvmState} (h : storeU8 q o v s = .ok () s') :
    s'.stackSp = s.stackSp := storeU8_stackSp h
theorem storeU64_sp {q o v : UInt64} {s s' : SvmState} (h : storeU64 q o v s = .ok () s') :
    s'.stackSp = s.stackSp := storeU64_stackSp h
theorem StackStep.of_sp {s s1 s2 : SvmState} {k : Nat} (h : StackStep s s1 k) (e : s2.stackSp = s1.stackSp) :
    StackStep s s2 k := PeelFrameAuto.StackStep.trans_sp_eq h e
theorem satAddGain_toNat (a pp tp : UInt64) :
    (satAddGain a pp tp).toNat + tp.toNat ≤ 2 ^ 64 - 1 ∧ (satAddGain a pp tp).toNat ≤ a.toNat := by
  grind [satAddGain]
theorem creditSatGain_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl rawGain r : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (h : creditSatGain m posPnl rawGain s = .ok r s') :
    let gain := satAddGain rawGain posPnl M.totalPosPnl
    r = posPnl + gain ∧ s'.stackSp = s.stackSp ∧ gain.toNat + M.totalPosPnl.toNat ≤ 2 ^ 64 - 1 ∧
    Ctx s s' d m p lp D { M with totalPosPnl := M.totalPosPnl + gain } H L := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold creditSatGain at h
  getM Market.get_totalPosPnl_ok_iff
  setM Market.read_after_set_totalPosPnl
  obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨hr, storeU64_sp hk, (satAddGain_toNat rawGain posPnl M.totalPosPnl).1, c⟩
theorem fronted_mkt_inv_s {M : Market} {pos rPool totPnl availIns : UInt64} (hI : MktGlobalInv M)
    (hRP : rPool = M.realizedPool) (hAv : M.maxFrontBps = 0 → availIns = 0)
    (hg : totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ pos.toNat ≤ totPnl.toNat) :
    MktGlobalInv { M with realizedPool := M.realizedPool - minU pos rPool,
                          insurance := M.insurance - (pos - minU pos rPool),
                          insFronted := M.insFronted + (pos - minU pos rPool),
                          cumFronted := M.cumFronted + (pos - minU pos rPool),
                          totalPosPnl := M.totalPosPnl - pos } := by
  rw [hRP] at hg ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  exact ⟨h1, h2, h3, by grind [minU], fun hb => by grind [minU], h6⟩
theorem winner_norm_rel {s s2 : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pos ret : UInt64} (wo : WinnerOut s s2 d m p lp D M H L pos ret)
    (hm : ret = 0 → M.maxFrontBps = 0 → M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∨ pos = 0)
    (hdex : ∀ {D2 M2 H2}, Ctx s s2 d m p lp D2 M2 H2 L → DexTrace (fun k => k = .pnl) D D2) :
    ∃ D2 M2 H2, Ctx s s2 d m p lp D2 M2 H2 L ∧ H2.totalLockedMm = H.totalLockedMm ∧
      bucketSum D2 = bucketSum D ∧ D2.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M2) ∧
      MktRel D D2 M M2 ∧ (H2.magic, H2.dex, H2.totalMm, H2.totalIm) = (H.magic, H.dex, H.totalMm, H.totalIm) := by
  rcases wo with ⟨-, c⟩ | ⟨hr0, hp, D2, M2, H2, c, -, hb, hV, hsol, ⟨hle, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hf⟩⟩
  · exact ⟨D, M, H, c, rfl, rfl, rfl, id, MktRel.refl, rfl⟩
  all_goals refine ⟨_, _, _, c, rfl, hb, hV, hsol, ⟨fun hI => ?_, rfl, fun _ => rfl, .inl rfl,
    by first | exact .ofEq rfl | exact .front rfl rfl rfl rfl hf,
    ⟨0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩,
    (hdex c).mono fun _ h => .inl h⟩, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    exact ⟨h1, h2, h3, by grind, h5⟩
  · by_cases hmb : M.maxFrontBps = 0
    · rcases hm hr0 hmb with hle | rfl
      · exact fronted_mkt_inv_s hI rfl (fun _ => rfl) ⟨by simpa using Nat.le_trans hp hle, Nat.le_refl _⟩
      · simpa [minU_zero_left] using hI
    · exact fronted_mkt_inv_s (totPnl := pos) (availIns := pos) hI rfl (fun h => absurd h hmb)
        ⟨by omega, Nat.le_refl _⟩
theorem winner_norm {s s2 : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pos ret : UInt64} (wo : WinnerOut s s2 d m p lp D M H L pos ret) :
    ∃ D2 M2 H2, Ctx s s2 d m p lp D2 M2 H2 L ∧ H2.totalLockedMm = H.totalLockedMm ∧
      bucketSum D2 = bucketSum D ∧ D2.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M2) := by
  rcases wo with ⟨-, c⟩ | ⟨-, -, D2, M2, H2, c, -, hb, hV, hsol, hf⟩
  · exact ⟨D, M, H, c, rfl, rfl, rfl, id⟩
  · rcases hf with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl, -⟩
    all_goals exact ⟨D2, M2, _, c, rfl, hb, hV, hsol⟩
/-
  `settleAndRefreshLeg` composition (`LockMove`, tail / finish kernels) and the handler-level `KernelSpecs` helpers.
-/
/-- The selected leg's lock and cached margins move together with the header's aggregate totals,
    and flat legs remain zero-margin. -/
structure LockMove (H H' : PortfolioHeader) (L L' : Leg) : Prop where
  identity : (H'.magic, H'.dex, L'.active) = (H.magic, H.dex, L.active)
  balance : L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
    H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat
  mmBal : L.cachedMm.toNat ≤ H.totalMm.toNat →
    H'.totalMm.toNat + L.cachedMm.toNat = H.totalMm.toNat + L'.cachedMm.toNat
  imBal : L.cachedIm.toNat ≤ H.totalIm.toNat →
    H'.totalIm.toNat + L.cachedIm.toNat = H.totalIm.toNat + L'.cachedIm.toNat
  flatZero : (L.side = SIDE_FLAT → L.cachedMm = 0 ∧ L.cachedIm = 0 ∧ L.lockedMm = 0) →
    L'.side = SIDE_FLAT → L'.cachedMm = 0 ∧ L'.cachedIm = 0 ∧ L'.lockedMm = 0

theorem LockMove.trans {H I J : PortfolioHeader} {L N O : Leg}
    (a : LockMove H I L N) (b : LockMove I J N O) : LockMove H J L O := by
  have ba := a.balance
  have bb := b.balance
  have ma := a.mmBal
  have mb := b.mmBal
  have ia := a.imBal
  have ib := b.imBal
  exact ⟨b.identity.trans a.identity, by omega, by omega, by omega, b.flatZero ∘ a.flatZero⟩

theorem LockMove.sum {d m p i : Ptr} {s t : SvmState} {D M H L} (pf : PFrame d m p) (hi : i.toNat < 8)
    (ctx : Ctx s t d m p (legPtrAt p i) D M H L) {pre : PortfolioHeader}
    (move : LockMove pre H (Leg.read s (legPtrAt p i)) L) (eq : pre.totalLockedMm.toNat = sumLockedMm s p) :
    H.totalLockedMm.toNat = sumLockedMm t p := by
  have := move.balance (eq ▸ legSum_ge Leg.lockedMm s p hi)
  have update := ctx.rl ▸ legSum_upd Leg.lockedMm pf hi ctx
  unfold sumLockedMm at *
  omega

def FinOut (d m p lp : Ptr) (s1 s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (r0 r : UInt64) : Prop :=
  r = r0 ∧ ∃ D' M' H' L', Ctx s1 s' d m p lp D' M' H' L' ∧ bucketSum D' = bucketSum D ∧
    D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
    LockMove H H' (Leg.read s1 lp) L' ∧ MktRel D D' M M'
def tailK (d m p slotIdx curSlot pp r0 : UInt64) : SolanaM UInt64 := do
  let x ← realizeWinnerPnl d m p pp
  Leg.set_posPnl (legPtrAt p slotIdx) x
  syncLegMargins m p slotIdx curSlot
  pure r0
private theorem kc_tail {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {curSlot pp r0 r : UInt64} {s1 s2 s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L L2 : Leg}
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (c : Ctx s1 s2 d m p (legPtrAt p slotIdx) D M H L2)
    (hActive : L2.active = L.active) (hlk0 : L2.lockedMm = L.lockedMm)
    (hmm0 : L2.cachedMm = L.cachedMm) (him0 : L2.cachedIm = L.cachedIm) (hSp : StackRoom s2 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p slotIdx curSlot pp r0 s2 = .ok r s') : FinOut d m p (legPtrAt p slotIdx) s1 s' D M H r0 r := by
  have f := pf.leg hi
  unfold tailK at h
  bdn v s3 hk
  obtain ⟨D2, M2, H2, c2, hlk, hb, hV, hsol, hm, keys⟩ :=
    winner_norm_rel (realizeWinnerPnl_spec f pp v _ s3 c.rd c.rm c.rh c.rl (hSp.mono (by omega)) hk)
      (fun hr hm0 => c.rm ▸ realizeWinnerPnl_mf0 hk hr (c.rm ▸ hm0))
      fun c' => c'.rd ▸ (realizeWinnerPnl_dex f pp v _ s3 c.rd c.rm c.rh c.rl (hSp.mono (by omega)) hk).2
  have c := c.trans c2
  have hst := hRW _ _ _ _ (hSp.mono (by omega)) hk
  setL Leg.read_after_set_posPnl
  have hroom := MathSpecs.StackStep.room_after hSp (StackStep.of_sp hst (storeU64_sp hk))
  bdn v4 s4 hk4
  obtain ⟨newMm, newIm, hNm, hNi, c', lock, hMt, hIt, -⟩ :=
    syncLegMargins_spec pf hi curSlot _ s4 c.rd c.rm c.rh c.rl hroom hk4
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp h
  subst hL
  obtain ⟨hmg, hdx, htm, hti⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using keys
  refine ⟨hr, _, _, _, _, c.trans c', hb, hV, hsol,
    ⟨by grind, fun _ => by simpa only [hlk, hlk0] using lock.2,
      fun hle => by simpa only [htm, hmm0] using hMt (by simpa only [htm, hmm0] using hle),
      fun hle => by simpa only [hti, him0] using hIt (by simpa only [hti, him0] using hle),
      fun _ hsf => syncFlatZero hsf hNm hNi⟩, hm⟩
def finK (d m p slotIdx curSlot kSide pp r0 : UInt64) : SolanaM UInt64 := do
  Leg.set_entryK (legPtrAt p slotIdx) kSide
  tailK d m p slotIdx curSlot pp r0
theorem finK_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    FinOut d m p (legPtrAt p slotIdx) s1 s' D M H r0 r := by
  have f := pf.leg hi
  have c : Ctx s1 s1 d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  setL Leg.read_after_set_entryK
  exact kc_tail pf hi hL c rfl rfl rfl rfl (StackRoom.of_sp_eq hSp (storeU64_sp hk)) hRW h
def PreOut (d m p lp : Ptr) (s s1 : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg) (g : Nat) : Prop :=
  Ctx s s1 d m p lp D1 M1 H1 L1 ∧ bucketSum D1 = bucketSum D ∧ D1.vaultBalance = D.vaultBalance ∧
  (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤ M1.realizedPool.toNat + g) ∧
  LockMove H H1 L L1
def MainConcl (d m p lp : Ptr) (s s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (r : UInt64) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg)
    (s1 : SvmState) (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg),
    Ctx s s' d m p lp D' M' H' L' ∧ Ctx s s1 d m p lp D1 M1 H1 L1 ∧
    bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
    (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤
      M1.realizedPool.toNat + (M1.totalPosPnl.toNat - M.totalPosPnl.toNat)) ∧
    (MktPnlSolvent M1 → MktPnlSolvent M') ∧
    LockMove H H' (Leg.read s lp) L' ∧ MktRel D D' M M' (r = 0)
theorem compose {d m p : Ptr} {slotIdx : UInt64}
    {s s1 s' : SvmState} {D D1 : Dex} {M M1 : Market} {H H1 : PortfolioHeader} {L L1 : Leg} {g : Nat} {r0 r : UInt64}
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hg : g ≤ M1.totalPosPnl.toNat - M.totalPosPnl.toNat)
    (pre : PreOut d m p (legPtrAt p slotIdx) s s1 D M H L D1 M1 H1 L1 g)
    (fin : FinOut d m p (legPtrAt p slotIdx) s1 s' D1 M1 H1 r0 r)
    (hm1 : MktRel D D1 M M1 (r0 = 0) := by exact MktRel.refl) :
    MainConcl d m p (legPtrAt p slotIdx) s s' D M H r := by
  obtain ⟨c1, hb1, hV1, hsol1, hlk1⟩ := pre
  obtain ⟨rfl, D', M', H', L', c2, hb2, hV2, hsol2, hlk2, hm2⟩ := fin
  exact ⟨D', M', H', L', s1, D1, M1, H1, L1, c1.trans c2, c1, hb2.trans hb1, hV2.trans hV1,
    fun hs => Nat.le_trans (hsol1 hs) (Nat.add_le_add_left hg _), hsol2, hL ▸ hlk1.trans (c1.rl ▸ hlk2),
    hm1.trans hm2⟩
theorem lockRel_loss (ld lk tot : UInt64) (hld : ld.toNat ≤ lk.toNat) (h : lk.toNat ≤ tot.toNat) :
    (tot - ld).toNat + lk.toNat = tot.toNat + (lk - ld).toNat := by u64_arith
theorem sub_ld_zero {a : UInt64} : (0 : UInt64) - (if a < 0 then a else 0) = 0 := by
  simp [UInt64.not_lt.mpr UInt64.zero_le]
theorem settleFirewallLoss_mktRel {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret s') :
    MktRel D (Dex.read s' d) M (Market.read s' m) (ret.2 = 0) :=
  (firewall_outcome f posPnl loss ab s s' ret hD hM hH hL h).2
private theorem mktRel_totPnl {stable : Prop} {D : Dex} {M : Market} {x : UInt64} :
    MktRel D D M { M with totalPosPnl := M.totalPosPnl + x } stable :=
  ⟨id, rfl, fun _ => rfl, .inl rfl, .ofEq rfl,
    ⟨0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩, .refl _⟩
section Refresh
variable {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64) {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s')
include pf hi hD hM hH hL hSp hSF hRW h

theorem settleAndRefreshLeg_core :
    MainConcl d m p (legPtrAt p slotIdx) s s' D M H rr ∧ (rr ≠ 0 → ab = true) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have zg (hF : FinOut d m p (legPtrAt p slotIdx) s s' D M H 0 rr) :
      MainConcl d m p (legPtrAt p slotIdx) s s' D M H rr ∧ (rr ≠ 0 → ab = true) :=
    ⟨compose hL (Nat.zero_le _) ⟨c, rfl, rfl, fun hs => hs, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, id⟩ hF,
      fun hne => absurd hF.1 hne⟩
  unfold settleAndRefreshLeg at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = kS at h
    split at h
    · bdn rg sA hk1
      obtain ⟨-, hstep⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by omega)) hk1
      have c := c.stackOnly f hstep.2.1
      bdn pn sB hk2
      obtain ⟨-, hspB, hgn, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have hF := finK_spec pf hi curSlot kS pn 0 rr _ s' c.rd c.rm c.rh c.rl
        (MathSpecs.StackStep.room_after hSp (StackStep.of_sp hstep.1 hspB)) hRW h
      exact ⟨compose hL (g := (satAddGain rg L.posPnl M.totalPosPnl).toNat) (by grind)
        ⟨c, rfl, rfl, fun hs => by grind [MktPnlSolvent], rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, id⟩ hF
        mktRel_totPnl, fun hne => absurd hF.1 hne⟩
    · by_cases hl : L.entryK > kS
      all_goals simp only [hl, ↓reduceIte] at h
      · bdn loss sA hk1
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk1
        have c := c.stackOnly f hstep.2.1
        bdn x sB hk2
        obtain ⟨-, -, hab, -, D1, M1, H1, L1, cB, hH1, hL1, -, hV, -, -, hb5, -, hsol, -⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        have rel := cB.rd ▸ cB.rm ▸ settleFirewallLoss_mktRel f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        have c := c.trans cB
        have hst : StackStep s sB 8 := StackStep.of_sp hstep.1 (hSF _ _ _ _ _ hk2)
        have mkFin {sC : SvmState} {Mx : Market} (cC : Ctx s sC d m p (legPtrAt p slotIdx) D1 Mx H1 L1)
            (hmC : MktRel D D1 M Mx (x.snd = 0)) (hstC : StackStep s sC 8) (hsolC : MktPnlSolvent M → MktPnlSolvent Mx)
            (h' : finK d m p slotIdx curSlot kS x.fst x.snd sC = .ok rr s') :
            MainConcl d m p (legPtrAt p slotIdx) s s' D M H rr ∧ (rr ≠ 0 → ab = true) := by
          have hF := finK_spec pf hi curSlot kS x.fst x.snd rr _ s' cC.rd cC.rm cC.rh cC.rl
            (MathSpecs.StackStep.room_after hSp hstC) hRW h'
          subst hH1 hL1
          exact ⟨compose hL (Nat.zero_le _) ⟨cC, hb5, hV, hsolC, ⟨rfl, lockRel_loss _ _ _ (ld_le _ _), fun _ => rfl,
            fun _ => rfl, fun hf hs => ⟨(hf hs).1, (hf hs).2.1, (hf hs).2.2 ▸ sub_ld_zero⟩⟩⟩ hF hmC,
            fun hne => hab (hF.1 ▸ hne)⟩
        split at h
        · ctx_peel h
          split at h
          · have act := ‹(_ == STATUS_ACTIVE && _) = true›
            simp only [Bool.and_eq_true, beq_iff_eq] at act
            setM Market.read_after_set_status
            refine mkFin c ⟨fun hI => ?_, rel.keys, fun hz => absurd hz (UInt64.pos_iff_ne_zero.mp ‹_›),
              rel.mono.trans (.inr ⟨act.1, rfl⟩),
              rel.ins.trans (.setStatus (fun e => absurd (act.1.symm.trans e) (by decide)) (by decide)),
              rel.badDebt, rel.dex⟩
              (StackStep.of_sp hst (storeU8_sp hk)) hsol h
            have v := rel.inv hI
            exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
              fun hw => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from hw) (by decide)⟩
          exact mkFin c rel hst hsol h
        exact mkFin c rel hst hsol h
      · exact zg (finK_spec pf hi curSlot kS _ 0 rr s s' hD hM hH hL (hSp.mono (by omega)) hRW h)
  · exact zg (kc_tail pf hi hL c rfl rfl rfl rfl (hSp.mono (by omega)) hRW h)
theorem settleAndRefreshLeg_spec :
    (∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg)
      (s1 : SvmState) (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg),
      Ctx s s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ Ctx s s1 d m p (legPtrAt p slotIdx) D1 M1 H1 L1 ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (Cons5 D → Cons5 D') ∧
      (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤
        M1.realizedPool.toNat + (M1.totalPosPnl.toNat - M.totalPosPnl.toNat)) ∧
      (MktPnlSolvent M1 → MktPnlSolvent M') ∧
      (H.totalLockedMm.toNat = sumLockedMm s p → H'.totalLockedMm.toNat = sumLockedMm s' p)) ∧
    (rr ≠ 0 → ab = true) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨⟨D', M', H', L', s1, D1, M1, H1, L1, c, c1, hb, hV, hs1, hs2, hlk, _⟩, hab⟩ :=
    settleAndRefreshLeg_core pf hi curSlot ab s s' rr hD hM hH hL hSp hSF hRW h
  exact ⟨⟨D', M', H', L', s1, D1, M1, H1, L1, c, c1, hb, hV,
    fun h5 => hb.trans (h5.trans (congrArg UInt64.toNat hV).symm), hs1, hs2, hlk.sum pf hi c⟩, hab,
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
end Refresh
end Percolator.Core.Kernels.Specs
namespace Percolator.Verify.KernelSpecs
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
def AccMemUnchanged (s s' : SvmState) : Prop := memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)
theorem AccMemUnchanged.refl (s : SvmState) : AccMemUnchanged s s := memEqOutside_refl s.mem _
theorem stackStep_mono {s1 s2 : SvmState} {k1 k2 : Nat} (h : MathSpecs.StackStep s1 s2 k1) (hle : k1 ≤ k2) :
    MathSpecs.StackStep s1 s2 k2 := ⟨Nat.le_trans (by omega) h.1, h.2⟩
theorem bind_loadU32_ok {α : Type} {p off : UInt64} {f : UInt32 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU32 p off >>= f) s = .ok r s') : f (s.readU32 (p + off)) s = .ok r s' := SvmPeel.bind_loadU32_ok h
theorem do_if_jp_ok {α : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} {jp : Unit → SolanaM α} {r : α}
    {s s' : SvmState} (h : (if c then (m >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then m else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  grind [bind_ok_iff, pure_ok_iff]
theorem do_if_val_jp_ok {α β : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    {r : β} {s s' : SvmState} (h : (if c then (m1 >>= jp) else (m2 >>= jp)) s = .ok r s') :
    ∃ a s1, (if c then m1 else m2) s = .ok a s1 ∧ jp a s1 = .ok r s' := by
  by_cases hc : c
  all_goals simpa only [hc, ↓reduceIte, bind_ok_iff] using h
end Percolator.Verify.KernelSpecs
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespaces ["Percolator.Core.Kernels.Specs.", "Percolator.Verify.KernelSpecs."]
