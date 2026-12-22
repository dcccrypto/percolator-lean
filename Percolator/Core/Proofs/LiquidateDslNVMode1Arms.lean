import Percolator.Core.Proofs.LiquidateDslNVMode1ExecGen
import Percolator.Core.Proofs.LiquidateDslNVPortFwd

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.SymExec LeanSVM.Verify.ExecAuto LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs (PFrame Ctx Wall)
open Percolator.Verify.PromiseCoreKernelFwd (SyncFits refHdr refLeg debitLeg wall_sub)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Mode 1 H2 Concrete Arms (`cF` Multi-Leg, `cCap` Fee-Cap, `cEq` Taker IM Equality) -/

private theorem liq1LT4_full_vals :
    let HT1 := refHdr (PortfolioHeader.readBytes liqTakPflAcct.data) liq1LT1 liq1M0
    let HT2 := refHdr HT1 (liq1LT3 2_000_000) liq1M1
    let LT4 := refLeg HT1 (liq1LT3 2_000_000) liq1M1 2
    LT4.side = SIDE_LONG ∧ LT4.rawBasis = 2_000_000 ∧ LT4.entryK = K_ZERO ∧
    LT4.bankruptMark = 0 ∧ LT4.lastRefreshSlot = 2 ∧ LT4.market = liqMktK ∧
    LT4.lockedMm = 1_000_000 ∧ LT4.cachedMm = 1_000_000 ∧ LT4.cachedIm = 2_000_000 ∧
    HT2.capital.toNat + HT2.totalLockedMm.toNat < 2 ^ 64 ∧
    HT2.totalIm.toNat ≤ HT2.capital.toNat + HT2.totalLockedMm.toNat := by
  decide +kernel

private theorem liq1FL1_extra :
    liq1FL1.active = 1 ∧ liq1FL1.side = SIDE_LONG ∧ liq1FL1.market = liqMktK ∧
    liq1FL1.rawBasis = 2_000_000 ∧ liq1FL1.entryK = K_ZERO ∧ liq1FL1.bankruptMark = 0 ∧
    liq1FL1.lastRefreshSlot = 2 ∧ liq1FL1.posPnl = 0 ∧
    (legAt liq1Pfl2LegAcct.data 1).bankruptMark = 0 ∧
    (legAt liq1Pfl2LegAcct.data 1).lockedMm = 250_000 ∧
    (legAt liq1Pfl2LegAcct.data 1).posPnl = 0 ∧
    (debitLeg ({ liq1FL1 with lockedMm := 900_000 - 200_000 } : Leg) 2_000_000).rawBasis = 0 := by
  decide +kernel

private theorem liq1CapL1_extra :
    liq1CapL1.active = 1 ∧
    liq1CapL1.side = SIDE_LONG ∧ liq1CapL1.market = liqMktK ∧
    liq1CapL1.rawBasis = 2_000_000 ∧ liq1CapL1.entryK = K_ZERO ∧ liq1CapL1.bankruptMark = 0 ∧
    liq1CapL1.lastRefreshSlot = 2 ∧ liq1CapL1.posPnl = 0 ∧
    (debitLeg ({ liq1CapL1 with lockedMm := 100_000 - 100_000 } : Leg) 2_000_000).rawBasis = 0 := by
  decide +kernel

private theorem liq1Eq_lt4_vals :
    let HT1 := refHdr (PortfolioHeader.readBytes liq1TakEqPflAcct.data) liq1LT1 liq1M0
    let HT2 := refHdr HT1 (liq1LT3 2_000_000) liq1M1
    let LT4 := refLeg HT1 (liq1LT3 2_000_000) liq1M1 2
    LT4.side = SIDE_LONG ∧ LT4.rawBasis = 2_000_000 ∧ LT4.entryK = K_ZERO ∧
    LT4.bankruptMark = 0 ∧ LT4.lastRefreshSlot = 2 ∧ LT4.market = liqMktK ∧
    LT4.lockedMm = 1_000_000 ∧ LT4.cachedMm = 1_000_000 ∧ LT4.cachedIm = 2_000_000 ∧
    HT2.capital.toNat + HT2.totalLockedMm.toNat < 2 ^ 64 ∧
    HT2.totalIm.toNat ≤ HT2.capital.toNat + HT2.totalLockedMm.toNat := by
  decide +kernel

private theorem liq1Eq_lt0_eq : legAt liq1TakEqPflAcct.data 0 = liq1LT0 :=
  congrArg portfolioLayout.elem.readBytes
    (by decide +kernel :
      sliceBytes liq1TakEqPflAcct.data (portfolioLayout.slotOffNat 0) portfolioLayout.elem.size.toNat =
      sliceBytes liqTakPflAcct.data (portfolioLayout.slotOffNat 0) portfolioLayout.elem.size.toNat)

private theorem liq1Eq_deb_eq :
    (debitLeg ({ liq1L1 with lockedMm := 900_000 - 200_000 } : Leg) 2_000_000).rawBasis = 0 := by
  unfold debitLeg
  dsimp only
  rw [liq1_vic_props.2.1]
  decide

private theorem liq1Eq_lt2_eq :
    refLeg (PortfolioHeader.readBytes liq1TakEqPflAcct.data) liq1LT1 liq1M0 2 = liq1LT2 := by
  have hM : Percolator.Verify.PromiseCoreKernelFwd.marginOf liq1LT1 liq1M0 liq1M0.mmBps = 0 := by
    decide +kernel
  unfold liq1LT2 refLeg Percolator.Verify.PromiseCoreKernelFwd.syncLeg
    Percolator.Core.Kernels.Specs.lockRebal
  rw [hM]
  have hL : liq1LT1.lockedMm = 0 := rfl
  rw [hL]
  have hNotGt : ¬ ((0 : UInt64) > 0) := by decide
  simp only [hNotGt, ↓reduceIte]

theorem liq1F_exec (S : LocalTxSetup liq1ChainF liq1MetasF [liqTakOwnK] (liquidateIx 1 0) liqPid) :
    let b := S.slots
    ∃ sPost,
      Percolator.Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      MemStackOr b.sPre sPost
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) ∧
      (Dex.read sPost (b.dataPtr 0)).vaultBalance = 5_700_000 ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis = 0 ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).rawBasis = 2_000_000 := by
  let b := S.slots
  obtain ⟨hSzP, hPMag, hPDex, hAct0, hSide0, hMid0, hMkt0, hRaw0, hEk0, hPnl0,
    hH1Cap, hH1TotLk, hL1Lk, hL1Mm, hL1Im, hL1Act, hL1Side, hL1Mkt, hL1Raw, hL1Ek, hL1Mm1, _,
    hL1Sl, hA2, hA3, hA4, hA5, hA6, hA7⟩ := liq1F_props
  obtain ⟨hFL1Act, hFL1Side, hFL1Mkt, hFL1Raw, hFL1Ek, hFL1Bk, hFL1Sl, hFL1Pnl, hL1Bk,
    hL1Lk1, hL1Pnl1, hDeb0⟩ := liq1FL1_extra
  obtain ⟨hSzD, hSzM, _, hSzT, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hTMag, hTDex, hTOwn, _, hTZero⟩ := liq1_data_props
  obtain ⟨_, hMMag, _, _, _, hMark, hMLast, _, hMImB, hMMmB, _, hMOiL, hMRawL, hMKL, _, hMMinMm⟩ :=
    liq1_mkt_props
  obtain ⟨hM2Sz, hM2Mag, _, _, hM2Mark, hM2Last, hM2ImB, hM2MmB, hM2MinMm,
    hM2OiL, hM2RawL, hM2KL⟩ := liqMkt2_props
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  have hFreshF : ∀ {sFc : SvmState} {fc : Ptr},
      Ctx b.sPre sFc (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        liq1D0 liq1M0 liq1FH1 liq1FL1 →
      fc ≠ 0 →
      sFc.readU64 (fc + FreshCtx.progIdOff) = b.progIdPtr →
      sFc.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 →
      sFc.readU64 (fc + FreshCtx.nArrOff) = 1 →
      sFc.readU64 (fc + FreshCtx.trailStartOff) = b.slotPtr 9 →
      sFc.readU64 (fc + FreshCtx.trailCntOff) = 1 →
      sFc.readU64 (fc + 40) = b.slotPtr 1 →
      checkAllLegsFreshLoop (b.dataPtr 2) fc 2 0 false sFc = .ok () sFc ∧
      ∃ totMm portEq,
        sumPortfolioMmLoop (b.dataPtr 2) 0 0 sFc = .ok totMm sFc ∧
        sumPortfolioEqLoop (b.dataPtr 2) fc 2 0 0 sFc = .ok portEq sFc ∧
        portEq < totMm := by
    intro sFc fc hCtxFc hFcNe hFc0 hFc1 hFc2 hFc3 hFc4 hArr0
    have hK1 := wall_slot_key_owner_len S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w
      ⟨1, by decide⟩ rfl
    have hK9 := wall_slot_key_owner_len S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w
      ⟨9, by decide⟩ rfl
    have hPid := wall_progId_agree S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w
    have hM2Rd : Market.read sFc (b.dataPtr 9) = Market.readBytes liqMkt2Acct.data := by
      have hSz9 : (b.acct ⟨9, by decide⟩).data.size = Market.size.toNat := hM2Sz
      have hPre : Market.read b.sPre (b.dataPtr 9) = Market.readBytes liqMkt2Acct.data :=
        (Market.readBytes_eq_read_pre b (rfl : b.nonDup ⟨9, by decide⟩ = true)
          (Nat.le_of_eq hSz9.symm)).symm
      rw [← hPre]
      have hVm9 : SpanValid (b.dataPtr 9) Market.size :=
        (S.facts 9 (by decide)).spanValid (w := Market.size) (by
          change Market.size.toNat ≤ liqMkt2Acct.data.size
          rw [hM2Sz]
          exact Nat.le_refl _)
      have hDisj09 := b.lift_disj_data (i := ⟨0, by decide⟩) (j := ⟨9, by decide⟩) (by decide)
        rfl rfl (szI := Dex.size) (szJ := Market.size)
        (by change Dex.size.toNat ≤ liq1DexAcct.data.size
            omega)
        (by change Market.size.toNat ≤ liqMkt2Acct.data.size
            omega)
      have hDisj19 := b.lift_disj_data (i := ⟨1, by decide⟩) (j := ⟨9, by decide⟩) (by decide)
        rfl rfl (szI := Market.size) (szJ := Market.size)
        (by change Market.size.toNat ≤ mkLiq1MktAcct.data.size
            omega)
        (by change Market.size.toNat ≤ liqMkt2Acct.data.size
            omega)
      have hDisj29 := b.lift_disj_data (i := ⟨2, by decide⟩) (j := ⟨9, by decide⟩) (by decide)
        rfl rfl (szI := PflOff.size) (szJ := Market.size)
        (by change PflOff.size.toNat ≤ liq1Pfl2LegAcct.data.size
            omega)
        (by change Market.size.toNat ≤ liqMkt2Acct.data.size
            omega)
      exact Market.read_eq_of_mem_agree hVm9 fun x hx => (hCtxFc.w x fun hW => hW.elim
        (fun hSt => by
          have := hVm9.1
          unfold inSpan at hx
          omega)
        (fun hWall => by
          rcases wall_sub hPf (i := 0) (by decide) hWall with hD | hM | hP
          · exact not_inSpan_of_spansDisjoint hDisj09 hx hD
          · exact not_inSpan_of_spansDisjoint hDisj19 hx hM
          · exact not_inSpan_of_spansDisjoint hDisj29 hx hP)).symm
    have hLegNe0 : ∀ j : UInt64, 1 ≤ j.toNat → j.toNat < 8 →
        Leg.read sFc (legPtrAt (b.dataPtr 2) j) = legAt liq1Pfl2LegAcct.data j.toNat := by
      intro j hj1 hj8
      have hEq := wall_leg_ne0_eq hPf hPf.vp.1 hCtxFc.w j hj1 hj8
      have hRd := (legAt_eq_read_pre_gen b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP hj8).symm
      have hJ : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
      rw [hJ] at hRd
      exact hEq.trans hRd
    have hVer0 := liq_verify_leg0_fresh S (by decide) rfl rfl rfl rfl rfl hSzD hSzM hSzP hCtxFc
      hFc0 hFc1 hFc2 hArr0 hMMag hMark hMLast hMImB hMMmB hMMinMm hMOiL hMRawL hMKL
      hFL1Side hFL1Mkt hFL1Raw hFL1Ek hFL1Bk hL1Mm hL1Im (Or.inl ⟨rfl, rfl, rfl⟩)
    have hVer1 : verifyLegMktFresh (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 1) fc 2 false sFc = .ok () sFc := by
      have hL1Rd := hLegNe0 1 (by decide) (by decide)
      have hVerA := verifyLegFreshAgainstMkt_gen_fwd (p := b.dataPtr 2) (lp := legPtrAt (b.dataPtr 2) 1)
        (mkt := b.slotPtr 9) (pidPtr := b.progIdPtr) (s := sFc)
        (oiVal := 2_000_000) (rawB := 500_000) (expMm := 250_000)
        (by rw [hK9.2.2.1, hPid]
            exact (S.facts 9 (by decide)).owned rfl)
        (by rw [hK9.2.2.2, (S.facts 9 (by decide)).dataLen]
            change UInt64.ofNat liqMkt2Acct.data.size = Market.size
            rw [hM2Sz]
            rfl)
        (by change (Market.read sFc (b.dataPtr 9)).magic = _
            rw [hM2Rd]
            exact hM2Mag)
        (by change (Market.read sFc (b.dataPtr 9)).lastOracleSlot = _
            rw [hM2Rd]
            exact hM2Last)
        (by change (Market.read sFc (b.dataPtr 9)).kLong = _
            rw [hM2Rd]
            exact hM2KL)
        (by change (Market.read sFc (b.dataPtr 9)).oiLong = _
            rw [hM2Rd]
            exact hM2OiL)
        (by change (Market.read sFc (b.dataPtr 9)).rawBasisLong = _
            rw [hM2Rd]
            exact hM2RawL)
        (by decide)
        (by change (Market.read sFc (b.dataPtr 9)).markPrice = _
            rw [hM2Rd]
            exact hM2Mark)
        (by change (Market.read sFc (b.dataPtr 9)).mmBps = _
            rw [hM2Rd]
            exact hM2MmB)
        (by change (Market.read sFc (b.dataPtr 9)).imBps = _
            rw [hM2Rd]
            exact hM2ImB)
        (by change (Market.read sFc (b.dataPtr 9)).minMm = _
            rw [hM2Rd]
            exact hM2MinMm)
        (by rw [hL1Rd]
            exact hL1Side)
        (by rw [hL1Rd]
            exact hL1Ek)
        (by rw [hL1Rd]
            exact hL1Bk)
        (by rw [hL1Rd]
            exact hL1Raw)
        (by rw [hL1Rd]
            exact hL1Mm1)
        (Or.inr (Or.inr ⟨rfl, rfl⟩))
      have hK1Key : readPubkey sFc (AccountView.keyPtr (b.slotPtr 1)) = liqMktK :=
        hK1.2.1.trans (S.facts 1 (by decide)).key
      have hK9Key : readPubkey sFc (AccountView.keyPtr (b.slotPtr 9)) = liqMkt2K :=
        hK9.2.1.trans (S.facts 9 (by decide)).key
      exact verifyLegMktFresh_trail0_fwd hFc0 hFc1 hFc2 hFc3 hFc4 hArr0
        (by have hLM : readPubkey sFc (legPtrAt (b.dataPtr 2) 1 + Leg.marketOff) = liqMkt2K := by
              have := (congrArg Leg.market hL1Rd).trans hL1Mkt
              simpa [Leg.read] using this
            rw [hK1Key, hLM]
            decide)
        (by rw [hK9.1]
            exact (b.slot_info (i := ⟨9, by decide⟩) rfl).2.2.1)
        (by have hLM : readPubkey sFc (legPtrAt (b.dataPtr 2) 1 + Leg.marketOff) = liqMkt2K := by
              have := (congrArg Leg.market hL1Rd).trans hL1Mkt
              simpa [Leg.read] using this
            rw [hK9Key, hLM])
        (fun e => by
          have := (b.slot_info (i := ⟨9, by decide⟩) rfl).1
          have : (0 : UInt64).toNat = 0 := rfl
          have : 0 < ACC_MEM_LO.toNat := by decide
          rw [e] at *
          omega)
        hVerA
    have hInact2 : ∀ j : UInt64, (2 : UInt64) ≤ j → j.toNat < 8 →
        (Leg.read sFc (legPtrAt (b.dataPtr 2) j)).active = 0 := fun j hj2 hj8 => by
      rw [hLegNe0 j (by
        have : (2 : UInt64).toNat = 2 := rfl
        have := UInt64.le_iff_toNat_le.mp hj2
        omega) hj8]
      have hCases : j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨
          j.toNat = 6 ∨ j.toNat = 7 := by
        have : (2 : UInt64).toNat = 2 := rfl
        have := UInt64.le_iff_toNat_le.mp hj2
        omega
      rcases hCases with h | h | h | h | h | h
      · rw [h]
        exact hA2
      · rw [h]
        exact hA3
      · rw [h]
        exact hA4
      · rw [h]
        exact hA5
      · rw [h]
        exact hA6
      · rw [h]
        exact hA7
    have h1N : (1 : UInt64).toNat = 1 := rfl
    refine ⟨freshLoop_two_fresh_fwd hFcNe
      (by rw [hCtxFc.rl]
          exact hFL1Act)
      (by rw [hCtxFc.rl]
          exact hFL1Side)
      (by rw [hCtxFc.rl]
          exact hFL1Sl) hVer0
      (by rw [hLegNe0 1 (by decide) (by decide), h1N]
          exact hL1Act)
      (by rw [hLegNe0 1 (by decide) (by decide), h1N]
          exact hL1Side)
      (by rw [hLegNe0 1 (by decide) (by decide), h1N]
          exact hL1Sl) hVer1 hInact2,
      1_000_000 + 250_000, Kernels.satAdd64 (Kernels.satAdd64 0 900_000) 250_000,
      sumPortfolioMmLoop_two_fwd
        (by rw [hCtxFc.rl, hFL1Act]
            decide)
        (by rw [hCtxFc.rl, hFL1Side]
            decide)
        (by rw [hCtxFc.rl]
            exact hL1Mm)
        (by rw [hLegNe0 1 (by decide) (by decide), h1N, hL1Act]
            decide)
        (by rw [hLegNe0 1 (by decide) (by decide), h1N, hL1Side]
            decide)
        (by rw [hLegNe0 1 (by decide) (by decide), h1N]
            exact hL1Mm1)
        (by decide) hInact2,
      sumPortfolioEqLoop_two_zeroPnl_fwd
        (by rw [hCtxFc.rl, hFL1Act]
            decide)
        (by rw [hCtxFc.rl, hFL1Side]
            decide)
        (by rw [hCtxFc.rl]
            exact hFL1Bk)
        (by rw [hCtxFc.rl]
            exact hL1Lk)
        (by rw [hCtxFc.rl]
            exact hFL1Pnl)
        (by rw [hLegNe0 1 (by decide) (by decide), h1N, hL1Act]
            decide)
        (by rw [hLegNe0 1 (by decide) (by decide), h1N, hL1Side]
            decide)
        (by rw [hLegNe0 1 (by decide) (by decide), h1N]
            exact hL1Bk)
        (by rw [hLegNe0 1 (by decide) (by decide), h1N]
            exact hL1Lk1)
        (by rw [hLegNe0 1 (by decide) (by decide), h1N]
            exact hL1Pnl1) hInact2,
      by decide⟩
  have hNdF : ∀ i : Fin liq1MetasF.length, i.val < 9 → S.slots.nonDup i = true := by
    intro i hi
    have hCases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
    rcases hCases with h | h | h | h | h | h | h | h | h
    · exact (Fin.ext h : i = ⟨0, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨1, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨2, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨3, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨4, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨5, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨6, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨7, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨8, by decide⟩) ▸ rfl
  obtain ⟨sPost, hD, hM, hVb, hRaw, _, hTak⟩ :=
    liq1_full_arm_exec_gen liq1Pfl2LegAcct liqTakPflAcct S (by decide)
      (by rw [TxSlotBundle.specs, txAccSpecs_length]) rfl hNdF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hSzP hSzT hPMag hPDex
      hAct0 hSide0 hMid0 hMkt0 hRaw0 hEk0 hPnl0
      (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) liq1_spl_facts_full
      liq1F_sf0 hH1Cap hH1TotLk hL1Lk hL1Mm hFL1Pnl hFreshF
      (by have hS1 : (900_000 : UInt64) - 200_000 = 700_000 := rfl
          have hS2 : (1_150_000 : UInt64) - 200_000 = 950_000 := rfl
          rw [hS1, hS2]
          exact liq1F_sf3)
      hDeb0 rfl rfl hTMag hTDex hTOwn
      (fun j hj => hTZero ⟨j, hj⟩) liq1_sf1 liq1_sf2_full liq1LT4_full_vals
  exact ⟨sPost, hD, hM, hVb, hRaw, hTak⟩

theorem liq1Cap_exec (S : LocalTxSetup liq1ChainCap liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid) :
    let b := S.slots
    ∃ sPost,
      Percolator.Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      MemStackOr b.sPre sPost
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) ∧
      (Dex.read sPost (b.dataPtr 0)).vaultBalance = 5_800_000 ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis = 0 := by
  let b := S.slots
  obtain ⟨hSzP, hPMag, hPDex, hAct0, hSide0, hMid0, hMkt0, hRaw0, hEk0, hPnl0,
    hH1Cap, hH1TotLk, hL1Lk, hL1Mm, hL1Im, hA1, hA2, hA3, hA4, hA5, hA6, hA7, _⟩ := liq1Cap_props
  obtain ⟨hCL1Act, hCL1Side, hCL1Mkt, hCL1Raw, hCL1Ek, hCL1Bk, hCL1Sl, hCL1Pnl, hDeb0⟩ := liq1CapL1_extra
  obtain ⟨hSzD, hSzM, _, hSzT, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hTMag, hTDex, hTOwn, _, hTZero⟩ := liq1_data_props
  obtain ⟨_, hMMag, _, _, _, hMark, hMLast, _, hMImB, hMMmB, _, hMOiL, hMRawL, hMKL, _, hMMinMm⟩ :=
    liq1_mkt_props
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  have hFreshCap : ∀ {sFc : SvmState} {fc : Ptr},
      Ctx b.sPre sFc (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        liq1D0 liq1M0 liq1CapH1 liq1CapL1 →
      fc ≠ 0 →
      sFc.readU64 (fc + FreshCtx.progIdOff) = b.progIdPtr →
      sFc.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 →
      sFc.readU64 (fc + FreshCtx.nArrOff) = 1 →
      sFc.readU64 (fc + FreshCtx.trailStartOff) = 0 →
      sFc.readU64 (fc + FreshCtx.trailCntOff) = 0 →
      sFc.readU64 (fc + 40) = b.slotPtr 1 →
      checkAllLegsFreshLoop (b.dataPtr 2) fc 2 0 false sFc = .ok () sFc ∧
      ∃ totMm portEq,
        sumPortfolioMmLoop (b.dataPtr 2) 0 0 sFc = .ok totMm sFc ∧
        sumPortfolioEqLoop (b.dataPtr 2) fc 2 0 0 sFc = .ok portEq sFc ∧
        portEq < totMm := by
    intro sFc fc hCtxFc hFcNe hFc0 hFc1 hFc2 _ _ hArr0
    have hVer0 := liq_verify_leg0_fresh S (by decide) rfl rfl rfl rfl rfl hSzD hSzM hSzP hCtxFc
      hFc0 hFc1 hFc2 hArr0 hMMag hMark hMLast hMImB hMMmB hMMinMm hMOiL hMRawL hMKL
      hCL1Side hCL1Mkt hCL1Raw hCL1Ek hCL1Bk hL1Mm hL1Im (Or.inl ⟨rfl, rfl, rfl⟩)
    have hInact1 : ∀ j : UInt64, (1 : UInt64) ≤ j → j.toNat < 8 →
        (Leg.read sFc (legPtrAt (b.dataPtr 2) j)).active = 0 := fun j hj1 hj8 => by
      have hEq := wall_leg_ne0_eq hPf hPf.vp.1 hCtxFc.w j (UInt64.le_iff_toNat_le.mp hj1) hj8
      have hRd := (legAt_eq_read_pre_gen b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP hj8).symm
      have hJ : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
      rw [hJ] at hRd
      rw [hEq, hRd]
      have h1 : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj1
      have hCases : j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨
          j.toNat = 6 ∨ j.toNat = 7 := by omega
      rcases hCases with h | h | h | h | h | h | h
      · rw [h]
        exact hA1
      · rw [h]
        exact hA2
      · rw [h]
        exact hA3
      · rw [h]
        exact hA4
      · rw [h]
        exact hA5
      · rw [h]
        exact hA6
      · rw [h]
        exact hA7
    refine ⟨freshLoop_one_fresh_fwd hFcNe
      (by rw [hCtxFc.rl]
          exact hCL1Sl)
      (fun h => absurd h (by decide)) hVer0 hInact1,
      1_000_000, Kernels.satAdd64 0 100_000,
      sumPortfolioMmLoop_one_fwd
        (by rw [hCtxFc.rl, hCL1Act]
            decide)
        (by rw [hCtxFc.rl, hCL1Side]
            decide)
        (by rw [hCtxFc.rl]
            exact hL1Mm) hInact1,
      sumPortfolioEqLoop_one_zeroPnl_fwd
        (by rw [hCtxFc.rl, hCL1Act]
            decide)
        (by rw [hCtxFc.rl, hCL1Side]
            decide)
        (by rw [hCtxFc.rl]
            exact hCL1Bk)
        (by rw [hCtxFc.rl]
            exact hL1Lk)
        (by rw [hCtxFc.rl]
            exact hCL1Pnl) hInact1,
      by decide⟩
  have hNdC : ∀ i : Fin liq1Metas.length, i.val < 9 → S.slots.nonDup i = true := by
    intro i _
    have hCases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by
      have := i.isLt
      change i.val < 9 at this
      omega
    rcases hCases with h | h | h | h | h | h | h | h | h
    · exact (Fin.ext h : i = ⟨0, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨1, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨2, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨3, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨4, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨5, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨6, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨7, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨8, by decide⟩) ▸ rfl
  obtain ⟨sPost, hD, hM, hVb, hRaw, _, _⟩ :=
    liq1_full_arm_exec_gen liq1CapPflAcct liqTakPflAcct S (by decide)
      (by rw [TxSlotBundle.specs, txAccSpecs_length]) rfl hNdC
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hSzP hSzT hPMag hPDex
      hAct0 hSide0 hMid0 hMkt0 hRaw0 hEk0 hPnl0
      (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) liq1_spl_facts_cap
      liq1Cap_sf0 hH1Cap hH1TotLk hL1Lk hL1Mm hCL1Pnl hFreshCap
      (by have hS0 : (100_000 : UInt64) - 100_000 = 0 := rfl
          rw [hS0]
          exact liq1Cap_sf3)
      hDeb0 rfl rfl hTMag hTDex hTOwn
      (fun j hj => hTZero ⟨j, hj⟩) liq1_sf1 liq1_sf2_full liq1LT4_full_vals
  exact ⟨sPost, hD, hM, hVb, hRaw⟩

theorem liq1Eq_exec (S : LocalTxSetup liq1ChainEq liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid) :
    let b := S.slots
    ∃ sPost,
      Percolator.Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      MemStackOr b.sPre sPost
        (fun x => b.inDirtyDataSlots [0, 1, 2, 7] x ∨ b.inDirtySlots [5, 3] x) ∧
      PortfolioHeader.read sPost (b.dataPtr 7) = liq1HTEq2 := by
  let b := S.slots
  obtain ⟨hSzD, hSzM, hSzP, _, _, _, _, hPMag, hPDex, _, _, _, _, hAct0, hSide0, _, hMid0, hMkt0,
    hRaw0, hEk0, hPnl0, _, _, _, _, hVicTail, _⟩ := liq1_data_props
  obtain ⟨hL1Side, hL1Raw, hL1Ek, hL1Bk, hL1Mm, hL1Im, hL1Sl, hL1Lk, hL1Pnl, hL1Mkt,
    hH1Cap, hH1TotLk⟩ := liq1_vic_props
  obtain ⟨_, hMMag, _, _, _, hMark, hMLast, _, hMImB, hMMmB, _, hMOiL, hMRawL, hMKL, _, hMMinMm⟩ :=
    liq1_mkt_props
  obtain ⟨hSzT, hTMag, hTDex, hTOwn, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, _⟩ := liq1Eq_props
  have hFeeL : ({ liq1L1 with lockedMm := 900_000 - 200_000 } : Leg) = liq1LFee 2_000_000 := by
    unfold liq1LFee liq1Fee
    dsimp only
    rw [hL1Lk]
    simp only [↓reduceIte]
  have hFeeH : ({ liq1H1 with totalLockedMm := 900_000 - 200_000 } : PortfolioHeader) =
      liq1HFee 2_000_000 := by
    unfold liq1HFee liq1Fee
    dsimp only
    rw [hH1TotLk]
    simp only [↓reduceIte]
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  have hFreshEq : ∀ {sFc : SvmState} {fc : Ptr},
      Ctx b.sPre sFc (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        liq1D0 liq1M0 liq1H1 liq1L1 →
      fc ≠ 0 →
      sFc.readU64 (fc + FreshCtx.progIdOff) = b.progIdPtr →
      sFc.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 →
      sFc.readU64 (fc + FreshCtx.nArrOff) = 1 →
      sFc.readU64 (fc + FreshCtx.trailStartOff) = 0 →
      sFc.readU64 (fc + FreshCtx.trailCntOff) = 0 →
      sFc.readU64 (fc + 40) = b.slotPtr 1 →
      checkAllLegsFreshLoop (b.dataPtr 2) fc 2 0 false sFc = .ok () sFc ∧
      ∃ totMm portEq,
        sumPortfolioMmLoop (b.dataPtr 2) 0 0 sFc = .ok totMm sFc ∧
        sumPortfolioEqLoop (b.dataPtr 2) fc 2 0 0 sFc = .ok portEq sFc ∧
        portEq < totMm := by
    intro sFc fc hCtxFc hFcNe hFc0 hFc1 hFc2 _ _ hArr0
    have hVer0 := liq_verify_leg0_fresh S (by decide) rfl rfl rfl rfl rfl hSzD hSzM hSzP hCtxFc
      hFc0 hFc1 hFc2 hArr0 hMMag hMark hMLast hMImB hMMmB hMMinMm hMOiL hMRawL hMKL
      hL1Side hL1Mkt hL1Raw hL1Ek hL1Bk hL1Mm hL1Im (Or.inl ⟨rfl, rfl, rfl⟩)
    have hInact1 : ∀ j : UInt64, (1 : UInt64) ≤ j → j.toNat < 8 →
        (Leg.read sFc (legPtrAt (b.dataPtr 2) j)).active = 0 := fun j hj1 hj8 => by
      have hEq := wall_leg_ne0_eq hPf hPf.vp.1 hCtxFc.w j (UInt64.le_iff_toNat_le.mp hj1) hj8
      have hRd := (legAt_eq_read_pre_gen b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP hj8).symm
      have hJ : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
      rw [hJ] at hRd
      rw [hEq, hRd]
      have h1 : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj1
      have hSub : j.toNat - 1 + 1 = j.toNat := by omega
      rw [← hSub]
      exact hVicTail ⟨j.toNat - 1, by omega⟩
    have hL1Act : liq1L1.active = 1 := by decide +kernel
    refine ⟨freshLoop_one_fresh_fwd hFcNe
      (by rw [hCtxFc.rl]
          exact hL1Sl)
      (fun h => absurd h (by decide)) hVer0 hInact1,
      1_000_000, Kernels.satAdd64 0 900_000,
      sumPortfolioMmLoop_one_fwd
        (by rw [hCtxFc.rl, hL1Act]
            decide)
        (by rw [hCtxFc.rl, hL1Side]
            decide)
        (by rw [hCtxFc.rl]
            exact hL1Mm) hInact1,
      sumPortfolioEqLoop_one_zeroPnl_fwd
        (by rw [hCtxFc.rl, hL1Act]
            decide)
        (by rw [hCtxFc.rl, hL1Side]
            decide)
        (by rw [hCtxFc.rl]
            exact hL1Bk)
        (by rw [hCtxFc.rl]
            exact hL1Lk)
        (by rw [hCtxFc.rl]
            exact hL1Pnl) hInact1,
      by decide⟩
  have hNdE : ∀ i : Fin liq1Metas.length, i.val < 9 → S.slots.nonDup i = true := by
    intro i _
    have hCases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by
      have := i.isLt
      change i.val < 9 at this
      omega
    rcases hCases with h | h | h | h | h | h | h | h | h
    · exact (Fin.ext h : i = ⟨0, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨1, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨2, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨3, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨4, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨5, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨6, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨7, by decide⟩) ▸ rfl
    · exact (Fin.ext h : i = ⟨8, by decide⟩) ▸ rfl
  obtain ⟨sPost, hD, hM, _, _, hHT, _⟩ :=
    liq1_full_arm_exec_gen liq1PflAcct liq1TakEqPflAcct S (by decide)
      (by rw [TxSlotBundle.specs, txAccSpecs_length]) rfl hNdE
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hSzP hSzT hPMag hPDex
      hAct0 hSide0 hMid0 hMkt0 hRaw0 hEk0 hPnl0
      (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) liq1_spl_facts_full
      liq1_sf0 hH1Cap hH1TotLk hL1Lk hL1Mm hL1Pnl hFreshEq
      (by change SyncFits (debitLeg ({ liq1L1 with lockedMm := 900_000 - 200_000 } : Leg) 2_000_000)
            liq1M1 ({ liq1H1 with totalLockedMm := 900_000 - 200_000 } : PortfolioHeader)
          rw [hFeeL, hFeeH]
          exact liq1_sf3_full)
      liq1Eq_deb_eq liq1Eq_lt0_eq liq1Eq_lt2_eq hTMag hTDex hTOwn
      (fun j hj => by
        have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hT0
        · exact hT1
        · exact hT2
        · exact hT3
        · exact hT4
        · exact hT5
        · exact hT6
        · exact hT7)
      liq1Eq_sf1 liq1Eq_sf2 liq1Eq_lt4_vals
  exact ⟨sPost, hD, hM, hHT⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
