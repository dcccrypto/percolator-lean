import Percolator.Core.Proofs.LiquidateDslModes
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslHealthyReject

Kernel-pure reject proof for Op 12 (`IxOp.liquidate`) covering all three freshness and health
guard arms directly over compiled `Percolator.Core.dispatch`:
- error `106` (`PErr.oracleStale`): `m0.lastOracleSlot + m0.maxStaleness < c.slot`,
- error `122` (`PErr.stalePortfolioLeg`): active non-flat leg on another market with
  `lastRefreshSlot ≠ c.slot`,
- error `116` (`PErr.positionHealthy`): non-bankrupt settled victim with portfolio-wide
  maintenance coverage (`capital + Σ_k (lockedMm_k + creditedLegPnl_k) ≥ totalMm`).
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Proofs.LiqHelpers

theorem liquidateRejectsHealthyOrStale_proved : LiquidateRejectsHealthyOrStale := by
  intro c pid dex mkt pfl liqTok mint vault tok rest sg ix
  dsimp only
  intro hB hPos hOp hCond
  have hFalse : coreOk c pid (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix = false := by
    cases hOk : coreOk c pid (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨sPost, hRun⟩ := coreOk_true_iff_op12.mp hOk
      have hH := dispatch_op12 hB hOp hRun
      obtain ⟨M⟩ := peel_to_mode hB hH
      let b := M.P.b
      let mData := b.dataPtr 1
      let fData := b.dataPtr 2
      have hKey1 : b.key 1 = mkt.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        rfl
      have hKey2 : b.key 2 = pfl.key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        rfl
      have hM0Read : Market.read b.sPre mData = Market.readBytes (c.acctOrEmpty mkt.key).data := by
        rw [← hKey1]
        exact read_mkt_pre b (M.P.nd 1) M.P.hSz1
      have hP0Read : PortfolioHeader.read b.sPre fData =
          PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data := by
        rw [← hKey2]
        exact (PortfolioHeader.readBytes_eq_read_pre b (M.P.nd 2) (by
          rw [M.P.hSz2]
          decide)).symm
      have hData2Pre : ∀ i < (b.acct 2).data.size,
          byteArrayRead (b.acct 2).data i = b.sPre.mem (fData + UInt64.ofNat i) :=
        fun i hi => ((b.slot_info (M.P.nd 2)).2.2.2.2.2.2.2.2.2 i hi).symm
      have hLegPreRead (k : Nat) (hk : k < 8) :
          legAt (c.acctOrEmpty pfl.key).data k = Leg.read b.sPre (legPtrAt fData (UInt64.ofNat k)) := by
        have hAc2 : c.acctOrEmpty pfl.key = b.acct 2 := by
          unfold TxSlotBundle.acct
          rw [hKey2]
        rw [hAc2]
        exact legAt_eq_legRead M.pf.vp M.P.hSz2 hData2Pre hk
      rcases hCond with hStaleOrac | hStaleLeg | hHealthy
      · have hFresh := M.hOracleFresh
        rw [hM0Read] at hFresh
        omega
      · obtain ⟨k, hk, hActK, hSideK, hMidNe, hSlotNe⟩ := hStaleLeg
        have hMl : MAX_LEGS.toNat = 8 := by decide
        have hk8 : k < 8 := by omega
        have hkU : (UInt64.ofNat k).toNat < 8 := by
          rw [UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64
                                            omega)]
          omega
        rw [hLegPreRead k hk8] at hActK hSideK hMidNe hSlotNe
        have hNeIdx : UInt64.ofNat k ≠ M.slotIdx := by
          intro hEq
          rw [hEq] at hMidNe
          exact hMidNe (M.hLegPre.2.1.trans (congrArg Market.marketId hM0Read))
        have hOth := M.hOtherLegsM (UInt64.ofNat k) hkU hNeIdx
        have hFr := M.hFreshM (UInt64.ofNat k) hkU hNeIdx (hOth.symm ▸ hActK) (hOth.symm ▸ hSideK)
        rw [hOth, M.hCurSlot] at hFr
        exact hSlotNe hFr
      · have hj8 : M.slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp M.hi
        have hSlotEq : UInt64.ofNat M.slotIdx.toNat = M.slotIdx := UInt64.ofNat_toNat
        have hJ := hHealthy M.slotIdx.toNat (UInt64.lt_iff_toNat_lt.mp M.hi)
        have hPflKey : M.P.pfl.key = pfl.key := by
          have hMs := M.P.hMs
          simp only [List.cons.injEq] at hMs
          exact congrArg TxAccMeta.key hMs.2.2.1.symm
        rw [hLegPreRead M.slotIdx.toNat hj8, hSlotEq, ← hM0Read, ← hP0Read] at hJ
        obtain ⟨hLossLe, hPortGe⟩ := hJ M.hLegPre.1 M.hLegPre.2.1
          (M.hLegPre.2.2.2 ▸ M.hSideNe) (M.hLegPre.2.2.1 ▸ M.hRawBPos)
        by_cases hSf0 : M.shortfall = 0
        · have hLt := (M.hHealth.2.2 hSf0).2
          rw [hPflKey] at hLt
          rw [M.hLegPre.2.2.1, M.hLegPre.2.2.2] at hPortGe
          exact absurd hLt (Nat.not_lt_of_ge hPortGe)
        · have hSfPos : 0 < M.shortfall := UInt64.lt_iff_toNat_lt.mpr (by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            have : M.shortfall.toNat ≠ 0 := fun e => hSf0 (UInt64.toNat_inj.mp e)
            omega)
          obtain ⟨hKLt, hSfNatPos, _⟩ := M.hHealth.2.1 hSfPos
          rw [ite_eq_left_iff.mpr (fun h => absurd hKLt h)] at hLossLe
          exact absurd (Nat.lt_of_sub_pos hSfNatPos) (Nat.not_lt_of_ge hLossLe)
  refine ⟨hFalse, ?_⟩
  unfold runCore executeChainTxn
  unfold coreOk at hFalse
  dsimp only at hFalse ⊢
  cases hD : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest) sg ix pid) with
  | ok _ _ =>
    rw [hD] at hFalse
    simp [Contract.succeeded] at hFalse
  | err _ _ => rfl

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
