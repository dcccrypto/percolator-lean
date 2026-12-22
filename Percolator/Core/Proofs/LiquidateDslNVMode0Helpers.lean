import Percolator.Core.Proofs.LiquidateDslNVSettle
import Percolator.Core.Proofs.LiquidateDslNVFixM0

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx Wall legLayout legLayout_ptr inFieldSpans_inSpan)
open Percolator.Verify.PromiseCoreKernelFwd
  (Synced SyncFits refHdr refLeg freeLegIfEmpty_fwd syncLegMargins_fwd
   debitLegRaw_fwd findLegLoop_fwd debitLeg debitMkt clock_eq leg_in_pfl so64 soSp)
open Percolator.Core.Proofs.LiqHelpers

/-! ## Mode 0 H2 Forward Helpers (Buffer-First Settle, Generic Freshness, Prop-ADL & F-04) -/

theorem settle_mode0_buf_fwd {d m p : Ptr} (pf : PFrame d m p)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {raw0 sf : UInt64}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L) (room : StackRoom s 40)
    (hCase : (raw0 = 2_000_000 ∧ sf = 200_000) ∨ (raw0 = 1_500_000 ∧ sf = 150_000))
    (hSt : M.status = STATUS_ACTIVE) (hBuf : M.buffer = 500_000) (hFr : M.insFronted = 0)
    (hTotBuf : D.totalBuffer = 500_000) (hTotRes : D.totalResidual = 0)
    (hReal : M.realizedPool = 0) (hBad : M.cumBadDebtPaid = 0)
    (hK : M.kLong = K_ZERO) (hSide : L.side = SIDE_LONG) (hRaw : L.rawBasis = raw0)
    (hEk : L.entryK = K_ZERO + 1_000_000_000) (hPnl : L.posPnl = 0)
    (hCap : H.capital = 0) (hLock : L.lockedMm = 0)
    (hFit : SyncFits ({ L with entryK := K_ZERO } : Leg)
      ({ M with buffer := 500_000 - sf, cumBadDebtPaid := sf, realizedPool := sf } : Market) H) :
    let D1 : Dex := { D with totalBuffer := 500_000 - sf, totalResidual := sf }
    let M1 : Market := { M with buffer := 500_000 - sf, cumBadDebtPaid := sf, realizedPool := sf }
    let L1 : Leg := { L with entryK := K_ZERO }
    ∃ t, settleAndRefreshLeg d m p 0 2 true s = .ok sf t ∧ StackStep s t 40 ∧
      Ctx s0 t d m p (legPtrAt p 0) D1 M1 (refHdr H L1 M1) (refLeg H L1 M1 2) := by
  have f := pf.leg (i := 0) (by decide)
  let lp := legPtrAt p 0
  let s1 := s.writeU64 (m + Market.bufferOff) (500_000 - sf)
  have h1 := Market.read_after_set_buffer m (500_000 - sf) s s1 f.vm rfl
  have c1 := c.wM f (by decide) (by decide) (by rw [h1.1, c.rm]) h1.2
  let s2 := s1.writeU64 (d + Dex.totalBufferOff) (500_000 - sf)
  have h2 := Dex.read_after_set_totalBuffer d (500_000 - sf) s1 s2 f.vd rfl
  have c2 := c1.wD f (by decide) (by decide) (by rw [h2.1, c1.rd]) h2.2
  let s3 := s2.writeU64 (m + Market.cumBadDebtPaidOff) sf
  have h3 := Market.read_after_set_cumBadDebtPaid m sf s2 s3 f.vm rfl
  have c3 := c2.wM f (by decide) (by decide) (by rw [h3.1, c2.rm]) h3.2
  let s4 := s3.writeU64 (m + Market.realizedPoolOff) sf
  have h4 := Market.read_after_set_realizedPool m sf s3 s4 f.vm rfl
  have c4 := c3.wM f (by decide) (by decide) (by rw [h4.1, c3.rm]) h4.2
  let s5 := s4.writeU64 (d + Dex.totalResidualOff) sf
  have h5 := Dex.read_after_set_totalResidual d sf s4 s5 f.vd rfl
  have c5 := c4.wD f (by decide) (by decide) (by rw [h5.1, c4.rd]) h5.2
  let s6 := s5.writeU64 (lp + Leg.entryKOff) K_ZERO
  have h6 := Leg.read_after_set_entryK lp K_ZERO s5 s6 f.vl rfl
  have c6 := c5.wL f (by decide) (by decide) (by rw [h6.1, c5.rl]) h6.2
  let s7 := s6.writeU64 (lp + Leg.posPnlOff) 0
  have h7 := Leg.read_after_set_posPnl lp 0 s6 s7 f.vl rfl
  have hL7Eq : Leg.read s7 lp = ({ L with entryK := K_ZERO } : Leg) := by
    rw [h7.1, c6.rl]
    cases L
    dsimp only at hPnl
    subst hPnl
    rfl
  have c7 := c6.wL f (by decide) (by decide) hL7Eq h7.2
  have hRoom7 : StackRoom s7 40 := room
  obtain ⟨t, hSync, sy⟩ := syncLegMargins_fwd pf (i := 0) (by decide) 2 c7 hRoom7 hFit
  have hLoss : Kernels.mulDiv64CeilSat raw0 ((K_ZERO + 1_000_000_000) - K_ZERO)
      (POS_SCALE * K_SCALE) s = .ok sf s := by
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold Kernels.mulDiv64CeilSat
      have hMd : Math.mulDiv64 2_000_000 ((K_ZERO + 1_000_000_000) - K_ZERO)
          (POS_SCALE * K_SCALE) s = .ok 200_000 s :=
        (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
      rw [ite_eq_right (by decide), bind_ok hMd, ite_eq_right (by decide),
        ite_eq_left (by decide), ite_eq_left (by decide)]
      rfl
    · unfold Kernels.mulDiv64CeilSat
      have hMd : Math.mulDiv64 1_500_000 ((K_ZERO + 1_000_000_000) - K_ZERO)
          (POS_SCALE * K_SCALE) s = .ok 150_000 s :=
        (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
      rw [ite_eq_right (by decide), bind_ok hMd, ite_eq_right (by decide),
        ite_eq_left (by decide), ite_eq_left (by decide)]
      rfl
  have hSubBuf : (Market.sub_buffer m sf) s = .ok (500_000 - sf) s1 := by
    have hR : s.readU64 (m + Market.bufferOff) = 500_000 := by
      have := (congrArg Market.buffer c.rm).trans hBuf
      simpa [Market.read] using this
    unfold Market.sub_buffer subU64At
    change (loadU64 m Market.bufferOff >>= fun v =>
      checkedSub64 v sf >>= fun r => storeU64 m Market.bufferOff r >>= fun _ => pure r) s = _
    have gB : loadU64 m Market.bufferOff s = .ok 500_000 s := by
      change SvmStep.ok (s.readU64 (m + Market.bufferOff)) s = _
      rw [hR]
    rw [bind_ok gB]
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hSub : (checkedSub64 500_000 200_000) s = .ok (500_000 - 200_000) s :=
        (checkedSub64_ok_iff ..).mpr ⟨by decide, rfl, by decide, rfl⟩
      rw [bind_ok hSub]
      rfl
    · have hSub : (checkedSub64 500_000 150_000) s = .ok (500_000 - 150_000) s :=
        (checkedSub64_ok_iff ..).mpr ⟨by decide, rfl, by decide, rfl⟩
      rw [bind_ok hSub]
      rfl
  have hSubTotBuf : (Dex.sub_totalBuffer d sf) s1 = .ok (500_000 - sf) s2 := by
    have hR : s1.readU64 (d + Dex.totalBufferOff) = 500_000 := by
      have := (congrArg Dex.totalBuffer c1.rd).trans hTotBuf
      simpa [Dex.read] using this
    unfold Dex.sub_totalBuffer subU64At
    change (loadU64 d Dex.totalBufferOff >>= fun v =>
      checkedSub64 v sf >>= fun r => storeU64 d Dex.totalBufferOff r >>= fun _ => pure r) s1 = _
    have gB : loadU64 d Dex.totalBufferOff s1 = .ok 500_000 s1 := by
      change SvmStep.ok (s1.readU64 (d + Dex.totalBufferOff)) s1 = _
      rw [hR]
    rw [bind_ok gB]
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hSub : (checkedSub64 500_000 200_000) s1 = .ok (500_000 - 200_000) s1 :=
        (checkedSub64_ok_iff ..).mpr ⟨by decide, rfl, by decide, rfl⟩
      rw [bind_ok hSub]
      rfl
    · have hSub : (checkedSub64 500_000 150_000) s1 = .ok (500_000 - 150_000) s1 :=
        (checkedSub64_ok_iff ..).mpr ⟨by decide, rfl, by decide, rfl⟩
      rw [bind_ok hSub]
      rfl
  have hAddReal : (Market.add_realizedPool m sf) s3 = .ok sf s4 := by
    have hR : s3.readU64 (m + Market.realizedPoolOff) = 0 := by
      have := (congrArg Market.realizedPool c3.rm).trans hReal
      simpa [Market.read] using this
    unfold Market.add_realizedPool addU64AtErr
    change (loadU64 m Market.realizedPoolOff >>= fun v =>
      checkedAdd64 v sf >>= fun r => storeU64 m Market.realizedPoolOff r >>= fun _ => pure r) s3 = _
    have gB : loadU64 m Market.realizedPoolOff s3 = .ok 0 s3 := by
      change SvmStep.ok (s3.readU64 (m + Market.realizedPoolOff)) s3 = _
      rw [hR]
    rw [bind_ok gB]
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hAdd : (checkedAdd64 0 200_000) s3 = .ok 200_000 s3 :=
        checkedAdd64_succeeds 0 200_000 s3 (by decide)
      rw [bind_ok hAdd]
      rfl
    · have hAdd : (checkedAdd64 0 150_000) s3 = .ok 150_000 s3 :=
        checkedAdd64_succeeds 0 150_000 s3 (by decide)
      rw [bind_ok hAdd]
      rfl
  have hAddTotRes : (Dex.add_totalResidual d sf) s4 = .ok sf s5 := by
    have hR : s4.readU64 (d + Dex.totalResidualOff) = 0 := by
      have := (congrArg Dex.totalResidual c4.rd).trans hTotRes
      simpa [Dex.read] using this
    unfold Dex.add_totalResidual addU64AtErr
    change (loadU64 d Dex.totalResidualOff >>= fun v =>
      checkedAdd64 v sf >>= fun r => storeU64 d Dex.totalResidualOff r >>= fun _ => pure r) s4 = _
    have gB : loadU64 d Dex.totalResidualOff s4 = .ok 0 s4 := by
      change SvmStep.ok (s4.readU64 (d + Dex.totalResidualOff)) s4 = _
      rw [hR]
    rw [bind_ok gB]
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hAdd : (checkedAdd64 0 200_000) s4 = .ok 200_000 s4 :=
        checkedAdd64_succeeds 0 200_000 s4 (by decide)
      rw [bind_ok hAdd]
      rfl
    · have hAdd : (checkedAdd64 0 150_000) s4 = .ok 150_000 s4 :=
        checkedAdd64_succeeds 0 150_000 s4 (by decide)
      rw [bind_ok hAdd]
      rfl
  have hCr : creditMarketFromLoser d m sf s3 = .ok () s5 := by
    unfold creditMarketFromLoser
    have gFr : Market.get_insFronted m s3 = .ok 0 s3 := by
      change SvmStep.ok (Market.read s3 m).insFronted s3 = _
      rw [c3.rm]
      exact congrArg (SvmStep.ok · s3) hFr
    rw [bind_ok gFr]
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [ite_eq_right (by decide)]
      dsimp only
      have h1 : (200_000 : UInt64) - (if (200_000 : UInt64) < 0 then 200_000 else 0) = 200_000 := by decide
      rw [ite_eq_left (by decide), h1, bind_ok hAddReal, bind_ok hAddTotRes]
      rfl
    · rw [ite_eq_right (by decide)]
      dsimp only
      have h1 : (150_000 : UInt64) - (if (150_000 : UInt64) < 0 then 150_000 else 0) = 150_000 := by decide
      rw [ite_eq_left (by decide), h1, bind_ok hAddReal, bind_ok hAddTotRes]
      rfl
  have hWr : writeOffShortfall d m sf true s = .ok sf s5 := by
    unfold writeOffShortfall
    have gBuf : Market.get_buffer m s = .ok 500_000 s := by
      change SvmStep.ok (Market.read s m).buffer s = _
      rw [c.rm, hBuf]
    have gBad : Market.get_cumBadDebtPaid m s2 = .ok 0 s2 := by
      change SvmStep.ok (Market.read s2 m).cumBadDebtPaid s2 = _
      rw [c2.rm, hBad]
    have hSetBad : Market.set_cumBadDebtPaid m (0 + sf) s2 = .ok () s3 := by
      rw [UInt64.zero_add]
      rfl
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hLt : (200_000 : UInt64) < 500_000 := by decide
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only
      rw [bind_ok gBuf, ite_eq_left (by decide)]
      simp only [hLt, ↓reduceIte]
      rw [bind_ok hSubBuf, bind_ok hSubTotBuf, bind_ok gBad, bind_ok hSetBad, bind_ok hCr]
      rfl
    · have hLt : (150_000 : UInt64) < 500_000 := by decide
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only
      rw [bind_ok gBuf, ite_eq_left (by decide)]
      simp only [hLt, ↓reduceIte]
      rw [bind_ok hSubBuf, bind_ok hSubTotBuf, bind_ok gBad, bind_ok hSetBad, bind_ok hCr]
      rfl
  have hFw : settleFirewallLoss d m p lp 0 sf true s = .ok (0, sf) s5 := by
    have gCap : PortfolioHeader.get_capital p s = .ok 0 s := by
      change SvmStep.ok (PortfolioHeader.read s p).capital s = _
      rw [c.rh, hCap]
    have gLk : Leg.get_lockedMm lp s = .ok 0 s := by
      change SvmStep.ok (Leg.read s lp).lockedMm s = _
      rw [c.rl, hLock]
    unfold settleFirewallLoss
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hNotLt : ¬ ((200_000 : UInt64) < 0) := by decide
      rw [ite_eq_right (by decide)]
      dsimp only
      rw [bind_ok gCap]
      simp only [hNotLt, ↓reduceIte, UInt64.sub_zero]
      rw [ite_eq_right (by decide), bind_ok gLk]
      simp only [hNotLt, ↓reduceIte, UInt64.sub_zero, UInt64.add_zero]
      rw [ite_eq_right (by decide)]
      rw [bind_ok hWr, ite_eq_right (by decide)]
      rfl
    · have hNotLt : ¬ ((150_000 : UInt64) < 0) := by decide
      rw [ite_eq_right (by decide)]
      dsimp only
      rw [bind_ok gCap]
      simp only [hNotLt, ↓reduceIte, UInt64.sub_zero]
      rw [ite_eq_right (by decide), bind_ok gLk]
      simp only [hNotLt, ↓reduceIte, UInt64.sub_zero, UInt64.add_zero]
      rw [ite_eq_right (by decide)]
      rw [bind_ok hWr, ite_eq_right (by decide)]
      rfl
  have hRun : settleAndRefreshLeg d m p 0 2 true s = .ok sf t := by
    unfold settleAndRefreshLeg
    have gSide : Leg.get_side lp s = .ok SIDE_LONG s := by
      change SvmStep.ok (Leg.read s lp).side s = _
      rw [c.rl, hSide]
    have gRaw : Leg.get_rawBasis lp s = .ok raw0 s := by
      change SvmStep.ok (Leg.read s lp).rawBasis s = _
      rw [c.rl, hRaw]
    have gPnl : Leg.get_posPnl lp s = .ok 0 s := by
      change SvmStep.ok (Leg.read s lp).posPnl s = _
      rw [c.rl, hPnl]
    have gK : loadU64 m Market.kLongOff s = .ok K_ZERO s := by
      change SvmStep.ok (Market.read s m).kLong s = _
      rw [c.rm, hK]
    have gEk : Leg.get_entryK lp s = .ok (K_ZERO + 1_000_000_000) s := by
      change SvmStep.ok (Leg.read s lp).entryK s = _
      rw [c.rl, hEk]
    have gSt5 : Market.get_status m s5 = .ok STATUS_ACTIVE s5 := by
      change SvmStep.ok (Market.read s5 m).status s5 = _
      rw [c5.rm]
      exact congrArg (SvmStep.ok · s5) hSt
    have gBuf5 : Market.get_buffer m s5 = .ok (500_000 - sf) s5 := by
      change SvmStep.ok (Market.read s5 m).buffer s5 = _
      rw [c5.rm]
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      rw [bind_ok gSide, bind_ok gRaw, bind_ok gPnl, ite_eq_left (by decide),
        ite_eq_left (by decide), bind_ok gK, bind_ok gEk,
        ite_eq_right (by decide), ite_eq_left (by decide),
        bind_ok hLoss, bind_ok hFw]
      dsimp only
      rw [ite_eq_left (by decide), bind_ok gSt5, bind_ok gBuf5, ite_eq_right (by decide)]
      refine (bind_ok_iff ..).mpr ⟨(), s6, rfl,
        (bind_ok_iff ..).mpr ⟨0, s6, rfl, (bind_ok_iff ..).mpr ⟨(), s7, rfl, ?_⟩⟩⟩
      rw [bind_ok hSync]
      rfl
  exact ⟨t, hRun, sy.ref.1, sy.ref.2⟩

theorem verifyLegFreshAgainstMkt_gen_fwd {p lp mkt pidPtr : Ptr} {s : SvmState}
    {oiVal rawB expMm : UInt64}
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s pidPtr)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hMag : (Market.read s (AccountView.dataPtr mkt)).magic = MAGIC_MARKET)
    (hLast : (Market.read s (AccountView.dataPtr mkt)).lastOracleSlot = 1)
    (hK : (Market.read s (AccountView.dataPtr mkt)).kLong = K_ZERO)
    (hOi : (Market.read s (AccountView.dataPtr mkt)).oiLong = oiVal)
    (hRaw : (Market.read s (AccountView.dataPtr mkt)).rawBasisLong = oiVal)
    (hOiPos : 0 < oiVal.toNat)
    (hMark : (Market.read s (AccountView.dataPtr mkt)).markPrice = 10_000_000)
    (hMmBps : (Market.read s (AccountView.dataPtr mkt)).mmBps = 500)
    (hImBps : (Market.read s (AccountView.dataPtr mkt)).imBps = 1000)
    (hMinMm : (Market.read s (AccountView.dataPtr mkt)).minMm = 100)
    (hSide : (Leg.read s lp).side = SIDE_LONG)
    (hEk : (Leg.read s lp).entryK = K_ZERO)
    (hBk : (Leg.read s lp).bankruptMark = 0)
    (hLegRaw : (Leg.read s lp).rawBasis = rawB)
    (hLegMm : (Leg.read s lp).cachedMm = expMm)
    (hVals : (rawB = 2_000_000 ∧ expMm = 1_000_000) ∨
      (rawB = 1_500_000 ∧ expMm = 750_000) ∨
      (rawB = 500_000 ∧ expMm = 250_000)) :
    verifyLegFreshAgainstMkt p lp mkt pidPtr 2 false s = .ok () s := by
  let mData := AccountView.dataPtr mkt
  have hOiNe0 : (oiVal == 0) = false := beq_false_of_ne (by
    intro e
    rw [e] at hOiPos
    exact Nat.lt_irrefl 0 hOiPos)
  have hEff : effQtyCeil rawB oiVal oiVal s = .ok rawB s := by
    unfold effQtyCeil
    rw [ite_eq_right (by simp [hOiNe0]), ite_eq_left (by simp)]
    rfl
  have hMmCalc : computeMarginWithAdlFloor rawB oiVal oiVal 10_000_000 500 100 s = .ok expMm s := by
    unfold computeMarginWithAdlFloor computeMarginReq adlDustMargin
    rcases hVals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hN : Math.mulDiv64Ceil 2_000_000 10_000_000 POS_SCALE s = .ok 20_000_000 s := by
        unfold Math.mulDiv64Ceil
        have hM : Math.mulDiv64 2_000_000 10_000_000 POS_SCALE s = .ok 20_000_000 s :=
          (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
        rw [bind_ok (require_succeeds _ _ s (by decide)), ite_eq_right (by decide),
          bind_ok hM, ite_eq_left (by decide), ite_eq_left (by decide)]
        rfl
      have hG : Math.mulDiv64Ceil 20_000_000 500 BPS_DEN s = .ok 1_000_000 s := by
        unfold Math.mulDiv64Ceil
        have hM : Math.mulDiv64 20_000_000 500 BPS_DEN s = .ok 1_000_000 s :=
          (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
        rw [bind_ok (require_succeeds _ _ s (by decide)), ite_eq_right (by decide),
          bind_ok hM, ite_eq_left (by decide), ite_eq_left (by decide)]
        rfl
      have hReq : (Math.mulDiv64Ceil 2_000_000 10_000_000 POS_SCALE >>=
          fun n => Math.mulDiv64Ceil n 500 BPS_DEN) s = .ok 1_000_000 s := by
        rw [bind_ok hN]
        exact hG
      rw [ite_eq_right (by decide), ite_eq_right (by decide), bind_ok hReq,
        ite_eq_left (by simp), bind_ok (checkedAdd64_succeeds 1_000_000 0 s (by decide)),
        ite_eq_right (by decide)]
      rfl
    · have hN : Math.mulDiv64Ceil 1_500_000 10_000_000 POS_SCALE s = .ok 15_000_000 s := by
        unfold Math.mulDiv64Ceil
        have hM : Math.mulDiv64 1_500_000 10_000_000 POS_SCALE s = .ok 15_000_000 s :=
          (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
        rw [bind_ok (require_succeeds _ _ s (by decide)), ite_eq_right (by decide),
          bind_ok hM, ite_eq_left (by decide), ite_eq_left (by decide)]
        rfl
      have hG : Math.mulDiv64Ceil 15_000_000 500 BPS_DEN s = .ok 750_000 s := by
        unfold Math.mulDiv64Ceil
        have hM : Math.mulDiv64 15_000_000 500 BPS_DEN s = .ok 750_000 s :=
          (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
        rw [bind_ok (require_succeeds _ _ s (by decide)), ite_eq_right (by decide),
          bind_ok hM, ite_eq_left (by decide), ite_eq_left (by decide)]
        rfl
      have hReq : (Math.mulDiv64Ceil 1_500_000 10_000_000 POS_SCALE >>=
          fun n => Math.mulDiv64Ceil n 500 BPS_DEN) s = .ok 750_000 s := by
        rw [bind_ok hN]
        exact hG
      rw [ite_eq_right (by decide), ite_eq_right (by decide), bind_ok hReq,
        ite_eq_left (by simp), bind_ok (checkedAdd64_succeeds 750_000 0 s (by decide)),
        ite_eq_right (by decide)]
      rfl
    · have hN : Math.mulDiv64Ceil 500_000 10_000_000 POS_SCALE s = .ok 5_000_000 s := by
        unfold Math.mulDiv64Ceil
        have hM : Math.mulDiv64 500_000 10_000_000 POS_SCALE s = .ok 5_000_000 s :=
          (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
        rw [bind_ok (require_succeeds _ _ s (by decide)), ite_eq_right (by decide),
          bind_ok hM, ite_eq_left (by decide), ite_eq_left (by decide)]
        rfl
      have hG : Math.mulDiv64Ceil 5_000_000 500 BPS_DEN s = .ok 250_000 s := by
        unfold Math.mulDiv64Ceil
        have hM : Math.mulDiv64 5_000_000 500 BPS_DEN s = .ok 250_000 s :=
          (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
        rw [bind_ok (require_succeeds _ _ s (by decide)), ite_eq_right (by decide),
          bind_ok hM, ite_eq_left (by decide), ite_eq_left (by decide)]
        rfl
      have hReq : (Math.mulDiv64Ceil 500_000 10_000_000 POS_SCALE >>=
          fun n => Math.mulDiv64Ceil n 500 BPS_DEN) s = .ok 250_000 s := by
        rw [bind_ok hN]
        exact hG
      rw [ite_eq_right (by decide), ite_eq_right (by decide), bind_ok hReq,
        ite_eq_left (by simp), bind_ok (checkedAdd64_succeeds 250_000 0 s (by decide)),
        ite_eq_right (by decide)]
      rfl
  have hReqOwn : requireKeyEq (AccountView.ownerPtr mkt) pidPtr Err.illegalOwner s = .ok () s := by
    unfold requireKeyEq
    have hPk : pubkeyEq (AccountView.ownerPtr mkt) pidPtr s = .ok true s :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simp [hOwn], rfl⟩
    rw [bind_ok hPk]
    rfl
  have gLen : AccountView.dataLen mkt s = .ok Market.size s := by
    change SvmStep.ok (s.readU64 (mkt + ABI.accDataLenOffset)) s = _
    rw [hLen]
  have gMag : Market.get_magic mData s = .ok MAGIC_MARKET s := by
    change SvmStep.ok (Market.read s mData).magic s = _
    rw [hMag]
  have gSide : Leg.get_side lp s = .ok SIDE_LONG s := by
    change SvmStep.ok (Leg.read s lp).side s = _
    rw [hSide]
  have gK : loadU64 mData Market.kLongOff s = .ok K_ZERO s := by
    change SvmStep.ok (Market.read s mData).kLong s = _
    rw [hK]
  have gEk : Leg.get_entryK lp s = .ok K_ZERO s := by
    change SvmStep.ok (Leg.read s lp).entryK s = _
    rw [hEk]
  have gBk : Leg.get_bankruptMark lp s = .ok 0 s := by
    change SvmStep.ok (Leg.read s lp).bankruptMark s = _
    rw [hBk]
  have gLast : Market.get_lastOracleSlot mData s = .ok 1 s := by
    change SvmStep.ok (Market.read s mData).lastOracleSlot s = _
    rw [hLast]
  have gRaw : Leg.get_rawBasis lp s = .ok rawB s := by
    change SvmStep.ok (Leg.read s lp).rawBasis s = _
    rw [hLegRaw]
  have gOi : loadU64 mData Market.oiLongOff s = .ok oiVal s := by
    change SvmStep.ok (Market.read s mData).oiLong s = _
    rw [hOi]
  have gRawS : loadU64 mData Market.rawBasisLongOff s = .ok oiVal s := by
    change SvmStep.ok (Market.read s mData).rawBasisLong s = _
    rw [hRaw]
  have gMark : Market.get_markPrice mData s = .ok 10_000_000 s := by
    change SvmStep.ok (Market.read s mData).markPrice s = _
    rw [hMark]
  have gMmB : Market.get_mmBps mData s = .ok 500 s := by
    change SvmStep.ok (Market.read s mData).mmBps s = _
    rw [hMmBps]
  have gMin : Market.get_minMm mData s = .ok 100 s := by
    change SvmStep.ok (Market.read s mData).minMm s = _
    rw [hMinMm]
  have gImB : Market.get_imBps mData s = .ok 1000 s := by
    change SvmStep.ok (Market.read s mData).imBps s = _
    rw [hImBps]
  have gCMm : Leg.get_cachedMm lp s = .ok expMm s := by
    change SvmStep.ok (Leg.read s lp).cachedMm s = _
    rw [hLegMm]
  unfold verifyLegFreshAgainstMkt
  rw [bind_ok hReqOwn, bind_ok gLen,
    bind_ok (require_succeeds _ _ s (by decide)), bind_ok gMag,
    bind_ok (require_succeeds _ _ s (by decide)), bind_ok gSide, ite_eq_left (by decide),
    bind_ok gK, bind_ok gEk, bind_ok gBk, ite_eq_left (by decide),
    bind_ok (require_succeeds _ _ s (by decide)), bind_ok (require_succeeds _ _ s (by decide)),
    bind_ok gLast]
  refine (bind_ok_iff ..).mpr ⟨(Leg.read s lp).postOracle, s, rfl, ?_⟩
  rw [bind_ok (require_succeeds _ _ s (by simp)),
    bind_ok gRaw, ite_eq_left (by decide), bind_ok gOi, ite_eq_left (by decide), bind_ok gRawS,
    bind_ok gMark, bind_ok gMmB, bind_ok gMin, bind_ok gImB,
    bind_ok hEff, bind_ok hMmCalc, bind_ok gCMm]
  rcases hVals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    rw [bind_ok (require_succeeds _ _ s (by decide)), ite_eq_right (by decide)]
    rfl

theorem closeSingleLegSide_f04_fwd {d m p : Ptr} (pf : PFrame d m p)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L)
    (hOi : M.oiLong = 2_000_000) (hRaw : M.rawBasisLong = 2_000_000) :
    ∃ t, closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
        1_500_000 true s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p (legPtrAt p 0) D
        ({ M with oiLong := 500_000, rawBasisLong := 500_000, adlLong := ADL_ONE } : Market) H L := by
  have f := pf.leg (i := 0) (by decide)
  let s1 := s.writeU64 (m + Market.oiLongOff) 500_000
  have h1 := Market.read_after_set_oiLong m 500_000 s s1 f.vm rfl
  have c1 := c.wM f (by decide) (by decide) (by rw [h1.1, c.rm]) h1.2
  let s2 := s1.writeU64 (m + Market.rawBasisLongOff) 500_000
  have h2 := Market.read_after_set_rawBasisLong m 500_000 s1 s2 f.vm rfl
  have c2 := c1.wM f (by decide) (by decide) (by rw [h2.1, c1.rm]) h2.2
  let s3 := s2.writeU64 (m + Market.adlLongOff) ADL_ONE
  have h3 := Market.read_after_set_adlLong m ADL_ONE s2 s3 f.vm rfl
  have c3 := c2.wM f (by decide) (by decide) (by rw [h3.1, c2.rm]) h3.2
  have hRun : closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
      1_500_000 true s = .ok () s3 := by
    unfold closeSingleLegSide
    have gOi : loadU64 m Market.oiLongOff s = .ok 2_000_000 s := by
      change SvmStep.ok (Market.read s m).oiLong s = _
      rw [c.rm, hOi]
    have gRaw : loadU64 m Market.rawBasisLongOff s = .ok 2_000_000 s := by
      change SvmStep.ok (Market.read s m).rawBasisLong s = _
      rw [c.rm, hRaw]
    have hMd : Math.mulDiv64 1_500_000 2_000_000 2_000_000 s = .ok 1_500_000 s :=
      (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
    have hSub : (checkedSub64 2_000_000 1_500_000) s = .ok 500_000 s :=
      (checkedSub64_ok_iff ..).mpr ⟨by decide, rfl, by decide, rfl⟩
    have hAdl : deriveAdlU64 500_000 500_000 s2 = .ok ADL_ONE s2 := by
      unfold deriveAdlU64
      rw [ite_eq_left (by decide)]
      rfl
    rw [bind_ok gOi, bind_ok gRaw, ite_eq_right (by decide), bind_ok hSub,
      ite_eq_right (by decide), ite_eq_right (by decide), bind_ok hMd]
    dsimp only
    rw [bind_ok hSub]
    refine (bind_ok_iff ..).mpr ⟨(), s1, rfl, (bind_ok_iff ..).mpr ⟨(), s2, rfl, ?_⟩⟩
    rw [bind_ok hAdl]
    rfl
  exact ⟨s3, hRun, rfl, c3⟩

theorem verifyLegMktFresh_arr0_fwd {p lp mkt0 pidPtr fc : Ptr} {s : SvmState}
    (hPid : s.readU64 (fc + FreshCtx.progIdOff) = pidPtr)
    (hArr : s.readU64 (fc + FreshCtx.mktArrOff) = fc + 40)
    (hNArr : s.readU64 (fc + FreshCtx.nArrOff) = 1)
    (hTrS : s.readU64 (fc + FreshCtx.trailStartOff) = trailStart)
    (hTrC : s.readU64 (fc + FreshCtx.trailCntOff) = trailCnt)
    (hArr0 : s.readU64 (fc + 40) = mkt0)
    (hKey : readPubkey s (AccountView.keyPtr mkt0) = readPubkey s (lp + Leg.marketOff))
    (hNe0 : mkt0 ≠ 0)
    (hVer : verifyLegFreshAgainstMkt p lp mkt0 pidPtr 2 false s = .ok () s) :
    verifyLegMktFresh p lp fc 2 false s = .ok () s := by
  have hFindArr : findMktInArrLoop (fc + 40) (lp + Leg.marketOff) 0 1 s = .ok mkt0 s := by
    rw [findMktInArrLoop, dite_eq_left (by decide)]
    have gM : loadU64 (fc + 40) (0 * 8) s = .ok mkt0 s := by
      change SvmStep.ok (s.readU64 (fc + 40 + 0)) s = _
      rw [UInt64.add_zero, hArr0]
    have hEqT : pubkeyEq (AccountView.keyPtr mkt0) (lp + Leg.marketOff) s = .ok true s :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simp [hKey], rfl⟩
    rw [bind_ok gM, bind_ok hEqT, ite_eq_left (by decide)]
    rfl
  unfold verifyLegMktFresh
  have g0 : FreshCtx.get_progId fc s = .ok pidPtr s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.progIdOff)) s = _
    rw [hPid]
  have g1 : FreshCtx.get_mktArr fc s = .ok (fc + 40) s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.mktArrOff)) s = _
    rw [hArr]
  have g2 : FreshCtx.get_nArr fc s = .ok 1 s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.nArrOff)) s = _
    rw [hNArr]
  have g3 : FreshCtx.get_trailStart fc s = .ok trailStart s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.trailStartOff)) s = _
    rw [hTrS]
  have g4 : FreshCtx.get_trailCnt fc s = .ok trailCnt s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.trailCntOff)) s = _
    rw [hTrC]
  rw [bind_ok g0, bind_ok g1, bind_ok g2, bind_ok g3, bind_ok g4,
    ite_eq_left (by decide), bind_ok hFindArr]
  dsimp only
  rw [ite_eq_left (bne_iff_ne.mpr hNe0)]
  change (SolanaM.require (mkt0 != 0) PErr.stalePortfolioLeg >>= fun _ =>
    verifyLegFreshAgainstMkt p lp mkt0 pidPtr 2 false) s = .ok () s
  rw [bind_ok (require_succeeds _ _ s (bne_iff_ne.mpr hNe0))]
  exact hVer

theorem setup_fresh_stack_opaque (s : SvmState) (mkt pidPtr trailStart trailCnt : Ptr)
    (hSp : s.stackSp.toNat ≥ 600 ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    let mktArr := s.stackSp - 8
    let fc := mktArr - 40
    ∃ sFc1 sFc,
      stackAlloc 8 s = .ok mktArr { s with stackSp := mktArr } ∧
      storeU64 mktArr 0 mkt { s with stackSp := mktArr } = .ok () sFc1 ∧
      stackAlloc 40 sFc1 = .ok fc { sFc1 with stackSp := fc } ∧
      (∀ {α : Type} (k : SolanaM α),
        (do
          storeU64 fc 0 pidPtr
          storeU64 fc 8 mktArr
          storeU64 fc 16 1
          storeU64 fc 24 trailStart
          storeU64 fc 32 trailCnt
          k) { sFc1 with stackSp := fc } = k sFc) ∧
      MemStackOr s sFc1 (fun _ => False) ∧
      MemStackOr s sFc (fun _ => False) ∧
      sFc.stackSp = fc ∧ fc ≠ 0 ∧ fc + 40 = mktArr ∧
      sFc.readU64 (fc + FreshCtx.progIdOff) = pidPtr ∧
      sFc.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 ∧
      sFc.readU64 (fc + FreshCtx.nArrOff) = 1 ∧
      sFc.readU64 (fc + FreshCtx.trailStartOff) = trailStart ∧
      sFc.readU64 (fc + FreshCtx.trailCntOff) = trailCnt ∧
      sFc.readU64 (fc + 40) = mkt := by
  let mktArr := s.stackSp - 8
  let fc := mktArr - 40
  let s1 := ({ s with stackSp := mktArr } : SvmState).writeU64 mktArr mkt
  let s2 := ({ s1 with stackSp := fc } : SvmState)
  let s3 := ((((s2.writeU64 (fc + 0) pidPtr).writeU64 (fc + 8) mktArr).writeU64
    (fc + 16) 1).writeU64 (fc + 24) trailStart).writeU64 (fc + 32) trailCnt
  obtain ⟨hA8, hA40, hSp3, hNe, h40, hMso, hR0, hR1, hR2, hR3, hR4, hR5⟩ :=
    setup_fresh_stack_gen (s := s) (mkt := mkt) (pidPtr := pidPtr)
      (trailStart := trailStart) (trailCnt := trailCnt) hSp
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMA : mktArr.toNat = s.stackSp.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
  have hM1 : MemStackOr s s1 (fun _ => False) :=
    so64 (soSp (MemStackOr.refl _ _) mktArr) mktArr mkt (by omega)
  have hSt : storeU64 mktArr 0 mkt { s with stackSp := mktArr } = .ok () s1 := by
    unfold storeU64 rawStoreU64
    rw [UInt64.add_zero]
  exact ⟨s1, s3, hA8, hSt, hA40, fun _ => rfl, hM1, hMso, hSp3, hNe, h40,
    hR0, hR1, hR2, hR3, hR4, hR5⟩

theorem wall_leg_ne0_eq {d m p : Ptr} (pf : PFrame d m p) {s0 s : SvmState}
    (hLo : STACK_MEM_HI.toNat ≤ p.toNat)
    (hW : MemStackOr s0 s (Wall d m p (legPtrAt p 0)))
    (j : UInt64) (hj1 : 1 ≤ j.toNat) (hj8 : j.toNat < 8) :
    Leg.read s (legPtrAt p j) = Leg.read s0 (legPtrAt p j) := by
  have hFL := pf.leg (i := j) hj8
  have hP976 : p.toNat + 976 < 2 ^ 64 := pf.vp.2
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hLPj : (legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 := by
    change (p + 144 + j * 104).toNat = _
    have hA : (p + 144).toNat = p.toNat + 144 := by
      rw [u64_add_toNat_noWrap (by omega), h144]
    have hM : (j * 104).toNat = j.toNat * 104 := by
      rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), hA, hM]
  have hLP0 : (legPtrAt p 0).toNat = p.toNat + 144 := by
    change (p + 144 + 0 * 104).toNat = _
    rw [UInt64.zero_mul, UInt64.add_zero, u64_add_toNat_noWrap (by omega), h144]
  refine Leg.read_eq_of_mem_agree hFL.vl fun x hx => (hW x fun h => h.elim ?_ ?_).symm
  · intro hSt
    have hInP := leg_in_pfl pf hj8 hx
    unfold inSpan at hInP
    have hSt' : x.toNat < STACK_MEM_HI.toNat := hSt
    omega
  · intro hWl
    have hInP := leg_in_pfl pf hj8 hx
    have hF0 := pf.leg (i := 0) (by decide)
    have hVH : SpanValid p PortfolioHeader.size :=
      ⟨pf.vp.1, by
        have h1 := pf.vp.2
        have h2 : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
        omega⟩
    rcases hWl with hD | hM | hH | hL
    · exact not_inSpan_of_spansDisjoint pf.dp hInP (inFieldSpans_inSpan pf.vd (by decide) hD)
    · exact not_inSpan_of_spansDisjoint pf.mp hInP (inFieldSpans_inSpan pf.vm (by decide) hM)
    · have hH' := inFieldSpans_inSpan hVH (by decide) hH
      unfold inSpan at hx hH'
      have hHs : PortfolioHeader.size.toNat = 144 := rfl
      have hLs : Leg.size.toNat = 104 := rfl
      omega
    · have hL' := inFieldSpans_inSpan hF0.vl (by decide) hL
      unfold inSpan at hx hL'
      have hLs : Leg.size.toNat = 104 := rfl
      omega

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
