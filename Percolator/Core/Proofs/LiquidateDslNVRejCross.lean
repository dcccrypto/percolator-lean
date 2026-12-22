import Percolator.Core.Proofs.LiquidateDslNVMode1FullGlue
import Percolator.Core.Proofs.LiquidateDslNVSettle
import Percolator.Core.Proofs.LiquidateDslNVPortFwd
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslNVRejCross

Concrete non-vacuity witness (`cCross`) for Issue `#265`: a 2-leg cross-portfolio victim whose
target leg 0 is below its own per-leg MM (`900_000 < 1_000_000`), while sibling leg 1 on an active,
fresh market with `realizedPool = 0` holds unrealized `posPnl = 200_000`, keeping portfolio equity
(`1_350_000 ≥ 1_250_000 = totalMm`) healthy so Op 12 rejects with exact `PErr.positionHealthy` (`116`).
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec LeanSVM.Verify.ExecAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs (PFrame Ctx Wall)
open Percolator.Verify.PromiseCoreKernelFwd (SyncFits refHdr refLeg wall_sub)
open Percolator.Core.Proofs.LiqHelpers

def liqCrossMetas : List TxAccMeta :=
  liquidateMetas liqDexK liqMktK liqPflK liqDestK liqMintK liqVaultK splTokenProgId
    (some (liqTakPflK, liqTakOwnK)) [liqMkt2K]

def liqCrossPflAcct : ChainAcct :=
  ⟨liqPflK, liqPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F, 2] ++ List.replicate 11 0 ++
    u64ToLeBytes (900_000 + 250_000) ++ pubkeyToBytes liqDexK ++ pubkeyToBytes liqOwnK ++
    u64ToLeBytes 0 ++ u64ToLeBytes (1_000_000 + 250_000) ++ u64ToLeBytes (2_000_000 + 500_000) ++
    List.replicate 32 0 ++
    [1, 1, 0, 1] ++ List.replicate 12 0 ++ pubkeyToBytes liqMktK ++
    u64ToLeBytes 2_000_000 ++ u64ToLeBytes K_ZERO ++ u64ToLeBytes 0 ++
    u64ToLeBytes 1_000_000 ++ u64ToLeBytes 2_000_000 ++ u64ToLeBytes 1 ++
    u64ToLeBytes 900_000 ++
    [1, 1, 0, 0] ++ List.replicate 4 0 ++ u64ToLeBytes 1 ++ pubkeyToBytes liqMkt2K ++
    u64ToLeBytes 500_000 ++ u64ToLeBytes K_ZERO ++ u64ToLeBytes 200_000 ++
    u64ToLeBytes 250_000 ++ u64ToLeBytes 500_000 ++ u64ToLeBytes 2 ++
    u64ToLeBytes 250_000 ++ List.replicate 624 0⟩⟩, false⟩

def liqCrossDexAcct : ChainAcct := Core.Abi.mkDexAcct 6_150_000 6_150_000
def liqCrossVaultAcct : ChainAcct := Core.Abi.mkTokAcct liqVaultK liqVaultK 6_150_000

def liqCrossMkt2Acct : ChainAcct :=
  ⟨liqMkt2K, liqPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, 0, 0, 0, 0] ++ u64ToLeBytes 1 ++
    pubkeyToBytes liqDexK ++ List.replicate 32 0 ++
    u64ToLeBytes 10_000_000 ++ u64ToLeBytes 1 ++ List.replicate 16 0 ++
    u64ToLeBytes 10 ++ List.replicate 8 0 ++
    u64ToLeBytes 1000 ++ u64ToLeBytes 500 ++ u64ToLeBytes 0 ++ List.replicate 32 0 ++
    u64ToLeBytes 0 ++ u64ToLeBytes 200_000 ++ List.replicate 8 0 ++
    u64ToLeBytes 2_000_000 ++ u64ToLeBytes 2_000_000 ++
    u64ToLeBytes 2_000_000 ++ u64ToLeBytes 2_000_000 ++
    u64ToLeBytes ADL_ONE ++ u64ToLeBytes ADL_ONE ++
    u64ToLeBytes K_ZERO ++ u64ToLeBytes K_ZERO ++ List.replicate 16 0 ++
    u64ToLeBytes 1 ++ u64ToLeBytes 100 ++ List.replicate 96 0 ++
    u64ToLeBytes 0 ++ List.replicate 56 0⟩⟩, false⟩

private theorem liqCrossDex_props :
    liqCrossDexAcct.data.size = Dex.size.toNat ∧
    (Dex.readBytes liqCrossDexAcct.data).magic = MAGIC_DEX ∧
    (Dex.readBytes liqCrossDexAcct.data).quoteMint = liqMintK ∧
    (Dex.readBytes liqCrossDexAcct.data).vaultPda = liqVaultK := by
  decide +kernel

private theorem liqCrossMkt2_props :
    liqCrossMkt2Acct.data.size = Market.size.toNat ∧
    (Market.readBytes liqCrossMkt2Acct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes liqCrossMkt2Acct.data).markPrice = 10_000_000 ∧
    (Market.readBytes liqCrossMkt2Acct.data).lastOracleSlot = 1 ∧
    (Market.readBytes liqCrossMkt2Acct.data).imBps = 1000 ∧
    (Market.readBytes liqCrossMkt2Acct.data).mmBps = 500 ∧
    (Market.readBytes liqCrossMkt2Acct.data).minMm = 100 ∧
    (Market.readBytes liqCrossMkt2Acct.data).oiLong = 2_000_000 ∧
    (Market.readBytes liqCrossMkt2Acct.data).rawBasisLong = 2_000_000 ∧
    (Market.readBytes liqCrossMkt2Acct.data).kLong = K_ZERO ∧
    (Market.readBytes liqCrossMkt2Acct.data).status = STATUS_ACTIVE ∧
    (Market.readBytes liqCrossMkt2Acct.data).maxStaleness = 10 := by
  decide +kernel

def liqCrossAccts : List ChainAcct :=
  [liqCrossDexAcct, mkLiq1MktAcct, liqCrossPflAcct, liq0DestAcct, Core.Abi.abiMintAcct,
   liqCrossVaultAcct, liqTakPflAcct, liqTakOwnAcct, liqCrossMkt2Acct]

def liqCrossChain : Chain := WitnessAuto.mkChain 2 liqCrossAccts

theorem liqCross_setup :
    LocalTxSetup liqCrossChain liqCrossMetas [liqTakOwnK] (liquidateIx 1 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem liqCross_sf0 :
    SyncFits (legAt liqCrossPflAcct.data 0) liq1M0
      (PortfolioHeader.readBytes liqCrossPflAcct.data) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro bps h
  rcases h with rfl | rfl
  all_goals decide +kernel

private theorem liqCross_props :
    liqCrossPflAcct.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes liqCrossPflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes liqCrossPflAcct.data).dex = liqDexK ∧
    (legAt liqCrossPflAcct.data 0).active = 1 ∧
    (legAt liqCrossPflAcct.data 0).side = SIDE_LONG ∧
    (legAt liqCrossPflAcct.data 0).marketId = 0 ∧
    (legAt liqCrossPflAcct.data 0).market = liqMktK ∧
    (legAt liqCrossPflAcct.data 0).rawBasis = 2_000_000 ∧
    (legAt liqCrossPflAcct.data 0).entryK = K_ZERO ∧
    (legAt liqCrossPflAcct.data 0).posPnl = 0 ∧
    (refHdr (PortfolioHeader.readBytes liqCrossPflAcct.data)
      (legAt liqCrossPflAcct.data 0) liq1M0).capital = 0 ∧
    (refLeg (PortfolioHeader.readBytes liqCrossPflAcct.data)
      (legAt liqCrossPflAcct.data 0) liq1M0 2).active = 1 ∧
    (refLeg (PortfolioHeader.readBytes liqCrossPflAcct.data)
      (legAt liqCrossPflAcct.data 0) liq1M0 2).bankruptMark = 0 ∧
    (refLeg (PortfolioHeader.readBytes liqCrossPflAcct.data)
      (legAt liqCrossPflAcct.data 0) liq1M0 2).lockedMm = 900_000 ∧
    (refLeg (PortfolioHeader.readBytes liqCrossPflAcct.data)
      (legAt liqCrossPflAcct.data 0) liq1M0 2).cachedMm = 1_000_000 ∧
    (refLeg (PortfolioHeader.readBytes liqCrossPflAcct.data)
      (legAt liqCrossPflAcct.data 0) liq1M0 2).cachedIm = 2_000_000 ∧
    (legAt liqCrossPflAcct.data 1).active = 1 ∧
    (legAt liqCrossPflAcct.data 1).side = SIDE_LONG ∧
    (legAt liqCrossPflAcct.data 1).market = liqMkt2K ∧
    (legAt liqCrossPflAcct.data 1).rawBasis = 500_000 ∧
    (legAt liqCrossPflAcct.data 1).entryK = K_ZERO ∧
    (legAt liqCrossPflAcct.data 1).bankruptMark = 0 ∧
    (legAt liqCrossPflAcct.data 1).posPnl = 200_000 ∧
    (legAt liqCrossPflAcct.data 1).cachedMm = 250_000 ∧
    (legAt liqCrossPflAcct.data 1).lockedMm = 250_000 ∧
    (legAt liqCrossPflAcct.data 1).lastRefreshSlot = 2 ∧
    (legAt liqCrossPflAcct.data 2).active = 0 ∧ (legAt liqCrossPflAcct.data 3).active = 0 ∧
    (legAt liqCrossPflAcct.data 4).active = 0 ∧ (legAt liqCrossPflAcct.data 5).active = 0 ∧
    (legAt liqCrossPflAcct.data 6).active = 0 ∧ (legAt liqCrossPflAcct.data 7).active = 0 := by
  decide +kernel

private theorem resolveLegMkt_trail0_fwd {lp mkt0 mktTrail pidPtr fc : Ptr} {s : SvmState}
    (hPid : s.readU64 (fc + FreshCtx.progIdOff) = pidPtr)
    (hArr : s.readU64 (fc + FreshCtx.mktArrOff) = fc + 40)
    (hNArr : s.readU64 (fc + FreshCtx.nArrOff) = 1)
    (hTrS : s.readU64 (fc + FreshCtx.trailStartOff) = mktTrail)
    (hTrC : s.readU64 (fc + FreshCtx.trailCntOff) = 1)
    (hArr0 : s.readU64 (fc + 40) = mkt0)
    (hM0Ne : readPubkey s (AccountView.keyPtr mkt0) ≠ readPubkey s (lp + Leg.marketOff))
    (hTrND : s.readU8 mktTrail = ABI.nonDupMarker)
    (hTrKey : readPubkey s (AccountView.keyPtr mktTrail) = readPubkey s (lp + Leg.marketOff))
    (hTrNe0 : mktTrail ≠ 0)
    (hTrOwn : readPubkey s (AccountView.ownerPtr mktTrail) = readPubkey s pidPtr)
    (hTrLen : s.readU64 (mktTrail + ABI.accDataLenOffset) = Market.size)
    (hTrMag : (Market.read s (AccountView.dataPtr mktTrail)).magic = MAGIC_MARKET) :
    resolveLegMkt lp fc s = .ok mktTrail s := by
  have hFindArr : findMktInArrLoop (fc + 40) (lp + Leg.marketOff) 0 1 s = .ok 0 s := by
    rw [findMktInArrLoop, dite_eq_left (by decide)]
    have gM : loadU64 (fc + 40) (0 * 8) s = .ok mkt0 s := by
      change SvmStep.ok (s.readU64 (fc + 40 + 0)) s = _
      rw [UInt64.add_zero, hArr0]
    have hEqF : pubkeyEq (AccountView.keyPtr mkt0) (lp + Leg.marketOff) s = .ok false s :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simp [hM0Ne], rfl⟩
    rw [bind_ok gM, bind_ok hEqF, ite_eq_right (by decide)]
    rw [findMktInArrLoop, dite_eq_right (by decide)]
    rfl
  have hFindTr : findMktInTrailLoop mktTrail (lp + Leg.marketOff) 1 s = .ok mktTrail s := by
    rw [findMktInTrailLoop, dite_eq_left (by decide)]
    have gND : rawLoadU8 mktTrail s = .ok ABI.nonDupMarker s := by
      change SvmStep.ok (s.readU8 mktTrail) s = _
      rw [hTrND]
    have hEqT : pubkeyEq (AccountView.keyPtr mktTrail) (lp + Leg.marketOff) s = .ok true s :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simp [hTrKey], rfl⟩
    rw [bind_ok gND, ite_eq_left (by decide), bind_ok hEqT, ite_eq_left (by decide)]
    rfl
  unfold resolveLegMkt
  have g0 : FreshCtx.get_progId fc s = .ok pidPtr s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.progIdOff)) s = _
    rw [hPid]
  have g1 : FreshCtx.get_mktArr fc s = .ok (fc + 40) s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.mktArrOff)) s = _
    rw [hArr]
  have g2 : FreshCtx.get_nArr fc s = .ok 1 s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.nArrOff)) s = _
    rw [hNArr]
  have g3 : FreshCtx.get_trailStart fc s = .ok mktTrail s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.trailStartOff)) s = _
    rw [hTrS]
  have g4 : FreshCtx.get_trailCnt fc s = .ok 1 s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.trailCntOff)) s = _
    rw [hTrC]
  have hReqOwn : requireKeyEq (AccountView.ownerPtr mktTrail) pidPtr Err.illegalOwner s = .ok () s := by
    unfold requireKeyEq
    have hEqO : pubkeyEq (AccountView.ownerPtr mktTrail) pidPtr s = .ok true s :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simp [hTrOwn], rfl⟩
    rw [bind_ok hEqO]
    exact require_succeeds _ _ s rfl
  have gLen : AccountView.dataLen mktTrail s = .ok Market.size s := by
    change SvmStep.ok (s.readU64 (mktTrail + ABI.accDataLenOffset)) s = _
    rw [hTrLen]
  have gMag : Market.get_magic (AccountView.dataPtr mktTrail) s = .ok MAGIC_MARKET s := by
    change SvmStep.ok (Market.read s (AccountView.dataPtr mktTrail)).magic s = _
    rw [hTrMag]
  rw [bind_ok g0, bind_ok g1, bind_ok g2, bind_ok g3, bind_ok g4,
    ite_eq_left (by decide), bind_ok hFindArr]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_left (by decide), bind_ok hFindTr,
    bind_ok (require_succeeds _ _ s (bne_iff_ne.mpr hTrNe0)),
    bind_ok hReqOwn, bind_ok gLen,
    bind_ok (require_succeeds _ _ s (by decide)), bind_ok gMag,
    bind_ok (require_succeeds _ _ s (by decide))]
  rfl

theorem liqCross_err :
    ∃ s', Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx liqCrossChain liqCrossMetas [liqTakOwnK] (liquidateIx 1 0) liqPid) =
      .err PErr.positionHealthy s' := by
  let S := liqCross_setup
  let b := S.slots
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  obtain ⟨_, hSzM, _, _, _, _, _, _, _, _⟩ := liq1_data_props
  obtain ⟨hSzD, hDMag, hDMint, hDVault⟩ := liqCrossDex_props
  obtain ⟨_, hMMag, _, _, _, hMark, hMLast, _, hMImB, hMMmB, _, hMOiL, hMRawL, hMKL, _, hMMinMm⟩ :=
    liq1_mkt_props
  obtain ⟨hM2Sz, hM2Mag, hM2Mark, hM2Last, hM2ImB, hM2MmB, hM2MinMm,
    hM2OiL, hM2RawL, hM2KL, hM2St, hM2Stale⟩ := liqCrossMkt2_props
  obtain ⟨hSzP, hPMag, hPDex, hAct0, hSide0, hMid0, hMkt0, hRaw0, hEk0, hPnl0,
    hCap1, hL0Act1, hL0Bk1, hLk1, hMm1, hIm1,
    hL1Act, hL1Side, hL1Mkt, hL1Raw, hL1Ek, hL1Bk, hL1Pnl, hL1Mm, hL1Lk, hL1Sl,
    hA2, hA3, hA4, hA5, hA6, hA7⟩ := liqCross_props
  have hPf : PFrame dData mData fData :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  obtain ⟨sClk, sSet, hUnp, hNum, hMode, hReq, hStDsl, hCust, hClk, hOrac, hFind0, hReqMkt,
    hSettle, hCtxClk, hCtxSet, hSpSet, hOther⟩ :=
    liq1_to_settle_stage_gen S (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl hSzD hDMag hDMint hDVault rfl rfl rfl rfl rfl hSzP hPMag hPDex
      hAct0 hSide0 hMid0 hMkt0 hEk0 hPnl0 liqCross_sf0
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  obtain ⟨s1, sFc, hAl1, hStMkt, hAl2, hBindFc, _, hMsoS1, hMsoFc, _, hFcNe0, _,
    hFc0, hFc1, hFc2, hFc3, hFc4, hArr0⟩ :=
    setup_fresh_stack_plain sSet sSet (b.slotPtr 1) b.progIdPtr (b.slotPtr 9) 1
      rfl hSpSet
  have hCtxS1 := hCtxSet.stackOnly (hPf.leg (i := 0) (by decide)) hMsoS1
  have hCtxFc := hCtxSet.stackOnly (hPf.leg (i := 0) (by decide)) hMsoFc
  have hNxt6 : AccountView.nextCursor (b.slotPtr 6) s1 = .ok (b.slotPtr 7) s1 :=
    wall_nextCursor_eq S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxS1.w ⟨6, by decide⟩ rfl
  have hNxt7 : AccountView.nextCursor (b.slotPtr 7) s1 = .ok (b.slotPtr 8) s1 :=
    wall_nextCursor_eq S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxS1.w ⟨7, by decide⟩ rfl
  have hNxt8 : AccountView.nextCursor (b.slotPtr 8) s1 = .ok (b.slotPtr 9) s1 :=
    wall_nextCursor_eq S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxS1.w ⟨8, by decide⟩ rfl
  have hK1 := wall_slot_key_owner_len S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w
    ⟨1, by decide⟩ rfl
  have hK9 := wall_slot_key_owner_len S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w
    ⟨9, by decide⟩ rfl
  have hPid := wall_progId_agree S (by decide) rfl rfl rfl hSzD hSzM hSzP hCtxFc.w
  have hM2Rd : Market.read sFc (b.dataPtr 9) = Market.readBytes liqCrossMkt2Acct.data := by
    have hSz9 : (b.acct ⟨9, by decide⟩).data.size = Market.size.toNat := hM2Sz
    have hPre : Market.read b.sPre (b.dataPtr 9) = Market.readBytes liqCrossMkt2Acct.data :=
      (Market.readBytes_eq_read_pre b (rfl : b.nonDup ⟨9, by decide⟩ = true)
        (Nat.le_of_eq hSz9.symm)).symm
    rw [← hPre]
    have hVm9 : SpanValid (b.dataPtr 9) Market.size :=
      (S.facts 9 (by decide)).spanValid (w := Market.size) (by
        change Market.size.toNat ≤ liqCrossMkt2Acct.data.size
        rw [hM2Sz]
        exact Nat.le_refl _)
    have hDisj09 := b.lift_disj_data (i := ⟨0, by decide⟩) (j := ⟨9, by decide⟩) (by decide)
      rfl rfl (szI := Dex.size) (szJ := Market.size)
      (by change Dex.size.toNat ≤ liqCrossDexAcct.data.size
          omega)
      (by change Market.size.toNat ≤ liqCrossMkt2Acct.data.size
          omega)
    have hDisj19 := b.lift_disj_data (i := ⟨1, by decide⟩) (j := ⟨9, by decide⟩) (by decide)
      rfl rfl (szI := Market.size) (szJ := Market.size)
      (by change Market.size.toNat ≤ mkLiq1MktAcct.data.size
          omega)
      (by change Market.size.toNat ≤ liqCrossMkt2Acct.data.size
          omega)
    have hDisj29 := b.lift_disj_data (i := ⟨2, by decide⟩) (j := ⟨9, by decide⟩) (by decide)
      rfl rfl (szI := PflOff.size) (szJ := Market.size)
      (by change PflOff.size.toNat ≤ liqCrossPflAcct.data.size
          omega)
      (by change Market.size.toNat ≤ liqCrossMkt2Acct.data.size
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
  have hOtherFc : ∀ j : Nat, 1 ≤ j → j < 8 →
      Leg.read sFc (legPtrAt fData (UInt64.ofNat j)) = legAt liqCrossPflAcct.data j := by
    intro j hj1 hj8
    have hjLt : (UInt64.ofNat j).toNat < 8 := by
      rw [u64_ofNat_small j (by omega)]
      exact hj8
    exact (Leg.read_eq_of_memStackOr (hPf.leg (i := UInt64.ofNat j) hjLt).vl hMsoFc
      fun _ _ h => h).trans (hOther j hj1 hj8)
  have hL1Rd : Leg.read sFc (legPtrAt fData 1) = legAt liqCrossPflAcct.data 1 :=
    hOtherFc 1 (by decide) (by decide)
  have hPflEq : liqCrossChain.acctOrEmpty liqPflK = liqCrossPflAcct := rfl
  have hVer0 := liq_verify_leg0_fresh S (by decide) rfl rfl rfl rfl rfl hSzD hSzM hSzP hCtxFc
    hFc0 hFc1 hFc2 hArr0 hMMag hMark hMLast hMImB hMMmB hMMinMm hMOiL hMRawL hMKL
    (by change (legAt liqCrossPflAcct.data 0).side = SIDE_LONG
        exact hSide0)
    (by change (legAt liqCrossPflAcct.data 0).market = liqMktK
        exact hMkt0)
    (by change (legAt liqCrossPflAcct.data 0).rawBasis = 2_000_000
        exact hRaw0)
    (by change (legAt liqCrossPflAcct.data 0).entryK = K_ZERO
        exact hEk0)
    hL0Bk1 hMm1 hIm1 (Or.inl ⟨rfl, rfl, rfl⟩)
  have hVerA : verifyLegFreshAgainstMkt fData (legPtrAt fData 1) (b.slotPtr 9)
      b.progIdPtr 2 false sFc = .ok () sFc :=
    verifyLegFreshAgainstMkt_gen_fwd (p := fData) (lp := legPtrAt fData 1)
      (mkt := b.slotPtr 9) (pidPtr := b.progIdPtr) (s := sFc)
      (oiVal := 2_000_000) (rawB := 500_000) (expMm := 250_000)
      (by rw [hK9.2.2.1, hPid]
          exact (S.facts 9 (by decide)).owned rfl)
      (by rw [hK9.2.2.2, (S.facts 9 (by decide)).dataLen]
          change UInt64.ofNat liqCrossMkt2Acct.data.size = Market.size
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
          exact hL1Mm)
      (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hK1Key : readPubkey sFc (AccountView.keyPtr (b.slotPtr 1)) = liqMktK :=
    hK1.2.1.trans (S.facts 1 (by decide)).key
  have hK9Key : readPubkey sFc (AccountView.keyPtr (b.slotPtr 9)) = liqMkt2K :=
    hK9.2.1.trans (S.facts 9 (by decide)).key
  have hLM1 : readPubkey sFc (legPtrAt fData 1 + Leg.marketOff) = liqMkt2K := by
    have := (congrArg Leg.market hL1Rd).trans hL1Mkt
    simpa [Leg.read] using this
  have hM0Ne1 : readPubkey sFc (AccountView.keyPtr (b.slotPtr 1)) ≠
      readPubkey sFc (legPtrAt fData 1 + Leg.marketOff) := by
    rw [hK1Key, hLM1]
    decide
  have hTrND9 : sFc.readU8 (b.slotPtr 9) = ABI.nonDupMarker := by
    rw [hK9.1]
    exact (b.slot_info (i := ⟨9, by decide⟩) rfl).2.2.1
  have hTrKey9 : readPubkey sFc (AccountView.keyPtr (b.slotPtr 9)) =
      readPubkey sFc (legPtrAt fData 1 + Leg.marketOff) := by
    rw [hK9Key, hLM1]
  have hTrNe0 : b.slotPtr 9 ≠ 0 := fun e => by
    have := (b.slot_info (i := ⟨9, by decide⟩) rfl).1
    have : (0 : UInt64).toNat = 0 := rfl
    have : 0 < ACC_MEM_LO.toNat := by decide
    rw [e] at *
    omega
  have hVer1 : verifyLegMktFresh fData (legPtrAt fData 1) fc 2 false sFc = .ok () sFc :=
    verifyLegMktFresh_trail0_fwd hFc0 hFc1 hFc2 hFc3 hFc4 hArr0 hM0Ne1 hTrND9 hTrKey9 hTrNe0 hVerA
  have hInact2 : ∀ j : UInt64, (2 : UInt64) ≤ j → j.toNat < 8 →
      (Leg.read sFc (legPtrAt fData j)).active = 0 := fun j hj2 hj8 => by
    have hjEq : j = UInt64.ofNat j.toNat := UInt64.ofNat_toNat.symm
    have h2Le : 2 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj2
    rw [hjEq, hOtherFc j.toNat (by omega) hj8]
    match hN : j.toNat with
    | 2 => exact hA2
    | 3 => exact hA3
    | 4 => exact hA4
    | 5 => exact hA5
    | 6 => exact hA6
    | 7 => exact hA7
    | _ + 8 => omega
    | 0 | 1 => omega
  have hFreshOk : checkAllLegsFreshLoop fData fc 2 0 false sFc = .ok () sFc :=
    freshLoop_two_fresh_fwd hFcNe0
      (by rw [hCtxFc.rl, hPflEq]
          exact hL0Act1)
      (by rw [hCtxFc.rl, hPflEq]
          exact hSide0)
      (by rw [hCtxFc.rl, hPflEq]
          rfl) hVer0
      (by rw [hL1Rd]
          exact hL1Act)
      (by rw [hL1Rd]
          exact hL1Side)
      (by rw [hL1Rd]
          exact hL1Sl) hVer1 hInact2
  have hRes1 : resolveLegMkt (legPtrAt fData 1) fc sFc = .ok (b.slotPtr 9) sFc :=
    resolveLegMkt_trail0_fwd hFc0 hFc1 hFc2 hFc3 hFc4 hArr0 hM0Ne1 hTrND9 hTrKey9 hTrNe0
      (by rw [hK9.2.2.1, hPid]
          exact (S.facts 9 (by decide)).owned rfl)
      (by rw [hK9.2.2.2, (S.facts 9 (by decide)).dataLen]
          change UInt64.ofNat liqCrossMkt2Acct.data.size = Market.size
          rw [hM2Sz]
          rfl)
      (by change (Market.read sFc (b.dataPtr 9)).magic = _
          rw [hM2Rd]
          exact hM2Mag)
  have hCred1 : creditedLegPnl (AccountView.dataPtr (b.slotPtr 9)) 200_000 2 sFc = .ok 200_000 sFc :=
    creditedLegPnl_active_fresh_fwd (by decide)
      (by change (Market.read sFc (b.dataPtr 9)).status = STATUS_ACTIVE
          rw [hM2Rd]
          exact hM2St)
      (by change (Market.read sFc (b.dataPtr 9)).lastOracleSlot ≤ 2
          rw [hM2Rd, hM2Last]
          decide)
      (by change 2 - (Market.read sFc (b.dataPtr 9)).lastOracleSlot ≤
            (Market.read sFc (b.dataPtr 9)).maxStaleness
          rw [hM2Rd, hM2Last, hM2Stale]
          decide)
  have hTotMm : sumPortfolioMmLoop fData 0 0 sFc = .ok (1_000_000 + 250_000) sFc :=
    sumPortfolioMmLoop_two_fwd
      (by rw [hCtxFc.rl, hPflEq, hL0Act1]
          decide)
      (by rw [hCtxFc.rl, hPflEq]
          change (legAt liqCrossPflAcct.data 0).side ≠ SIDE_FLAT
          rw [hSide0]
          decide)
      (by rw [hCtxFc.rl, hPflEq]
          exact hMm1)
      (by rw [hL1Rd, hL1Act]
          decide)
      (by rw [hL1Rd, hL1Side]
          decide)
      (by rw [hL1Rd]
          exact hL1Mm)
      (by decide) hInact2
  have hPortEq : sumPortfolioEqLoop fData fc 2 0 0 sFc = .ok 1_350_000 sFc := by
    have hS : sumPortfolioEqLoop fData fc 2 0 0 sFc =
        .ok (Kernels.satAdd64 (Kernels.satAdd64 (Kernels.satAdd64 0 900_000) 250_000) 200_000) sFc := by
      refine sumPortfolioEqLoop_step_open_zeroPnl_fwd (lk := 900_000) (by decide)
        (by rw [hCtxFc.rl, hPflEq, hL0Act1]
            decide)
        (by rw [hCtxFc.rl, hPflEq]
            change (legAt liqCrossPflAcct.data 0).side ≠ SIDE_FLAT
            rw [hSide0]
            decide)
        (by rw [hCtxFc.rl, hPflEq]
            exact hL0Bk1)
        (by rw [hCtxFc.rl, hPflEq]
            exact hLk1)
        (by rw [hCtxFc.rl, hPflEq]
            exact hPnl0) ?_
      have h01 : (0 : UInt64) + 1 = 1 := rfl
      have h11 : (1 : UInt64) + 1 = 2 := rfl
      rw [h01]
      refine sumPortfolioEqLoop_step_open_posPnl_fwd (lk := 250_000) (pnl := 200_000) (by decide)
        (by rw [hL1Rd, hL1Act]
            decide)
        (by rw [hL1Rd, hL1Side]
            decide)
        (by rw [hL1Rd]
            exact hL1Bk)
        (by rw [hL1Rd]
            exact hL1Lk)
        (by rw [hL1Rd]
            exact hL1Pnl)
        (by decide) hRes1 hCred1 ?_
      rw [h11]
      exact sumPortfolioEqLoop_inactive_fwd fData fc 2 sFc 2 _ hInact2
    have hSat1 : Kernels.satAdd64 0 900_000 = 900_000 := by decide
    have hSat2 : Kernels.satAdd64 900_000 250_000 = 1_150_000 := by decide
    have hSat3 : Kernels.satAdd64 1_150_000 200_000 = 1_350_000 := by decide
    rw [hSat1, hSat2, hSat3] at hS
    exact hS
  have gSideClk : Leg.get_side (legPtrAt fData 0) sClk = .ok SIDE_LONG sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).side sClk = _
    rw [hCtxClk.rl, hPflEq, hSide0]
  have gRawClk : Leg.get_rawBasis (legPtrAt fData 0) sClk = .ok 2_000_000 sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).rawBasis sClk = _
    rw [hCtxClk.rl, hPflEq, hRaw0]
  have gOiClk : loadU64 mData Market.oiLongOff sClk = .ok 2_000_000 sClk := by
    change SvmStep.ok (Market.read sClk mData).oiLong sClk = _
    rw [hCtxClk.rm]
    exact congrArg (SvmStep.ok · sClk) hMOiL
  have gCapSet : PortfolioHeader.get_capital fData sSet = .ok 0 sSet := by
    change SvmStep.ok (PortfolioHeader.read sSet fData).capital sSet = _
    rw [hCtxSet.rh, hPflEq, hCap1]
  have gLkSet : Leg.get_lockedMm (legPtrAt fData 0) sSet = .ok 900_000 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).lockedMm sSet = _
    rw [hCtxSet.rl, hPflEq, hLk1]
  have gPnlSet : Leg.get_posPnl (legPtrAt fData 0) sSet = .ok 0 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).posPnl sSet = _
    rw [hCtxSet.rl, hPflEq]
    exact congrArg (SvmStep.ok · sSet) hPnl0
  refine ⟨sFc, (dispatch_route_op12 S (by decide) (by decide)).trans ?_⟩
  unfold handleLiquidateDsl
  apply nStepErr hUnp
  dsimp (config := { zeta := false }) only
  apply nStepErr hNum
  apply nStepErr hMode
  apply nStepErr (require_succeeds _ _ b.sPre (by decide))
  apply nStepErr hReq
  apply nStepErr hStDsl
  apply nStepErr hCust
  apply nStepErr hClk
  apply nStepErr hOrac
  apply nStepErr hFind0
  apply nStepErr (require_succeeds _ _ sClk (by decide))
  apply nStepErr hReqMkt
  apply nStepErr gSideClk
  apply nStepErr gRawClk
  apply nStepErr (require_succeeds _ _ sClk (by decide))
  apply nStepErr gOiClk
  apply nStepErr (require_succeeds _ _ sClk (by decide))
  apply nStepErr hSettle
  apply nStepErr gCapSet
  apply nStepErr gLkSet
  apply nStepErr gPnlSet
  apply nStepErr hAl1
  apply nStepErr hStMkt
  rw [ite_eq_left (by decide)]
  apply nStepErr (require_succeeds _ _ s1 (by decide))
  apply nStepErr hNxt6
  apply nStepErr hNxt7
  rw [ite_eq_left (by decide)]
  apply nStepErr hNxt8
  apply nStepErr (rfl : (Pure.pure (b.slotPtr 9, (1 : UInt64)) : SolanaM (Ptr × UInt64)) s1 =
    .ok (b.slotPtr 9, 1) s1)
  dsimp (config := { zeta := false }) only
  apply nStepErr hAl2
  rw [hBindFc]
  apply nStepErr hFreshOk
  apply nStepErr (checkedAdd64_succeeds 0 900_000 sFc (by decide))
  rw [ite_eq_left (by decide)]
  apply nStepErr hTotMm
  apply nStepErr hPortEq
  exact nBindErrLeft (by rfl)

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
