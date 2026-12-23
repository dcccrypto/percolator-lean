/-
  Percolator.Verify.TypedMultiMarketOutageExit -- PDD fix for Issue #44 Finding 1:
  permissionless Op 10 refresh of a stale sibling leg before wind-down (Op 14->13->16) and Op 7 open-leg withdraw.
-/
import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.ConstructiveChainAuto

namespace Percolator.Verify.TypedMultiMarketOutageExit

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto ConstructiveChainAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.TypedAccounts Percolator.Core.Kernels.Specs

/-- Portfolio header right after Op 10 refresh of an open zero-effective-position leg with floor `minMm`. -/
@[reducible] def refreshedH (H : PortfolioHeader) (l : Leg) (minMm : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ l.cachedMm then H.totalMm - l.cachedMm else 0) + minMm
           totalIm := (if H.totalIm ≥ l.cachedIm then H.totalIm - l.cachedIm else 0) + minMm
           capital := (lockRebal l.lockedMm minMm H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal l.lockedMm minMm H.capital H.totalLockedMm).2.2 }

/-- Leg record right after the Op 10 refresh. -/
@[reducible] def refreshedL (l : Leg) (M : Market) (H : PortfolioHeader) (slot : UInt64) : Leg :=
  { l with cachedMm := M.minMm, cachedIm := M.minMm, lastRefreshSlot := slot, bankruptMark := 0
           postOracle := (if (M.lastOracleSlot == slot) = true then 1 else 0)
           lockedMm := (lockRebal l.lockedMm M.minMm H.capital H.totalLockedMm).1 }

/-- A side-selected 64-bit load is the side-selected field. -/
theorem load_sideSel (s : SvmState) (mData : Ptr) (side : UInt8) (offL offS vL vS : UInt64)
    (hL : s.readU64 (mData + offL) = vL) (hS : s.readU64 (mData + offS) = vS) :
    loadU64 mData (if (side == SIDE_LONG) = true then offL else offS) s = .ok (if side = SIDE_LONG then vL else vS) s :=
  if h : side = SIDE_LONG then by simpa [h] using (loadU64_ok_iff ..).mpr ⟨hL.symm, rfl⟩
  else by simpa [h] using (loadU64_ok_iff ..).mpr ⟨hS.symm, rfl⟩

/-- Byte-level hypotheses of an Op 10 refresh of slot `idx` of market `m` in portfolio `f`. -/
def RefreshHyps (dexKey mktKey : Pubkey) (m f d : ChainAcct) (idx : UInt64) : Prop :=
  ((Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO) ∧ ((Market.readBytes m.data).dex = dexKey ∧
    (PortfolioHeader.readBytes f.data).dex = dexKey) ∧ ((Market.readBytes m.data).status = STATUS_ACTIVE ∨
    (Market.readBytes m.data).status = STATUS_WINDDOWN) ∧ idx.toNat < 8 ∧ (∀ j < idx.toNat,
    (portfolioLayout.readSlotBytes f.data j).active = 0 ∨ (portfolioLayout.readSlotBytes f.data j).marketId ≠
    (Market.readBytes m.data).marketId) ∧ ((portfolioLayout.readSlotBytes f.data idx.toNat).active ≠ 0 ∧
    (portfolioLayout.readSlotBytes f.data idx.toNat).marketId = (Market.readBytes m.data).marketId ∧
    (portfolioLayout.readSlotBytes f.data idx.toNat).market = mktKey ∧ (portfolioLayout.readSlotBytes f.data
    idx.toNat).side ≠ SIDE_FLAT ∧ 0 < (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis.toNat) ∧
  ((portfolioLayout.readSlotBytes f.data idx.toNat).entryK = (if (portfolioLayout.readSlotBytes f.data
    idx.toNat).side = SIDE_LONG then (Market.readBytes m.data).kLong else (Market.readBytes m.data).kShort) ∧
    (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl = 0) ∧ ((if (portfolioLayout.readSlotBytes f.data
    idx.toNat).side = SIDE_LONG then (Market.readBytes m.data).oiLong else (Market.readBytes m.data).oiShort) = 0) ∧
  ((if (PortfolioHeader.readBytes f.data).totalMm ≥ (portfolioLayout.readSlotBytes f.data idx.toNat).cachedMm then
    (PortfolioHeader.readBytes f.data).totalMm - (portfolioLayout.readSlotBytes f.data idx.toNat).cachedMm else 0).toNat
    + (Market.readBytes m.data).minMm.toNat < 2 ^ 64) ∧ ((if (PortfolioHeader.readBytes f.data).totalIm ≥
    (portfolioLayout.readSlotBytes f.data idx.toNat).cachedIm then (PortfolioHeader.readBytes f.data).totalIm -
    (portfolioLayout.readSlotBytes f.data idx.toNat).cachedIm else 0).toNat + (Market.readBytes m.data).minMm.toNat < 2
    ^ 64) ∧ (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤ (PortfolioHeader.readBytes
    f.data).totalLockedMm.toNat ∧ (PortfolioHeader.readBytes f.data).capital.toNat + (PortfolioHeader.readBytes
    f.data).totalLockedMm.toNat < 2 ^ 64

def refreshIx : ByteArray := ⟨#[IxOp.refreshLeg]⟩

private theorem settle_run_f {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort)) (hp : L.posPnl = 0)
    (h0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.settleAndRefreshLeg d m p i curSlot false s = .ok 0 s' ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M (refreshedH H L M.minMm) (refreshedL L M H curSlot) ∧
      LockFacts L.lockedMm M.minMm H.capital H.totalLockedMm := by
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK (pf.leg hi) c L.entryK
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl (pf.leg hi) c1 0
  have c2' := c2.cc rfl rfl rfl (by rw [← hp])
  obtain ⟨s', hsync, _⟩ := sync_total pf hi curSlot c2' (.inr (.inr h0)) hMm hIm hlock hcap
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ := syncLegMargins_spec pf hi curSlot s2 s' c2'.rd c2'.rm c2'.rh c2'.rl
    ⟨sp2 ▸ sp1 ▸ hSp.1, sp2 ▸ sp1 ▸ hSp.2⟩ hsync
  have nmEq (bps : UInt64) : newMarginNat L M bps = M.minMm.toNat := by
    by_cases h : M.minMm.toNat = 0
    all_goals simp [newMarginNat, effNat_zero (.inr (.inr h0)), marginAdlFloorNat, hs, hr, h, Nat.pos_of_ne_zero]
  obtain rfl : nM = M.minMm := UInt64.toNat_inj.mp (hnM.trans (nmEq M.mmBps))
  obtain rfl : nI = M.minMm := UInt64.toNat_inj.mp (hnI.trans (nmEq M.imBps))
  refine ⟨s', ?_, c2'.trans cs, hLF⟩
  unfold Core.Kernels.settleAndRefreshLeg
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩)
    (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩)
    (bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl c.rl.symm, rfl⟩) ?_))
  rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr)]
  refine bind_step (load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
    (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm))
    (bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK c.rl.symm, rfl⟩) ?_)
  rw [← hk, ite_eq_right (by simp), ite_eq_right (by simp)]
  exact bind_step h1 (bind_step (by
      rw [hp]
      rfl : Core.Kernels.realizeWinnerPnl d m p L.posPnl s1 = .ok 0 s1)
    (bind_step h2 (bind_step hsync rfl)))

/-- After settling, the refreshed leg keeps a non-flat side, so the empty-leg free is a no-op. -/
private theorem freeLegIfEmpty_of_refreshed {s0 sa : SvmState} {d m fp idx : UInt64} {D : Dex} {M : Market}
    {H' H : PortfolioHeader} {L : Leg} {slot : UInt64}
    (cs : Ctx s0 sa d m fp (Core.Kernels.legPtrAt fp idx) D M H' (refreshedL L M H slot))
    (hs : L.side ≠ SIDE_FLAT) :
    Core.Kernels.freeLegIfEmpty fp idx sa = .ok () sa := by
  have hE : ¬ (sa.readU8 (Core.Kernels.legPtrAt fp idx + Leg.sideOff) == SIDE_FLAT &&
      sa.readU64 (Core.Kernels.legPtrAt fp idx + Leg.rawBasisOff) == 0 &&
      sa.readU64 (Core.Kernels.legPtrAt fp idx + Leg.posPnlOff) == 0 &&
      sa.readU64 (Core.Kernels.legPtrAt fp idx + Leg.lockedMmOff) == 0) = true := by
    simp [show sa.readU8 _ ≠ SIDE_FLAT from fun h => hs ((congrArg Leg.side cs.rl).symm.trans h)]
  by_cases hA : (sa.readU8 (Core.Kernels.legPtrAt fp idx + Leg.activeOff) != 0) = true
  all_goals
    obtain ⟨_, t, run, rfl⟩ : ExecAuto.ExecOk (Core.Kernels.freeLegIfEmpty fp idx) sa (fun _ t => t = sa) := by
      svm_fwd
    exact run

theorem op10_refreshLeg_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (size : d.data.size =
    Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat) (idx : UInt64)
    (H : RefreshHyps dexKey mktKey m f d idx) : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey
    pflKey) [] refreshIx pid) = .ok () t ∧ let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
    let l := portfolioLayout.readSlotBytes f.data idx.toNat
    let h := PortfolioHeader.readBytes f.data
    let M0 := Market.readBytes m.data
    (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
    d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
    f'.data.size = f.data.size ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data = M0 ∧
    PortfolioHeader.readBytes f'.data =
      { h with totalMm := (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0) + M0.minMm
               totalIm := (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0) + M0.minMm
               capital := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).2.1
               totalLockedMm := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).2.2 } ∧
    portfolioLayout.readSlotBytes f'.data idx.toNat =
      { l with cachedMm := M0.minMm, cachedIm := M0.minMm, lastRefreshSlot := c.slot, bankruptMark := 0
               postOracle := (if (M0.lastOracleSlot == c.slot) = true then 1 else 0)
               lockedMm := (lockRebal l.lockedMm M0.minMm h.capital h.totalLockedMm).1 } ∧
    (∀ j, j < 8 → j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
    LockFacts l.lockedMm M0.minMm h.capital h.totalLockedMm) ∧
    ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨magic, linked, live, idxLt, first, target, settled, zeroOi, mmFits, imFits, lockFits, capFits⟩ := H
  let S := exitSetup (ix := refreshIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first
    ⟨target.1, target.2.1, target.2.2.1⟩
  obtain ⟨clk, clock, clockFrame, clockSp⟩ := clock_sample S.slots
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  obtain ⟨sa, hsettle, cs, hLF1⟩ := settle_run_f pf idxLt c.slot c0 ⟨clockSp ▸ by decide, clockSp ▸ by decide⟩
    target.2.2.2.1 target.2.2.2.2 settled.1 settled.2 zeroOi mmFits imFits lockFits capFits
  have hrun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok () sa := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) ?_
    dsimp only
    refine checks _ _ (bind_step (fieldRun Market.status (rd _ (MemStackOr.refl _ _)).1.rm)
      (bind_step (guard ((Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr))) (bind_step clock ?_)))
    refine scan _ _ ?_
    rw [ite_eq_right (by decide : ¬ (UInt64.ofNat refreshIx.size ≥ 2))]
    refine bind_step ((pure_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_right (by decide : ¬ ((0 : UInt8) == 2) = true)]
    exact bind_step (guard (by decide : ((0 : UInt8) == 0) = true))
      (bind_step hsettle (freeLegIfEmpty_of_refreshed cs target.2.2.2.1))
  refine ⟨sa, (route_serialized bounds (by decide)).trans hrun, ?_⟩
  apply epi clk sa clockFrame (op17_wall_of_ctx (pf.leg idxLt) cs)
  intro d' m' f' eD eM eH eL eO
  exact ⟨eD.trans cs.rd, eM.trans cs.rm, eH.trans cs.rh, eL.trans cs.rl, eO, hLF1⟩

theorem op7_core_withdraw_open {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64} {trailStart : Ptr} {s : SvmState}
    (hParse : parseStrict7Trail input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg,
      trailStart, 1, ix, progId) s)
    (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (hSlots : ∀ a ∈ [vaultPda, mint, destTok], CallerAccount s a)
    (hVD : spansDisjoint vaultPda 253 destTok 253)
    (hVM : spansDisjoint vaultPda 253 mint 170) (hDM : spansDisjoint destTok 253 mint 170)
    (hVaultCallerW : accCallerWritable s vaultPda = true) (hDestCallerW : accCallerWritable s destTok = true)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 1024 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL :
    s.callerProgramId.length = 32) (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 +
    DexOff.size.toNat ≤ 2 ^ 64) (hPflHi : STACK_MEM_HI.toNat ≤ pfl.toNat) (hPflNW : pfl.toNat + 88 + PflOff.size.toNat
    ≤ 2 ^ 64) (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hVaultHi :
    STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintHi : STACK_MEM_HI.toNat ≤
    mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64) (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW :
    destTok.toNat + 88 + 165 < 2 ^ 64) (hDisjDP : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165)) (hDisjDM : spansDisjoint dex (88 + DexOff.size)
    mint (88 + 82)) (hDisjDD : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165)) (hDisjDT : spansDisjoint dex (88
    + DexOff.size) tokProg 88) (hDisjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165)) (hDisjPM :
    spansDisjoint pfl (88 + PflOff.size) mint (88 + 82)) (hDisjPD : spansDisjoint pfl (88 + PflOff.size) destTok (88 +
    165)) (hDisjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88) (hDisjVD : spansDisjoint (AccountView.dataPtr
    vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8) (hIxLen : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) =
    amount) (hAmtPos : amount > 0) (hOwnerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0) (hDexWr : s.mem (dex +
    ABI.accIsWritableOffset) ≠ 0) (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0) (_hVaultWr : s.mem (vaultPda +
    ABI.accIsWritableOffset) ≠ 0) (_hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0) (hDexOwn : accOwner s dex =
    readPubkey s progId) (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size) (hDexMagic : s.readU32
    (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX) (hPflOwn : accOwner s pfl = readPubkey s progId) (hPflLen :
    s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size) (hPflMagic : s.readU32 (AccountView.dataPtr pfl +
    PflOff.magic) = MAGIC_PORTFOLIO) (hPflDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner)) (hTokND : s.mem tokProg =
    ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem vaultPda = ABI.nonDupMarker) (hTokId :
    accKey s tokProg = splTokenProgId) (hDexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex +
    DexOff.quoteMint)) (hDexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hMintNeV : accKey s mint ≠ accKey s vaultPda) (hSpAlign :
    s.stackSp.toNat % 8 = 0) (hLoop : ∀ (fc : Ptr) (sF0 : SvmState), fc.toNat = s.stackSp.toNat - 80 → (∀ x : UInt64,
    STACK_MEM_HI.toNat ≤ x.toNat → sF0.mem x = s.mem x) → sF0.readU64 (fc + 0) = progId → sF0.readU64 (fc + 8) = 0 →
    sF0.readU64 (fc + 16) = 0 → sF0.readU64 (fc + 24) = trailStart → sF0.readU64 (fc + 32) = 1 → sF0.stackSp = fc →
    sF0.cpiHandler = s.cpiHandler → sF0.callerProgramId = s.callerProgramId → sF0.txDataAllocated = s.txDataAllocated →
    sF0.callerSlotPrivileges = s.callerSlotPrivileges → sF0.cpiBaselineMem = s.cpiBaselineMem →
    sF0.linkedCalleeProgs = s.linkedCalleeProgs →
    ∃ sF : SvmState, Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) fc s.slot 0 true sF0 = .ok () sF ∧ 512
    ≤ sF.stackSp.toNat ∧ sF.stackSp.toNat ≤ fc.toNat ∧ (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF.mem x = sF0.mem
    x) ∧ sF.cpiHandler = sF0.cpiHandler ∧ sF.callerProgramId = sF0.callerProgramId ∧ sF.txDataAllocated =
    sF0.txDataAllocated ∧ sF.callerSlotPrivileges = sF0.callerSlotPrivileges ∧
    sF.cpiBaselineMem = sF0.cpiBaselineMem ∧ sF.linkedCalleeProgs = sF0.linkedCalleeProgs) (hCapGe : amount.toNat ≤
      (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) + (s.readU64
    (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64) (hImOk : (s.readU64 (AccountView.dataPtr pfl +
    PflOff.totalIm)).toNat ≤ ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) + (s.readU64
    (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat) (hTotCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr
    dex + DexOff.totalCapital)).toNat) (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex +
    DexOff.vaultBalance)).toNat) (hVaultOwn : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint =
    splTokenProgId) (hDestOwn : accOwner s destTok = splTokenProgId) (hVaultSz : s.readU64 (vaultPda +
    ABI.accDataLenOffset) = 165) (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82) (hDestSz : s.readU64
    (destTok + ABI.accDataLenOffset) = 165) (hMintInit : s.mem (AccountView.dataPtr mint + 45) = 1) (hMintDec : s.mem
    (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals)) (hVaultSt : s.mem
    (AccountView.dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1) (hVaultMint :
    readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint) (hDestMint : readPubkey s
    (AccountView.dataPtr destTok) = accKey s mint) (hVaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0) (hVaultDelegate : s.readU32 (vaultPda.dataPtr + 72)
      = 1 →
      readPubkey s (vaultPda.dataPtr + 76) ≠ accKey s vaultPda) (hVaultAuth : readPubkey s (AccountView.dataPtr
    vaultPda + 32) = accKey s vaultPda) (hSplBal : amount.toNat ≤ (splBalance s vaultPda).toNat) (hSplNoOv : (splBalance
    s destTok).toNat + amount.toNat < 2 ^ 64) (hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem
    (AccountView.dataPtr dex + DexOff.vaultBump))) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) : ∃ s', Core.VaultOps.handleWithdrawCollateral input s =
    .ok () s' ∧ s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl +
    PflOff.capital) - amount ∧ s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) = s.readU64
    (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧ s'.readU64 (AccountView.dataPtr dex +
    DexOff.vaultBalance) = s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧ splBalance s' vaultPda =
    splBalance s vaultPda - amount ∧ splBalance s' destTok = splBalance s destTok + amount ∧ (∀ x : UInt64,
    STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x → ¬ inSpan
    (AccountView.dataPtr dex + DexOff.totalCapital) 8 x → ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x
    → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x → ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x =
    s.mem x) := by
  have ⟨hiN, c0, c8, c16, c24, c32, c40, c64, c82, c88, c165, cD, cP, hDsz, hPsz, hCapOff, hTcOff, hVbOff⟩ :
      STACK_MEM_HI.toNat = 12884901888 ∧ (0 : UInt64).toNat = 0 ∧ (8 : UInt64).toNat = 8 ∧ (16 : UInt64).toNat = 16 ∧
      (24 : UInt64).toNat = 24 ∧ (32 : UInt64).toNat = 32 ∧ (40 : UInt64).toNat = 40 ∧ (64 : UInt64).toNat = 64 ∧
      (82 : UInt64).toNat = 82 ∧ (88 : UInt64).toNat = 88 ∧ (165 : UInt64).toNat = 165 ∧ (88 + DexOff.size).toNat =
      224 ∧ (88 + PflOff.size).toNat = 1064 ∧ DexOff.size.toNat = 136 ∧ PflOff.size.toNat = 976 ∧ PflOff.capital.toNat
      = 88 ∧ DexOff.totalCapital.toNat = 96 ∧ DexOff.vaultBalance.toNat = 88 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ⟨dPtrD, dPtrF, dPtrV, dPtrT⟩ := And.intro (dataPtr_toNat_of_lt (a := dex) (by omega)) (And.intro
    (dataPtr_toNat_of_lt (a := pfl) (by omega)) (And.intro (dataPtr_toNat_of_lt (a := vaultPda) (by omega))
      (dataPtr_toNat_of_lt (a := destTok) (by omega))))
  have uDj {t : SvmState} {a p v : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64 ∧ p.toNat + 8 ≤ 2 ^ 64 ∧
      (a.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ a.toNat)) : (t.writeU64 a v).readU64 p = t.readU64 p :=
    readU64_writeU64_disjoint_span t a p v h.1 h.2.1 h.2.2
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkPriv, hClkBase, hClkLinked, hClkHi⟩ := op7_clock s (by
    omega) hSpHi hSpAlign
  have hClkN : sClk.stackSp.toNat = s.stackSp.toNat - 40 :=
    (congrArg UInt64.toNat hClkSp).trans ((u64_sub_toNat_noWrap (by omega)).trans (by omega))
  obtain ⟨fc, hfc⟩ : ∃ p, p = sClk.stackSp - 40 := ⟨_, rfl⟩
  have hFcNat : fc.toNat = s.stackSp.toNat - 80 := by
    rw [hfc]
    exact (u64_sub_toNat_noWrap (by omega)).trans (by omega)
  obtain ⟨sFc0, hsFc0⟩ : ∃ t : SvmState, t = { sClk with stackSp := fc } := ⟨_, rfl⟩
  obtain ⟨sFc5, hsFc5⟩ : ∃ t, t = ((((sFc0.writeU64 (fc + 0) progId).writeU64 (fc + 8) 0).writeU64
      (fc + 16) 0).writeU64 (fc + 24) trailStart).writeU64 (fc + 32) 1 := ⟨_, rfl⟩
  have fOff (o : UInt64) (ho : o.toNat + 8 ≤ 40) : (fc + o).toNat = fc.toNat + o.toNat ∧
      (fc + o).toNat + 8 ≤ STACK_MEM_HI.toNat :=
    ⟨u64_add_toNat_noWrap (by omega), by
      rw [u64_add_toNat_noWrap (by omega)]
      omega⟩
  have freshFr : MemStackOr sFc0 sFc5 (fun _ => False) := by
    rw [hsFc5]
    exact (CpiBufAuto.stackOnly_writeU64 progId (fOff 0 (by decide)).2).trans_same
      ((CpiBufAuto.stackOnly_writeU64 0 (fOff 8 (by decide)).2).trans_same ((CpiBufAuto.stackOnly_writeU64 0
        (fOff 16 (by decide)).2).trans_same ((CpiBufAuto.stackOnly_writeU64 trailStart
          (fOff 24 (by decide)).2).trans_same (CpiBufAuto.stackOnly_writeU64 1 (fOff 32 (by decide)).2))))
  have ⟨r0, r8, r16, r24, r32⟩ : sFc5.readU64 (fc + 0) = progId ∧ sFc5.readU64 (fc + 8) = 0 ∧
      sFc5.readU64 (fc + 16) = 0 ∧ sFc5.readU64 (fc + 24) = trailStart ∧ sFc5.readU64 (fc + 32) = 1 := by
    have ⟨a0, a8, a16, a24, a32⟩ := And.intro (fOff 0 (by decide)) (And.intro (fOff 8 (by decide))
      (And.intro (fOff 16 (by decide)) (And.intro (fOff 24 (by decide)) (fOff 32 (by decide)))))
    rw [hsFc5]
    exact ⟨(uDj (by omega)).trans ((uDj (by omega)).trans ((uDj (by omega)).trans ((uDj (by omega)).trans
        (SvmState.readU64_writeU64_same ..)))),
      (uDj (by omega)).trans ((uDj (by omega)).trans ((uDj (by omega)).trans (SvmState.readU64_writeU64_same ..))),
      (uDj (by omega)).trans ((uDj (by omega)).trans (SvmState.readU64_writeU64_same ..)),
      (uDj (by omega)).trans (SvmState.readU64_writeU64_same ..), SvmState.readU64_writeU64_same ..⟩
  have ⟨hF0Sp, hF0Cpi, hF0Cid, hF0Al⟩ : sFc5.stackSp = fc ∧ sFc5.cpiHandler = s.cpiHandler ∧
      sFc5.callerProgramId = s.callerProgramId ∧ sFc5.txDataAllocated = s.txDataAllocated := by
    rw [hsFc5, hsFc0]
    exact ⟨rfl, hClkCpi, hClkCid, hClkAl⟩
  have hFc (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) :=
    ((CpiBufAuto.stackOnly_iff.mp freshFr x hx).trans (by rw [hsFc0])).trans (hClkHi x hx)
  have hF0Priv : sFc5.callerSlotPrivileges = s.callerSlotPrivileges := by
    rw [hsFc5, hsFc0]
    exact hClkPriv
  have hF0Base : sFc5.cpiBaselineMem = s.cpiBaselineMem := by
    rw [hsFc5, hsFc0]
    exact hClkBase
  have hF0Linked : sFc5.linkedCalleeProgs = s.linkedCalleeProgs := by
    rw [hsFc5, hsFc0]
    exact hClkLinked
  obtain ⟨sF, hFreshOk, hFSpLo, hFSpHi, hFHi, hFCpi, hFCid, hFAl, hFPriv, hFBase, hFLinked⟩ :=
    hLoop fc sFc5 hFcNat hFc r0 r8 r16 r24 r32 hF0Sp hF0Cpi hF0Cid hF0Al hF0Priv hF0Base hF0Linked
  have hF (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sF.mem x = s.mem x := (hFHi x hx).trans (hFc x hx)
  let cap := AccountView.dataPtr pfl + PflOff.capital
  let tc := AccountView.dataPtr dex + DexOff.totalCapital
  let vb := AccountView.dataPtr dex + DexOff.vaultBalance
  have ⟨hCapN, hTcN, hVbN, dDP⟩ : cap.toNat = pfl.toNat + 176 ∧ tc.toNat = dex.toNat + 184 ∧
      vb.toNat = dex.toNat + 176 ∧ (pfl.toNat + 1064 ≤ dex.toNat ∨ dex.toNat + 224 ≤ pfl.toNat) :=
    ⟨(u64_add_toNat_noWrap (by omega)).trans (by omega), (u64_add_toNat_noWrap (by omega)).trans (by omega),
      (u64_add_toNat_noWrap (by omega)).trans (by omega), by
        unfold spansDisjoint at hDisjDP
        omega⟩
  obtain ⟨sW1, hsW1⟩ : ∃ t, t = sF.writeU64 cap (s.readU64 cap - amount) := ⟨_, rfl⟩
  obtain ⟨sW2, hsW2⟩ : ∃ t, t = sW1.writeU64 tc (sW1.readU64 tc - amount) := ⟨_, rfl⟩
  obtain ⟨sW3, hsW3⟩ : ∃ t, t = sW2.writeU64 vb (sW2.readU64 vb - amount) := ⟨_, rfl⟩
  have tcEq : sW1.readU64 tc = s.readU64 tc := by
    rw [hsW1]
    exact (uDj (by omega)).trans (op7_readU64_of_eqHi hF (by omega) (by omega))
  have vbEq : sW2.readU64 vb = s.readU64 vb := by
    rw [hsW2, hsW1]
    exact (uDj (by omega)).trans ((uDj (by omega)).trans (op7_readU64_of_eqHi hF (by omega) (by omega)))
  have capW : sW3.readU64 cap = s.readU64 cap - amount := by
    rw [hsW3, hsW2, hsW1]
    exact (uDj (by omega)).trans ((uDj (by omega)).trans (SvmState.readU64_writeU64_same ..))
  have tcW : sW3.readU64 tc = s.readU64 tc - amount := by
    rw [hsW3, hsW2, tcEq]
    exact (uDj (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have hW : MemStackOr s sW3 (fun x => ((False ∨ inSpan cap 8 x) ∨ inSpan tc 8 x) ∨ inSpan vb 8 x) := by
    rw [hsW3, hsW2, hsW1]
    exact (((CpiBufAuto.stackOnly_of_forall hF).trans (CpiBufAuto.memStackOr_writeU64 _ (by omega))).trans
      (CpiBufAuto.memStackOr_writeU64 _ (by omega))).trans (CpiBufAuto.memStackOr_writeU64 _ (by omega))
  have unch {a : AccountView} (sz : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 + sz.toNat < 2 ^ 64)
      (dD : spansDisjoint dex (88 + DexOff.size) a (88 + sz))
      (dP : spansDisjoint pfl (88 + PflOff.size) a (88 + sz)) :
      CpiBufAuto.HdrEq s sW3 a ∧ AccMemUnchanged s sW3 (AccountView.dataPtr a) sz ∧
        SpanValid (AccountView.dataPtr a) sz := by
    have nw : (88 + sz).toNat = 88 + sz.toNat := u64_add_toNat_noWrap (by omega)
    have hu : AccMemUnchanged s sW3 a (88 + sz) := hW.accMemUnchanged ⟨lo, by omega⟩ fun x hx hh => by
      unfold spansDisjoint at dD dP
      simp only [inSpan, false_or] at hx hh
      omega
    have dpA := dataPtr_toNat_of_lt (a := a) (by omega)
    exact ⟨CpiBufAuto.HdrEq.of_unchanged ⟨lo, by omega⟩
      (by simpa only [u64_add_0] using hu.subspan ⟨lo, by omega⟩ (off := 0) (subSz := 88) (by simp [nw])),
      hu.subspan ⟨lo, by omega⟩ (off := 88) (subSz := sz) (by simp [nw]), ⟨by omega, by omega⟩⟩
  have uX : AccMemUnchanged s sW3 dex 88 := hW.accMemUnchanged ⟨hDexHi, by omega⟩ fun x hx hh => by
    simp only [inSpan, false_or] at hx hh
    omega
  obtain ⟨hV, dV, vV⟩ := unch 165 hVaultHi hVaultNW hDisjDV hDisjPV
  obtain ⟨hT, dT, vT⟩ := unch 165 hDestHi hDestNW hDisjDD hDisjPD
  obtain ⟨hM, dM, vM⟩ := unch 82 hMintHi hMintNW hDisjDM hDisjPM
  obtain ⟨hK, -, -⟩ := unch 0 hTokHi (by simpa using hTokNW) hDisjDT hDisjPT
  have ⟨hW3Sp, hW3Cpi, hW3Al, hW3Cid⟩ : sW3.stackSp = sF.stackSp ∧ sW3.cpiHandler = sF.cpiHandler ∧
      sW3.txDataAllocated = sF.txDataAllocated ∧ sW3.callerProgramId = sF.callerProgramId := by
    rw [hsW3, hsW2, hsW1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have balV : splBalance sW3 vaultPda = splBalance s vaultPda := (dV.readU64 vV (off := 64) (by decide)).symm
  have balT : splBalance sW3 destTok = splBalance s destTok := (dT.readU64 vT (off := 64) (by decide)).symm
  have dexKey : accKey sW3 dex = accKey s dex :=
    (uX.readPubkey ⟨hDexHi, by omega⟩ (off := ABI.accKeyOffset) (by decide)).symm
  have vmV : readPubkey sW3 (AccountView.dataPtr vaultPda) = accKey s mint := by
    have := (dV.readPubkey vV (off := 0) (by decide)).symm
    simp only [u64_add_0] at this
    exact this.trans hVaultMint
  have dmT : readPubkey sW3 (AccountView.dataPtr destTok) = accKey s mint := by
    have := (dT.readPubkey vT (off := 0) (by decide)).symm
    simp only [u64_add_0] at this
    exact this.trans hDestMint
  have privW : sW3.callerSlotPrivileges = s.callerSlotPrivileges := by
    rw [hsW3, hsW2, hsW1]
    exact hFPriv.trans hF0Priv
  have baseW : sW3.cpiBaselineMem = none := by
    rw [hsW3, hsW2, hsW1]
    exact hFBase.trans (hF0Base.trans hBase)
  have linkedW : sW3.linkedCalleeProgs = [] := by
    rw [hsW3, hsW2, hsW1]
    exact hFLinked.trans (hF0Linked.trans hLinked)
  obtain ⟨sCpi, hCpiRun, hCpiVBal, hCpiDBal, hCpiFrame⟩ :=
    tokenTransferCheckedSigned_succeeds_agave (tokProg := tokProg) (vaultPda := vaultPda) (mint := mint) (destTok :=
    destTok) (dex := dex) (amount := amount) (dec := s.mem (AccountView.dataPtr dex + DexOff.decimals)) (bump := s.mem
    (AccountView.dataPtr dex + DexOff.vaultBump)) (tagU32 := TAG_DEX_VAULT) (s := sW3)
    (hW3Cpi.trans (hFCpi.trans (hF0Cpi.trans hCpi))) baseW linkedW
    (by
      intro a ha
      obtain ⟨lo, nw, slot⟩ := hSlots a ha
      exact ⟨lo, nw, by simpa only [privW] using slot⟩) (hW3Sp ▸ hFSpLo) (hW3Sp ▸ Nat.le_trans hFSpHi (by omega))
    ((hW3Al.trans (hFAl.trans hF0Al)) ▸ hTxAlloc) ((hW3Cid.trans (hFCid.trans hF0Cid)) ▸ hCallerL) hDexHi (by omega)
    hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW ((op7_callerWritable_eq privW
      hV.isWritable).trans hVaultCallerW)
    ((op7_callerWritable_eq privW hT.isWritable).trans hDestCallerW) (hK.key.trans hTokId) (hV.owner.trans hVaultOwn)
    (hM.owner.trans hMintOwn) (hT.owner.trans hDestOwn) (hV.dataLen.trans hVaultSz) (hM.dataLen.trans hMintSz)
    (hT.dataLen.trans hDestSz) ((dM.readU8 vM (off := 45) (by decide)).symm.trans hMintInit)
    ((dM.readU8 vM (off := 44) (by decide)).symm.trans hMintDec)
    ((dV.readU8 vV (off := 108) (by decide)).symm.trans hVaultSt)
    ((dT.readU8 vT (off := 108) (by decide)).symm.trans hDestSt) (vmV.trans hM.key.symm) (dmT.trans hM.key.symm)
    ((dV.readU32 vV (off := 109) (by decide)).symm.trans hVaultNN)
    ((dT.readU32 vT (off := 109) (by decide)).symm.trans hDestNN)
    (by
      intro tag eq
      exact hVaultDelegate (((dV.readU32 vV (off := 72) (by decide)).trans tag))
        ((dV.readPubkey vV (off := 76) (by decide)).trans (eq.trans hV.key)))
    ((dV.readPubkey vV (off := 32) (by decide)).symm.trans (hVaultAuth.trans hV.key.symm))
    (fun e => hDestNeV (hT.key.symm.trans (e.symm.trans hV.key)))
    (fun e => hMintNeD (hM.key.symm.trans (e.trans hT.key)))
    (fun e => hMintNeV (hM.key.symm.trans (e.trans hV.key))) hDisjVD hVD hVM hDM (balV.symm ▸ hSplBal) (balT.symm ▸
      hSplNoOv)
    (by
      rw [dexKey, hV.key, hW3Cid, hFCid, hF0Cid]
      exact hPda)
    (hV.key.symm ▸ hPdaOffCurve)
  have cpiRd (a : AccountView) (n p : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hV' : spansDisjoint a n vaultPda
      (88 + 165)) (hD' : spansDisjoint a n destTok (88 + 165)) (sub : a.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ a.toNat +
      n.toNat) (hi : p.toNat + 8 ≤ 2 ^ 64) : sCpi.readU64 p = sW3.readU64 p := by
    have c253 : ((88 : UInt64) + 165).toNat = 253 := rfl
    have v64 := u64_add_toNat_noWrap (a := AccountView.dataPtr vaultPda) (b := 64) (by omega)
    have d64 := u64_add_toNat_noWrap (a := AccountView.dataPtr destTok) (b := 64) (by omega)
    unfold spansDisjoint at hV' hD'
    exact readU64_eq_of_memEqRange hi fun x hx => by
      unfold inSpan at hx
      refine hCpiFrame x (by omega) ?_ ?_
      · unfold inSpan
        omega
      · unfold inSpan
        omega
  refine ⟨sCpi, ?_, (cpiRd pfl _ cap hPflHi hDisjPV hDisjPD ⟨by omega, by omega⟩ (by omega)).trans capW,
    (cpiRd dex _ tc hDexHi hDisjDV hDisjDD ⟨by omega, by omega⟩ (by omega)).trans tcW,
    (cpiRd dex _ vb hDexHi hDisjDV hDisjDD ⟨by omega, by omega⟩ (by omega)).trans (by
      rw [hsW3, vbEq]
      exact SvmState.readU64_writeU64_same ..),
    hCpiVBal.trans (congrArg (· - amount) balV), hCpiDBal.trans (congrArg (· + amount) balT),
    fun x hx h1 h2 h3 h4 h5 => (hCpiFrame x hx h4 h5).trans (hW x (by
      simp only [stackOrRegion, not_or, Nat.not_lt]
      exact ⟨hx, ⟨⟨⟨not_false, h1⟩, h2⟩, h3⟩⟩))⟩
  unfold Core.VaultOps.handleWithdrawCollateral
  refine bind_step hParse (op7_req (by simp [hIxLen]) (bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) (bind_step ((requireWritable_ok_iff ..).mpr
    ⟨hPflWr, rfl⟩) (bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic))
    (bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) (bind_step
    ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) (bind_step
    (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault hMintOwn hVaultOwn)
    (bind_step ((requireKeyNe_ok_iff ..).mpr
    ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)))))))))))
  rw [hAmtLoad]
  refine op7_req (by simpa using hAmtPos) (bind_step hClkOk (bind_step ((stackAlloc_ok_iff 40 fc sClk sFc0).mpr
    ⟨hfc, hsFc0⟩) ?_))
  unfold Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr Core.Kernels.FreshCtx.set_nArr
    Core.Kernels.FreshCtx.set_trailStart Core.Kernels.FreshCtx.set_trailCnt
  rw [ite_eq_left (by decide : (1 : UInt64) > 0)]
  refine op7_st64 (op7_st64 (op7_st64 (op7_st64 (op7_st64 ?_))))
  rw [← hsFc5]
  refine bind_step hFreshOk (op7_ld64 ?_)
  have rdP (off : UInt64) (fit : off.toNat + 8 ≤ 976) :
      sF.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := off) (by omega)
    exact op7_readU64_of_eqHi hF (by omega) (by omega)
  have ⟨rCap, rLm, rIm, remN⟩ := And.intro (rdP PortfolioHeader.capitalOff (by decide)) (And.intro
    (rdP PortfolioHeader.totalLockedMmOff (by decide)) (And.intro (rdP PortfolioHeader.totalImOff (by decide))
      (u64_sub_toNat_noWrap hCapGe)))
  rw [rCap]
  refine bind_step (checkedSub64_succeeds _ amount _ sF (rCap ▸ hCapGe)) ?_
  unfold PortfolioHeader.get_totalLockedMm PortfolioHeader.get_totalIm PortfolioHeader.set_capital
    Dex.get_decimals Dex.get_vaultBump
  refine op7_ld64 (bind_step (checkedAdd64_succeeds _ _ _ (rLm.symm ▸ remN.symm ▸ hNoOvTot)) (op7_ld64 (op7_req (by
    rw [rLm, rIm]
    simpa [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (remN ▸ hNoOvTot), remN] using hImOk) ?_)))
  have dexByte (off : UInt64) (fit : off.toNat < 8) :
      sW3.readU8 (AccountView.dataPtr dex + off) = s.mem (AccountView.dataPtr dex + off) := hW _ fun h => by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr dex) (b := off) (by omega)
    simp only [stackOrRegion, inSpan, false_or] at h
    omega
  refine op7_st64 ?_
  rw [← hsW1]
  refine bind_step (fwd_subU64AtErr _ DexOff.totalCapital amount Err.arithmeticOverflow sW1
    (tcEq.symm ▸ hTotCapGe) (by omega : tc.toNat + 8 ≤ 2 ^ 64)).run ?_
  rw [← hsW2]
  refine bind_step (fwd_subU64AtErr _ DexOff.vaultBalance amount Err.arithmeticOverflow sW2
    (vbEq.symm ▸ hVaultBalGe) (by omega : vb.toNat + 8 ≤ 2 ^ 64)).run ?_
  rw [← hsW3]
  refine op7_ld8 (op7_ld8 ?_)
  rw [dexByte DexOff.decimals (by decide), dexByte DexOff.vaultBump (by decide)]
  exact hCpiRun

theorem findMktInTrailLoop_first (mkt lpKey : UInt64) (s : SvmState)
    (hND : s.mem mkt = ABI.nonDupMarker) (hKey : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey) :
    Core.Kernels.findMktInTrailLoop mkt lpKey 1 s = .ok mkt s := by
  have hND' : s.readU8 mkt = ABI.nonDupMarker := hND
  rw [Core.Kernels.findMktInTrailLoop]
  svm_fwd

/-- Op 7 account metas when an open leg trails in slot 7. -/
def withdrawOpenMetas (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey : Pubkey) : List TxAccMeta :=
  withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey ++ [⟨mktKey, false⟩]

private theorem freshLoop_open {p ctx progId mkt slot i0 : UInt64} {s : SvmState}
    {L : Leg} {M : Market}
    (hSkip : ∀ j : UInt64, j.toNat < 8 → j ≠ i0 →
      (Leg.read s (Core.Kernels.legPtrAt p j)).active = 0 ∨ (Leg.read s (Core.Kernels.legPtrAt p j)).side = SIDE_FLAT)
    (hL : Leg.read s (Core.Kernels.legPtrAt p i0) = L)
    (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (c0 : s.readU64 (ctx + 0) = progId) (c16 : s.readU64 (ctx + 16) = 0)
    (c24 : s.readU64 (ctx + 24) = mkt) (c32 : s.readU64 (ctx + 32) = 1)
    (hFc : ctx ≠ 0) (hmNe : mkt ≠ 0) (hND : s.mem mkt = ABI.nonDupMarker)
    (hKey : readPubkey s (AccountView.keyPtr mkt) = L.market)
    (hOwn : accOwner s mkt = readPubkey s progId)
    (hSz : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (hMag : M.magic = MAGIC_MARKET)
    (hOpen : L.active ≠ 0 ∧ L.side ≠ SIDE_FLAT ∧ L.lastRefreshSlot = slot ∧ L.bankruptMark = 0 ∧
      L.cachedMm.toNat ≤ L.lockedMm.toNat ∧ L.cachedMm = M.minMm ∧ L.cachedIm = M.minMm ∧
      L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ slot ∨ L.postOracle = 1) ∧ 0 < L.rawBasis.toNat ∧
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (young : Core.Kernels.Specs.YoungPrice M slot) :
    Core.Kernels.checkAllLegsFreshLoop p ctx slot 0 true s = .ok () s := by
  subst hL hM
  obtain ⟨act, side, fresh, hbk, lk, hcm, hci, hk, horac, hr, hoi⟩ := hOpen
  have cmaf0 (a b cc dd e : UInt64) : Core.Kernels.computeMarginWithAdlFloor 0 a b cc dd e s = .ok 0 s := by
    simp [Core.Kernels.computeMarginWithAdlFloor]
  have hreq (v : UInt64) (hv : v = (Market.read s (AccountView.dataPtr mkt)).minMm) :
      (v == if (decide ((Leg.read s (Core.Kernels.legPtrAt p i0)).rawBasis > 0) &&
        decide ((0 : UInt64) < (Market.read s (AccountView.dataPtr mkt)).minMm)) = true then
        (Market.read s (AccountView.dataPtr mkt)).minMm else 0) = true := by
    have h0 : (0 : UInt64).toNat = 0 := rfl
    by_cases hm0 : (0 : UInt64) < (Market.read s (AccountView.dataPtr mkt)).minMm
    · simp [hv, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (h0 ▸ hr)), hm0]
    · simp [hv, show (Market.read s (AccountView.dataPtr mkt)).minMm = 0 from
        UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun h => hm0 (UInt64.lt_iff_toNat_lt.mpr h))]
  have hv : Core.Kernels.verifyLegMktFresh p (Core.Kernels.legPtrAt p i0) ctx slot true s = .ok () s := by
    unfold Core.Kernels.verifyLegMktFresh Core.Kernels.FreshCtx.get_progId Core.Kernels.FreshCtx.get_mktArr
      Core.Kernels.FreshCtx.get_nArr Core.Kernels.FreshCtx.get_trailStart Core.Kernels.FreshCtx.get_trailCnt
    refine bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl ?_))))
    rw [c0, c16, c24, c32, ite_eq_right (by decide : ¬ ((0 : UInt64) > 0))]
    refine bind_step (a := (0 : UInt64)) rfl ?_
    dsimp only
    rw [ite_eq_right (by decide : ¬ ((0 : UInt64) != 0) = true), ite_eq_left (by decide : (1 : UInt64) > 0)]
    refine bind_step (findMktInTrailLoop_first mkt _ s hND hKey) (bind_step (guard (bne_iff_ne.mpr hmNe)) ?_)
    unfold Core.Kernels.verifyLegFreshAgainstMkt AccountView.dataLen
    refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩) (bind_step rfl (bind_step (guard (beq_iff_eq.mpr hSz))
      (bind_step rfl (bind_step (guard (beq_iff_eq.mpr hMag)) (bind_step rfl ?_)))))
    refine bind_step (load_sideSel s _ _ Market.kLongOff Market.kShortOff _ _ rfl rfl)
      (bind_step rfl (bind_step rfl ?_))
    rw [ite_eq_left (Bool.or_true _)]
    refine bind_step (guard (beq_iff_eq.mpr hbk)) (bind_step (guard (beq_iff_eq.mpr hk))
      (bind_step rfl (bind_step rfl (bind_step (guard ((Bool.or_eq_true _ _).mpr
        (horac.imp bne_iff_ne.mpr beq_iff_eq.mpr)))
      (bind_step (Core.Kernels.Specs.requireYoungPrice_run (fun _ => young)) (bind_step rfl (bind_step (load_sideSel s _ _ Market.oiLongOff Market.oiShortOff _ _ rfl rfl)
      (bind_step (load_sideSel s _ _ Market.rawBasisLongOff Market.rawBasisShortOff _ _ rfl rfl)
      (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl ?_))))))))))))
    have hoi' : (if s.readU8 (Core.Kernels.legPtrAt p i0 + Leg.sideOff) = SIDE_LONG then
        s.readU64 (AccountView.dataPtr mkt + Market.oiLongOff)
      else s.readU64 (AccountView.dataPtr mkt + Market.oiShortOff)) = 0 := hoi
    rw [hoi']
    refine bind_step (effQ_zero_oi _ _ _) (bind_step (cmaf0 _ _ _ _ _) (bind_step rfl (bind_step (guard (hreq _ hcm))
      ?_)))
    rw [ite_eq_left rfl]
    exact bind_step (cmaf0 _ _ _ _ _) (bind_step rfl (guard (hreq _ hci)))
  suffices loop : ∀ j : UInt64, Core.Kernels.checkAllLegsFreshLoop p ctx slot j true s = .ok () s from loop 0
  intro j
  induction j using Core.Kernels.checkAllLegsFreshLoop.induct p with
  | case1 j h =>
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_left h]
    rfl
  | case2 j h next =>
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right h]
    refine bind_step rfl ?_
    by_cases hj : j = i0
    · subst j
      rw [ite_eq_left (bne_iff_ne.mpr act : (s.readU8 (Core.Kernels.legPtrAt p i0 + Leg.activeOff) != 0) = true)]
      refine bind_step rfl ?_
      rw [ite_eq_left (bne_iff_ne.mpr side : (s.readU8 (Core.Kernels.legPtrAt p i0 + Leg.sideOff) != SIDE_FLAT) = true)]
      refine bind_step rfl (bind_step (guard (beq_iff_eq.mpr fresh)) (bind_step rfl (bind_step rfl (bind_step rfl
        (bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hbk,
          decide_eq_true (UInt64.le_iff_toNat_le.mpr lk)⟩)) ?_)))))
      rw [ite_eq_left (bne_iff_ne.mpr hFc : (ctx != 0) = true)]
      exact bind_step hv next
    · have hLt : j.toNat < 8 := Nat.lt_of_not_le fun e => h (UInt64.le_iff_toNat_le.mpr e)
      by_cases hA : (s.readU8 (Core.Kernels.legPtrAt p j + Leg.activeOff) != 0) = true
      · rw [ite_eq_left hA]
        refine bind_step rfl ?_
        rw [ite_eq_right (fun e => bne_iff_ne.mp e ((hSkip j hLt hj).resolve_left (bne_iff_ne.mp hA)) :
          ¬ (s.readU8 (Core.Kernels.legPtrAt p j + Leg.sideOff) != SIDE_FLAT) = true)]
        exact next
      · rw [ite_eq_right hA]
        exact next

theorem op7_withdraw_open_constructive (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
    mktKey : Pubkey) (d f dst mnt vlt m1 : ChainAcct) (ix : ByteArray) (amount : UInt64) (bounds : AgaveTxBounds c
    (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey) [ownerKey] ix) (distinct :
    [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey, mktKey].Nodup) (hd : c.accts dexKey = some d) (hf :
    c.accts pflKey = some f) (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts
    vaultKey = some vlt) (hm1 : c.accts mktKey = some m1) (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral)
    (ixLen : 9 ≤ ix.size) (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat) (owner : d.owner = pid
    ∧ f.owner = pid) (m1own : m1.owner = pid) (m1sz : m1.data.size = Market.size.toNat) (m1magic : (Market.readBytes
    m1.data).magic = MAGIC_MARKET) (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).owner = ownerKey)
    (tokId : tokKey = splTokenProgId) (dexMint : (Dex.readBytes d.data).quoteMint = mintKey) (dexVault : (Dex.readBytes
    d.data).vaultPda = vaultKey) (idx : UInt64) (idxLt : idx.toNat < 8) (flat8 : ∀ j : UInt64, j.toNat < 8 → j ≠ idx →
    (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨ (portfolioLayout.readSlotBytes f.data j.toNat).side =
    SIDE_FLAT) (openLeg : let l := portfolioLayout.readSlotBytes f.data idx.toNat
    let M := Market.readBytes m1.data
    l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = mktKey ∧ l.lastRefreshSlot = c.slot ∧ l.bankruptMark = 0 ∧
    l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm = M.minMm ∧ l.cachedIm = M.minMm ∧ l.entryK = (if l.side =
    SIDE_LONG then M.kLong else M.kShort) ∧ (M.lastOracleSlot ≠ c.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧ (if
    l.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) (young : Core.Kernels.Specs.YoungPrice (Market.readBytes
    m1.data) c.slot) (capGe : amount.toNat ≤ (PortfolioHeader.readBytes
    f.data).capital.toNat) (noOv : ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
    (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) (imOk : (PortfolioHeader.readBytes
    f.data).totalIm.toNat ≤ ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
    (PortfolioHeader.readBytes f.data).totalLockedMm.toNat) (totCapGe : amount.toNat ≤ (Dex.readBytes
    d.data).totalCapital.toNat) (vaultBalGe : amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat) (splOwn :
    vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId) (splSz : vlt.data.size = 165
    ∧ mnt.data.size = 82 ∧ dst.data.size = 165) (mintInit : byteArrayRead mnt.data 45 = 1) (mintDec : byteArrayRead
    mnt.data 44 = (Dex.readBytes d.data).decimals) (vaultSt : byteArrayRead vlt.data 108 = 1) (destSt :
    byteArrayRead dst.data 108 = 1) (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey) (destMint :
    byteArrayReadPubkey dst.data 0 = mintKey) (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32
    dst.data 109 = 0) (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey) (splBal : amount.toNat ≤
    vlt.splAmount.toNat) (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64) (pda : pdaDerive (pda3SeedsBytes
    TAG_DEX_VAULT dexKey (Dex.readBytes d.data).vaultBump) (pubkeyToBytes pid) = pubkeyToBytes vaultKey) (offCurve :
    ConcreteIsOffCurvePda vaultKey)
    (vaultDelegate : byteArrayReadU32 vlt.data 72 = 1 → byteArrayReadPubkey vlt.data 76 ≠ vaultKey) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (withdrawOpenMetas dexKey pflKey
    ownerKey destKey mintKey vaultKey tokKey mktKey) [ownerKey] ix pid) = .ok () t ∧ (∀ (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop) (matcherIxGuard : ByteArray → Prop), allowedSigners
    ownerKey ∧ ¬ isOffCurve ownerKey → ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners
    allowedInboundPdas matcherIxGuard c (commitTx c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey
    tokKey mktKey) [ownerKey] t) [ownerKey]) ∧ (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
    (commitTx c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey) [ownerKey] t).accts
    key = c.accts key) ∧
    (let post := commitTx c (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey)
      [ownerKey] t
    ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧ post.accts vaultKey = some vlt' ∧
    post.accts destKey = some dst' ∧ d'.owner = pid ∧ f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧
    d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧ vlt'.data.size = vlt.data.size ∧ dst'.data.size =
    dst.data.size ∧ (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧ (Dex.readBytes
    d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧ (PortfolioHeader.readBytes f'.data).capital =
    (PortfolioHeader.readBytes f.data).capital - amount ∧ vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount =
    dst.splAmount + amount) := by
  let metas := withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey mktKey
  let b : TxSlotBundle c metas [ownerKey] ix pid 8 :=
    AgaveConstructiveStep.ofBounds bounds (by simpa [metas, withdrawOpenMetas, withdrawMetas] using distinct)
  have nd (i : Fin 8) : b.nonDup i = true := rfl
  have fF (i : Fin 8) := slotFacts b i.isLt rfl
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : b.acct 0 = d ∧ b.acct 1 = f ∧ b.acct 3 = dst ∧ b.acct 4 = mnt ∧
      b.acct 5 = vlt ∧ b.acct 7 = m1 :=
    ⟨slot_acct b hd, slot_acct b hf, slot_acct b hdst, slot_acct b hmnt, slot_acct b hvlt, slot_acct b hm1⟩
  obtain ⟨g0, g1, g3, g4, g5, g7⟩ : Dex.size.toNat ≤ (b.acct 0).data.size ∧
      portfolioLayout.totalSize.toNat ≤ (b.acct 1).data.size ∧ 165 ≤ (b.acct 3).data.size ∧
      82 ≤ (b.acct 4).data.size ∧ 165 ≤ (b.acct 5).data.size ∧ Market.size.toNat ≤ (b.acct 7).data.size :=
    ⟨Nat.le_of_eq size.1.symm, Nat.le_of_eq size.2.symm, Nat.le_of_eq splSz.2.2.symm, Nat.le_of_eq splSz.2.1.symm,
      Nat.le_of_eq splSz.1.symm, Nat.le_of_eq m1sz.symm⟩
  have dis (i j : Fin 8) (h : i ≠ j) {u v : UInt64} (hu : u.toNat ≤ (b.acct i).data.size)
      (hv : v.toNat ≤ (b.acct j).data.size) := slot_disj88 b h rfl rfl hu hv
  have wr (i : Fin 8) (hi : (metas[i.val]'i.isLt).isWritable = true := by rfl) :
      metaIsWritable metas (b.key i) = true := metaIsWritable_of_getElem metas i.isLt hi
  have preD := Dex.readBytes_eq_read_pre b (nd 0) g0
  obtain ⟨preH, preL, -⟩ := portfolioLayout.readBytes_pre b (nd 1) g1
  have preM := Market.readBytes_eq_read_pre b (nd 7) g7
  change PortfolioHeader.readBytes (b.acct 1).data = PortfolioHeader.read b.sPre (b.dataPtr 1) at preH
  have k0 : accKey b.sPre (b.slotPtr 0) = dexKey := (fF 0).key
  have k5 : accKey b.sPre (b.slotPtr 5) = vaultKey := (fF 5).key
  simp only [preD, preH] at magic linked dexMint dexVault capGe noOv imOk totCapGe vaultBalGe
  simp only [preD, dex_decimals_eq, dex_bump_eq] at mintDec pda
  rw [← k0, ← k5] at pda
  have hSp : b.sPre.stackSp = 0x300000000 := rfl
  have hb := bounds.2.2
  have hIx : (ixSlice b).len.toNat = ix.size := Nat.mod_eq_of_lt (by omega)
  have keys : destKey ≠ vaultKey ∧ mintKey ≠ destKey ∧ mintKey ≠ vaultKey := by grind [List.nodup_cons]
  let b7 : TxSlotBundle c metas [ownerKey] ix pid 7 := ⟨bounds, Nat.le_succ 7,
    fun _ => true, fun i _ => b.hNonDup ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ rfl⟩
  have fitS (i : Fin 8) {w : Nat} (hw : w ≤ (b.acct ⟨i.val, i.isLt⟩).data.size) :
      (b.slotPtr i.val).toNat + 88 + w < 2 ^ 64 := by
    have := (fF i).fits
    omega
  have core := op7_core_withdraw_open (dex := b.slotPtr (0 : Fin 8).val) (pfl := b.slotPtr (1 : Fin 8).val)
    (owner := b.slotPtr (2 : Fin 8).val) (destTok := b.slotPtr (3 : Fin 8).val) (mint := b.slotPtr (4 : Fin 8).val)
    (vaultPda := b.slotPtr (5 : Fin 8).val) (tokProg := b.slotPtr (6 : Fin 8).val) (ix := ixSlice b)
    (progId := b.progIdPtr) (amount := amount) (trailStart := b.slotPtr (7 : Fin 8).val) (s := b.sPre)
    (parse7_exists b7 (fun _ => rfl)) rfl rfl (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      all_goals exact op7_callerAccount b (nd _))
    (dis 5 3 (u := 165) (v := 165) (by decide) g5 g3) (dis 5 4 (u := 165) (v := 82) (by decide) g5 g4) (dis 3 4 (u :=
      165) (v := 82) (by decide) g3 g4)
    (op7_callerWritable b (nd 5) (wr 5 rfl)) (op7_callerWritable b (nd 3) (wr 3 rfl)) rfl (hSp ▸ by decide) (hSp ▸ by
      decide)
    (show (0 : UInt64) ≤ MAX_TX_DATA_ALLOC by decide)
    (show (pubkeyToBytes pid).length = 32 by simp [pubkeyToBytes, u64ToLeBytes]) (fF 0).above (Nat.le_of_lt (fitS 0 g0))
    (fF 1).above (Nat.le_of_lt (fitS 1 g1)) (fF 6).above (fitS 6 (Nat.zero_le _)) (fF 5).above (fitS 5 g5)
    (fF 4).above (fitS 4 g4) (fF 3).above (fitS 3 g3) (dis 0 1 (by decide) g0 g1)
    (dis 0 5 (by decide) g0 g5) (dis 0 4 (by decide) g0 g4) (dis 0 3 (by decide) g0 g3) (dis 0 6 (v := 0) (by decide)
    g0 (Nat.zero_le _)) (dis 1 5 (by decide) g1 g5) (dis 1 4 (by decide) g1 g4) (dis 1 3 (by decide) g1 g3) (dis 1 6
    (v := 0) (by decide) g1 (Nat.zero_le _)) (data_field_disj b (i := 5) (j := 3) (by decide) (nd 5) (nd 3)
    (splSz.1 ▸ by decide) (splSz.2.2 ▸ by decide)) (UInt64.le_iff_toNat_le.mpr (hIx ▸ ixLen))
    ((readIxWord b 1 ixLen).trans ixAmt) (UInt64.lt_iff_toNat_lt.mpr amtPos)
      ((fF 2).signer_ne (List.mem_singleton_self _))
    ((fF 0).writable_ne (wr 0 rfl)) ((fF 1).writable_ne (wr 1 rfl)) ((fF 5).writable_ne (wr 5 rfl))
    ((fF 3).writable_ne (wr 3 rfl)) ((fF 0).owned owner.1) ((fF 0).dataLen.trans (congrArg _ size.1)) magic.1
    ((fF 1).owned owner.2) ((fF 1).dataLen.trans (congrArg _ size.2)) magic.2 (k0.trans linked.1.symm)
    ((fF 2).key.trans linked.2.symm) (fF 6).marker (fF 4).marker (fF 5).marker ((fF 6).key.trans tokId)
    ((fF 4).key.trans dexMint.symm) (k5.trans dexVault.symm) (fun e => keys.1 ((fF 3).key.symm.trans (e.trans k5)))
    (fun e => keys.2.1 ((fF 4).key.symm.trans (e.trans (fF 3).key)))
    (fun e => keys.2.2 ((fF 4).key.symm.trans (e.trans k5))) (hSp ▸ by decide) ?hLoop capGe noOv imOk totCapGe
    vaultBalGe ((fF 5).owner.trans splOwn.1) ((fF 4).owner.trans splOwn.2.1) ((fF 3).owner.trans splOwn.2.2)
    ((fF 5).dataLen.trans (congrArg _ splSz.1)) ((fF 4).dataLen.trans (congrArg _ splSz.2.1))
    ((fF 3).dataLen.trans (congrArg _ splSz.2.2)) (((fF 4).readU8 45 (splSz.2.1 ▸ by decide)).trans mintInit)
    (((fF 4).readU8 44 (splSz.2.1 ▸ by decide)).trans mintDec) (((fF 5).readU8 108 (splSz.1 ▸ by decide)).trans
    vaultSt) (((fF 3).readU8 108 (splSz.2.2 ▸ by decide)).trans destSt) (by
      have h := ((fF 5).readPubkey 0 (splSz.1 ▸ by decide)).trans (vaultMint.trans (fF 4).key.symm)
      simpa only [u64_add_0] using h) (by
      have h := ((fF 3).readPubkey 0 (splSz.2.2 ▸ by decide)).trans (destMint.trans (fF 4).key.symm)
      simpa only [u64_add_0] using h) (((fF 5).readU32 109 (splSz.1 ▸ by decide)).trans vaultNN)
    (((fF 3).readU32 109 (splSz.2.2 ▸ by decide)).trans destNN)
    (by
      intro tag eq
      exact vaultDelegate ((((fF 5).readU32 72 (splSz.1 ▸ by decide)).symm.trans tag))
        (((fF 5).readPubkey 76 (splSz.1 ▸ by decide)).symm.trans (eq.trans k5)))
    (((fF 5).readPubkey 32 (splSz.1 ▸ by decide)).trans (vaultAuth.trans k5.symm))
    ((fF 5).splAmount (splSz.1 ▸ by decide) ▸ splBal) ((fF 3).splAmount (splSz.2.2 ▸ by decide) ▸ splNoOv) pda
    (k5 ▸ offCurve)
  case hLoop =>
    intro fc sF0 hfc hAg r0 _ r16 r24 r32 hsp _ _ _ _ _ _
    have hfcNe : fc ≠ 0 := by
      intro e
      rw [e, hSp] at hfc
      simp at hfc
    subst hsp
    refine ⟨sF0, ?_, by
        rw [hfc, hSp]
        decide, Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have frame : MemStackOr b.sPre sF0 (fun _ => False) := fun x h => hAg x (Nat.le_of_not_gt (h ∘ Or.inl))
    have disP := b.disj_progId (nd 7)
    have hiP : STACK_MEM_HI.toNat ≤ b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 ≤ 2 ^ 64 :=
      ⟨Nat.le_trans (fF 7).above (by omega), by omega⟩
    have span : SpanValid (b.slotPtr 7) 88 := by
      have s7 := (b.slot_spanValid (nd 7)).2
      rw [m1sz] at s7
      exact SpanValid.mono (by decide) s7
    have hdr := CpiBufAuto.HdrEq.of_unchanged span (fun x hx => (hAg x (Nat.le_trans span.1 hx.1)).symm)
    have hM := (Market.read_eq_of_memStackOr ((fF 7).spanValid g7) frame (by simp)).trans preM.symm
    have fSpan : SpanValid (b.dataPtr (1 : Fin 8).val) portfolioLayout.totalSize := by
      have v := (b.slot_spanValid (nd 1)).1
      rwa [size.2] at v
    have hL (j : UInt64) (hj : j.toNat < 8) :
        Leg.read sF0 (Core.Kernels.legPtrAt (b.dataPtr (1 : Fin 8).val) j) =
          portfolioLayout.readSlotBytes (b.acct 1).data j.toNat :=
      (leg_read_of_frame fSpan hj frame).trans
        (by simpa only [UInt64.ofNat_toNat] using (preL j.toNat hj).symm)
    have hmNe : b.slotPtr (7 : Fin 8).val ≠ 0 := fun e => absurd (e ▸ (fF 7).above) (by decide)
    exact freshLoop_open (fun j hj hne => (hL j hj).symm ▸ flat8 j hj hne) (hL idx idxLt) hM
      r0 r16 r24 r32 hfcNe hmNe ((hAg _ (fF 7).above).trans (fF 7).marker)
      ((hdr.key.trans (fF 7).key).trans openLeg.2.2.1.symm)
      (hdr.owner.trans (((fF 7).owner.trans (m1own.trans b.lift_progId.symm)).trans
        (op7_readPubkey_of_eqHi hAg hiP.1 hiP.2).symm))
      (hdr.dataLen.trans ((fF 7).dataLen.trans (congrArg _ m1sz))) m1magic
      ⟨openLeg.1, openLeg.2.1, openLeg.2.2.2.1, openLeg.2.2.2.2.1, openLeg.2.2.2.2.2.1,
        openLeg.2.2.2.2.2.2.1, openLeg.2.2.2.2.2.2.2.1, openLeg.2.2.2.2.2.2.2.2.1, openLeg.2.2.2.2.2.2.2.2.2.1,
        openLeg.2.2.2.2.2.2.2.2.2.2.1, openLeg.2.2.2.2.2.2.2.2.2.2.2⟩ young
  obtain ⟨t, run, capOut, totalOut, vaultOut, srcOut, dstOut, frame⟩ := core
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    refine (route_serialized bounds (by omega)).trans ?_
    rw [ixOp]
    exact run
  have dIn {i : Fin 8} (hi : i ∈ ([0, 1, 3, 5] : List (Fin 8))) {o w : UInt64}
      (fit : o.toNat + w.toNat ≤ (b.acct i).data.size) {x : UInt64} (hx : inSpan (b.dataPtr i.val + o) w x) :
      dirtyData b [0, 1, 3, 5] x := in_dirtyData_padded hi rfl (Nat.le_trans fit (Nat.le_add_right _ _)) hx
  have mem : MemStackOr b.sPre t (dirtyData b [0, 1, 3, 5]) := fun x h => frame x (Nat.le_of_not_gt (not_or.mp h).1)
    (fun hx => (not_or.mp h).2 (dIn (i := 1) (by simp) (Nat.le_trans (by decide) g1) hx))
    (fun hx => (not_or.mp h).2 (dIn (i := 0) (by simp) (Nat.le_trans (by decide) g0) hx))
    (fun hx => (not_or.mp h).2 (dIn (i := 0) (by simp) (Nat.le_trans (by decide) g0) hx))
    (fun hx => (not_or.mp h).2 (dIn (i := 5) (by simp) (Nat.le_trans (by decide) g5) hx))
    (fun hx => (not_or.mp h).2 (dIn (i := 3) (by simp) (Nat.le_trans (by decide) g3) hx))
  have ⟨rb0, rb1, rb3, rb5⟩ := And.intro (fwd_commitTx_readback mem ⟨rfl, wr 0 rfl⟩)
    (And.intro (fwd_commitTx_readback mem ⟨rfl, wr 1 rfl⟩)
      (And.intro (fwd_commitTx_readback mem ⟨rfl, wr 3 rfl⟩) (fwd_commitTx_readback mem ⟨rfl, wr 5 rfl⟩)))
  refine ⟨t, disp, fun _ _ _ _ _ h => AgaveConstructiveStep.target_of_ok b (fun _ hk => (List.mem_singleton.mp hk) ▸ h)
    disp, fun k h0 h1 h3 h5 => commitTx_not_writable_eq _ _ _ _ (by simp [withdrawOpenMetas, withdrawMetas,
      metaIsWritable, beq_false_of_ne h0.symm, beq_false_of_ne h1.symm, beq_false_of_ne h3.symm,
      beq_false_of_ne h5.symm]),
    _, _, _, _, rb0.lookup, rb1.lookup, rb5.lookup, rb3.lookup, rb0.owner_eq.trans owner.1,
    rb1.owner_eq.trans owner.2, rb5.owner_eq, rb3.owner_eq, rb0.data_size_eq, rb1.data_size_eq, rb5.data_size_eq,
    rb3.data_size_eq,
    (congrArg Dex.totalCapital (rb0.readStruct (svm_codec Dex) g0)).trans (totalOut.trans
      (congrArg (· - amount) (congrArg Dex.totalCapital preD.symm))),
    (congrArg Dex.vaultBalance (rb0.readStruct (svm_codec Dex) g0)).trans (vaultOut.trans
      (congrArg (· - amount) (congrArg Dex.vaultBalance preD.symm))),
    (congrArg PortfolioHeader.capital (rb1.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) g1))).trans
      (capOut.trans (congrArg (· - amount) (congrArg PortfolioHeader.capital preH.symm))),
    (commitSlot_readU64 (off := 64) rb5 (Nat.le_trans (by decide) g5)).trans (srcOut.trans
      (congrArg (· - amount) ((fF 5).splAmount (splSz.1 ▸ by decide)))),
    (commitSlot_readU64 (off := 64) rb3 (Nat.le_trans (by decide) g3)).trans (dstOut.trans
      (congrArg (· + amount) ((fF 3).splAmount (splSz.2.2 ▸ by decide))))⟩

/-- The refreshed sibling leg satisfies every Op 7 open-leg freshness precondition. -/
private theorem refreshedL_open (L : Leg) (M : Market) (H : PortfolioHeader) (slot slot4 : UInt64)
    (sibKey : Pubkey) (h4 : slot = slot4) (hact : L.active ≠ 0) (hside : L.side ≠ SIDE_FLAT)
    (hmk : L.market = sibKey) (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort))
    (hr : 0 < L.rawBasis.toNat) (hoi : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hlk : M.minMm.toNat ≤ (lockRebal L.lockedMm M.minMm H.capital H.totalLockedMm).1.toNat) :
    let l := refreshedL L M H slot
    l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = sibKey ∧ l.lastRefreshSlot = slot4 ∧ l.bankruptMark = 0 ∧
      l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm = M.minMm ∧ l.cachedIm = M.minMm ∧
      l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ slot4 ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      (if l.side = SIDE_LONG then M.oiLong else M.oiShort) = 0 :=
  ⟨hact, hside, hmk, h4, rfl, hlk, rfl, rfl, hk, by
    by_cases h : (M.lastOracleSlot == slot) = true
    · exact .inr (by
        show (if (M.lastOracleSlot == slot) = true then (1 : UInt8) else 0) = 1
        simp [h])
    · exact .inl fun e => h (h4 ▸ beq_iff_eq.mpr e), hr, hoi⟩

section Main
variable {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
  {matcherIxGuard : ByteArray → Prop}

/-- Byte-level hypotheses on the two markets and the user's two-leg portfolio (`m0` at `idx0`, sibling `m1` at
    `idx1`). The sibling's price is no older than its `maxStaleness`, or the sibling is winding down
    (Op 14 winds down any market whose price has gone old). -/
def TwoMktHyps (slot : UInt64) (mktKey sibKey : Pubkey) (mD sD fD : ByteArray) (idx0 idx1 amount : UInt64) : Prop :=
  let M := Market.readBytes mD
  let S := Market.readBytes sD
  let H := PortfolioHeader.readBytes fD
  let l0 := portfolioLayout.readSlotBytes fD idx0.toNat
  let l1 := portfolioLayout.readSlotBytes fD idx1.toNat
  let cH := clearedH H l0
  let rH := refreshedH cH l1 S.minMm
  M.status = STATUS_ACTIVE ∧ M.lastOracleSlot.toNat + M.maxStaleness.toNat < slot.toNat ∧ idx0.toNat < 8 ∧
  (∀ j < idx0.toNat, (portfolioLayout.readSlotBytes fD j).active = 0 ∨ (portfolioLayout.readSlotBytes fD j).marketId ≠
    M.marketId) ∧ (l0.active ≠ 0 ∧ l0.marketId = M.marketId ∧ l0.market = mktKey ∧ l0.side ≠ SIDE_FLAT ∧ 0 <
    l0.rawBasis.toNat) ∧ (l0.entryK = (if l0.side = SIDE_LONG then M.kLong else M.kShort) ∧ l0.posPnl = 0) ∧
  M.oiLong = 0 ∧ M.oiShort = 0 ∧ l0.rawBasis = (if l0.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) ∧
  (if l0.side = SIDE_LONG then M.rawBasisShort else M.rawBasisLong) = 0 ∧ M.activeLegs = 1 ∧ M.totalPosPnl ≠ 0 ∧
  ((if H.totalMm ≥ l0.cachedMm then H.totalMm - l0.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64 ∧ (if H.totalIm ≥
    l0.cachedIm then H.totalIm - l0.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64 ∧ l0.lockedMm.toNat ≤
    H.totalLockedMm.toNat ∧ H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) ∧ (S.status = STATUS_ACTIVE ∨ S.status =
    STATUS_WINDDOWN) ∧ Core.Kernels.Specs.YoungPrice S slot ∧ idx1.toNat < 8 ∧ idx1 ≠ idx0 ∧ (∀ j < idx1.toNat, j ≠ idx0.toNat →
    (portfolioLayout.readSlotBytes fD j).active = 0 ∨ (portfolioLayout.readSlotBytes fD j).marketId ≠ S.marketId) ∧
  (l1.active ≠ 0 ∧ l1.marketId = S.marketId ∧ l1.market = sibKey ∧ l1.side ≠ SIDE_FLAT ∧ 0 < l1.rawBasis.toNat) ∧
  (l1.entryK = (if l1.side = SIDE_LONG then S.kLong else S.kShort) ∧ l1.posPnl = 0) ∧ ((if l1.side = SIDE_LONG then
    S.oiLong else S.oiShort) = 0) ∧ ((if cH.totalMm ≥ l1.cachedMm then cH.totalMm - l1.cachedMm else 0).toNat +
    S.minMm.toNat < 2 ^ 64 ∧ (if cH.totalIm ≥ l1.cachedIm then cH.totalIm - l1.cachedIm else 0).toNat + S.minMm.toNat <
    2 ^ 64 ∧ l1.lockedMm.toNat ≤ cH.totalLockedMm.toNat ∧ cH.capital.toNat + cH.totalLockedMm.toNat < 2 ^ 64) ∧
  S.minMm.toNat ≤ (lockRebal l1.lockedMm S.minMm cH.capital cH.totalLockedMm).1.toNat ∧ (∀ j < 8, j ≠ idx0.toNat → j ≠
    idx1.toNat → (portfolioLayout.readSlotBytes fD j).active = 0 ∨ (portfolioLayout.readSlotBytes fD j).side =
    SIDE_FLAT) ∧ amount.toNat ≤ rH.capital.toNat ∧ (rH.capital.toNat - amount.toNat) + rH.totalLockedMm.toNat < 2 ^ 64
  ∧ rH.totalIm.toNat ≤ (rH.capital.toNat - amount.toNat) + rH.totalLockedMm.toNat

/-- **Issue #44 Finding 1.** Op 14->13->16 exit of `mktKey`, permissionless Op 10 sibling refresh, then Op 7 withdraw.
-/
theorem multiMarket_withdraw_stale_sibling_ok (c : Chain) (pid dexKey mktKey sibKey pflKey ownerKey destKey mintKey
    vaultKey tokKey : Pubkey) (d m sb f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (hc : ChainDataBounded c) (distinct : [dexKey, mktKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey,
    sibKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hsb : c.accts sibKey = some sb)
    (hf : c.accts pflKey = some f) (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid) (sbown : sb.owner =
    pid) (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧ f.data.size =
    portfolioLayout.totalSize.toNat) (sbsz : sb.data.size = Market.size.toNat) (magic : (Dex.readBytes d.data).magic =
    MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧ (PortfolioHeader.readBytes f.data).magic =
    MAGIC_PORTFOLIO) (sbmagic : (Market.readBytes sb.data).magic = MAGIC_MARKET) (linked : (Market.readBytes
    m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey) (sblinked : (Market.readBytes sb.data).dex =
    dexKey) (pflOwner : (PortfolioHeader.readBytes f.data).owner = ownerKey) (idx0 idx1 : UInt64) (hyp : TwoMktHyps
    c.slot mktKey sibKey m.data sb.data f.data idx0 idx1 amount) (spl : WithdrawSplFacts pid dexKey mintKey vaultKey
    tokKey d dst mnt vlt ix amount) (hSign : allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey) (totCapGe :
    amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat) : ∃ c3 c4 t, AT pid isOffCurve isProgPda allowedSigners
    allowedInboundPdas matcherIxGuard c c3 ∧ AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas
    matcherIxGuard c3 c4 ∧ c4.slot = c.slot ∧ (∃ f4, c4.accts pflKey = some f4 ∧ portfolioLayout.readSlotBytes f4.data
    idx1.toNat = refreshedL (portfolioLayout.readSlotBytes f.data idx1.toNat) (Market.readBytes sb.data) (clearedH
    (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat)) c.slot ∧
    (portfolioLayout.readSlotBytes f4.data idx1.toNat).lastRefreshSlot = c.slot ∧ (portfolioLayout.readSlotBytes
    f4.data idx1.toNat).active ≠ 0 ∧ (portfolioLayout.readSlotBytes f4.data idx1.toNat).side ≠ SIDE_FLAT) ∧
    Core.dispatch ACC_MEM_LO (serializeTx c4 (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
    sibKey) [ownerKey] ix pid) = .ok () t ∧ AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas
    matcherIxGuard c (commitTx c4 (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey)
    [ownerKey] t) ∧
    let post := commitTx c4 (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey)
      [ownerKey] t
    ∃ m' d' f' vlt' dst', post.accts mktKey = some m' ∧ post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
    post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ Market.readBytes m'.data = resolvedM (clearedM
    (windM (Market.readBytes m.data)) (portfolioLayout.readSlotBytes f.data idx0.toNat)) ∧ (Dex.readBytes
    d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧ (PortfolioHeader.readBytes f'.data).capital =
    (refreshedH (clearedH (PortfolioHeader.readBytes f.data) (portfolioLayout.readSlotBytes f.data idx0.toNat))
    (portfolioLayout.readSlotBytes f.data idx1.toNat) (Market.readBytes sb.data).minMm).capital - amount ∧
    vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  unfold TwoMktHyps at hyp
  dsimp only at hyp
  obtain ⟨active, stale, idx0Lt, first0, target0, settled0, ol, os, rbEq, rbOther, legsOne, pnl, ⟨mmFits0, imFits0,
    lockFits0, capFits0⟩, sbLive, sbYoung, idx1Lt, ne01, first1, target1, settled1, zeroOi1, ⟨mmFits1, imFits1, lockFits1,
    capFits1⟩, lockOk, otherFlat, capGe, noOv, imOk⟩ := hyp
  obtain ⟨⟨hdm, hdp, hmf, hds, hms, hsf⟩, dne, mne, vne, kne⟩ : (dexKey ≠ mktKey ∧ dexKey ≠ pflKey ∧ mktKey ≠ pflKey ∧
      dexKey ≠ sibKey ∧ mktKey ≠ sibKey ∧ sibKey ≠ pflKey) ∧ (destKey ≠ dexKey ∧ destKey ≠ mktKey ∧ destKey ≠ sibKey ∧
      destKey ≠ pflKey) ∧ (mintKey ≠ dexKey ∧ mintKey ≠ mktKey ∧ mintKey ≠ sibKey ∧ mintKey ≠ pflKey) ∧ (vaultKey ≠
      dexKey ∧ vaultKey ≠ mktKey ∧ vaultKey ≠ sibKey ∧ vaultKey ≠ pflKey) ∧ (mktKey ≠ dexKey ∧ mktKey ≠ pflKey ∧ mktKey
      ≠ destKey ∧ mktKey ≠ vaultKey) := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false, List.nodup_nil, and_true] at distinct
    grind
  obtain ⟨c3, tr3, cdb3, sl3, fr3, d3, m3, f3, hd3, hm3, hf3, od3, om3, of3, sd3, sm3, sf3, rd3, rm3, rf3, rz3,
    ro3⟩ := prefixClear c pid dexKey mktKey pflKey d m f hc
      (distinct.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))) hd hm hf owner size magic
      linked active stale idx0 idx0Lt first0 target0 settled0 ol os rbEq rbOther legsOne pnl mmFits0 imFits0 lockFits0
      capFits0
  change Dex.readBytes d3.data = _ at rd3
  change Market.readBytes m3.data = _ at rm3
  change PortfolioHeader.readBytes f3.data = _ at rf3
  have hL1 := ro3 _ idx1Lt fun e => ne01 (UInt64.toNat_inj.mp e)
  have bounds := bounds_of_cdb c3 (op17Metas dexKey sibKey pflKey) refreshIx cdb3 (by simp [op17Metas]) (by decide)
  have first3 : ∀ j < idx1.toNat, (portfolioLayout.readSlotBytes f3.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes f3.data j).marketId ≠ (Market.readBytes sb.data).marketId := fun j hj => by
    by_cases hji : j = idx0.toNat
    · exact hji ▸ .inl (congrArg Leg.active rz3)
    · exact (ro3 j (by omega) hji).symm ▸ first1 j hj hji
  obtain ⟨refreshState, refreshRun, ⟨d4, sb4, f4, hd4, hsb4, hf4, od4, osb4, of4, sd4, ssb4, sf4, rd4, rsb4, rh4,
    rl4, ro4, _⟩, refreshFrame⟩ := op10_refreshLeg_constructive c3 pid dexKey sibKey pflKey d3 sb f3 bounds
      (by simpa [List.nodup_cons, List.mem_cons, not_or] using ⟨⟨hds, hdp⟩, hsf⟩)
      hd3 ((fr3 sibKey hds.symm hms.symm hsf).trans hsb) hf3 ⟨od3, sbown, of3⟩ ⟨sd3.trans size.1, sbsz,
      sf3.trans size.2.2⟩ idx1 ⟨⟨rd3 ▸ magic.1, sbmagic, rf3 ▸ magic.2.2⟩, ⟨sblinked, rf3 ▸ linked.2⟩, sbLive, idx1Lt,
        first3, (by simpa only [hL1] using target1), (by simpa only [hL1] using settled1),
        (by simpa only [hL1] using zeroOi1), (by simpa only [hL1, rf3] using mmFits1),
        (by simpa only [hL1, rf3] using imFits1), (by simpa only [hL1, rf3] using lockFits1),
        (by simpa only [rf3] using capFits1)⟩
  let c4 := commitTx c3 (op17Metas dexKey sibKey pflKey) [] refreshState
  have fr4 (k : Pubkey) (h1 : k ≠ dexKey) (h2 : k ≠ mktKey) (h3 : k ≠ sibKey) (h4 : k ≠ pflKey) :
      c4.accts k = c.accts k := (refreshFrame k h1 h3 h4).trans (fr3 k h1 h2 h4)
  have rdd4 := rd4.trans rd3
  have rh4' : PortfolioHeader.readBytes f4.data = refreshedH (clearedH (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx0.toNat)) (portfolioLayout.readSlotBytes f.data idx1.toNat)
      (Market.readBytes sb.data).minMm := by rw [rh4, rf3, hL1]
  have rl4' : portfolioLayout.readSlotBytes f4.data idx1.toNat = refreshedL (portfolioLayout.readSlotBytes f.data
      idx1.toNat) (Market.readBytes sb.data) (clearedH (PortfolioHeader.readBytes f.data)
      (portfolioLayout.readSlotBytes f.data idx0.toNat)) c.slot := by rw [rl4, rf3, hL1, sl3]
  have rz4 := (ro4 idx0.toNat idx0Lt (fun e => ne01 (UInt64.toNat_inj.mp e).symm)).trans rz3
  obtain ⟨⟨⟨ixOp, ixLen, ixSz, ixAmt, amtPos⟩, tokId, dexMint, dexVault, vaultBalGe, splOwn, splSz, mintInit, mintDec,
    vaultSt, destSt, vaultMint, destMint, vaultNN, destNN, vaultAuth, splBal, splNoOv, pda, offCurve⟩, vaultDelegate⟩
      := spl
  have hB := agaveTxBounds_of_chainDataBounded c4
    (withdrawOpenMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey sibKey) [ownerKey] ix
    (cdb_update3 cdb3 hd3 ((fr3 sibKey hds.symm hms.symm hsf).trans hsb) hf3 hd4 hsb4 hf4 sd4 ssb4 sf4 refreshFrame)
    (show 8 ≤ MAX_TX_ACCOUNTS by decide) ixSz
  have hop := refreshedL_open _ _ _ c.slot c4.slot sibKey sl3.symm target1.1 target1.2.2.2.1
    target1.2.2.1 settled1.1 target1.2.2.2.2 zeroOi1 lockOk
  rw [← rdd4] at magic totCapGe
  simp only [← rdd4] at dexMint dexVault vaultBalGe mintDec pda
  obtain ⟨t, hOk, step7, fr7, d', f', vlt', dst', hd', hf', hv', hs', -, -, -, -, -, -, -, -, tc, -, cap, va, da⟩ :=
    op7_withdraw_open_constructive (vaultDelegate := vaultDelegate) c4 pid dexKey pflKey ownerKey destKey mintKey
      vaultKey tokKey sibKey d4 f4 dst mnt
      vlt sb4 ix amount hB (distinct.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hd4 hf4
      ((fr4 destKey dne.1 dne.2.1 dne.2.2.1 dne.2.2.2).trans hdst)
      ((fr4 mintKey mne.1 mne.2.1 mne.2.2.1 mne.2.2.2).trans hmnt)
      ((fr4 vaultKey vne.1 vne.2.1 vne.2.2.1 vne.2.2.2).trans hvlt) hsb4 ixOp ixLen ixAmt amtPos ⟨od4, of4⟩ osb4
      (ssb4.trans sbsz) (rsb4 ▸ sbmagic) ⟨(sd4.trans sd3).trans size.1, (sf4.trans sf3).trans size.2.2⟩
      ⟨magic.1, rh4' ▸ magic.2.2⟩ ⟨rh4' ▸ linked.2, rh4' ▸ pflOwner⟩ tokId dexMint dexVault idx1 idx1Lt
      (fun j hj hne => by
        have hne' : j.toNat ≠ idx1.toNat := fun e => hne (UInt64.toNat_inj.mp e)
        by_cases hj0 : j = idx0
        · exact hj0 ▸ .inl (congrArg Leg.active rz4)
        · have hne0 : j.toNat ≠ idx0.toNat := fun e => hj0 (UInt64.toNat_inj.mp e)
          rw [ro4 j.toNat hj hne', ro3 j.toNat hj hne0]
          exact otherFlat j.toNat hj hne0 hne')
      (rl4' ▸ rsb4 ▸ hop) (rsb4 ▸ sl3 ▸ sbYoung) (rh4' ▸ capGe) (rh4' ▸ noOv) (rh4' ▸ imOk) totCapGe vaultBalGe splOwn splSz mintInit mintDec
      vaultSt destSt vaultMint destMint vaultNN destNN vaultAuth splBal splNoOv pda offCurve
  exact ⟨c3, c4, t, tr3, .single (agaveStep_of_dispatch_ok bounds refreshRun (by simp)), sl3,
    ⟨f4, hf4, rl4', by rw [rl4'], rl4' ▸ hop.1, rl4' ▸ hop.2.1⟩, hOk,
    (tr3.trans (.single (agaveStep_of_dispatch_ok bounds refreshRun (by simp)))).step
      (step7 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard hSign), m3, d', f', vlt', dst',
    (fr7 mktKey kne.1 kne.2.1 kne.2.2.1 kne.2.2.2).trans ((refreshFrame mktKey hdm.symm hms hmf).trans hm3), hd', hf',
    hv', hs', rm3, tc.trans (congrArg (fun X => X.totalCapital - amount) rdd4),
    cap.trans (congrArg (fun X => X.capital - amount) rh4'), va, da⟩
end Main

/-- `n` zero bytes with the listed `(offset, byte)` cells set. -/
def sparseBytes (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

/-- Market `m0` (`marketId = 1`), 464 bytes. -/
def witM0 : ByteArray := sparseBytes 464 [(0, 77), (1, 75), (2, 84), (3, 80), (8, 1), (16, 9), (88, 10), (112, 100),
  (192, 7), (224, 5), (256, 50), (288, 1), (296, 3)]

/-- Sibling market `m1` (`marketId = 2`, winding down), 464 bytes. -/
def witM1 : ByteArray := sparseBytes 464 [(0, 77), (1, 75), (2, 84), (3, 80), (4, 1), (8, 2), (16, 9), (88, 20), (112, 100),
  (224, 9), (256, 60), (288, 1), (296, 4)]

/-- User's 976-byte two-market portfolio. -/
def witP : ByteArray := sparseBytes 976 [(0, 80), (1, 70), (2, 76), (3, 79), (16, 6), (24, 9), (56, 8), (88, 232),
  (89, 3), (96, 3), (104, 3), (144, 1), (145, 1), (152, 1), (160, 1), (192, 5), (200, 50), (216, 2), (224, 2),
  (232, 132), (233, 3), (240, 2), (248, 1), (249, 1), (256, 2), (264, 2), (296, 9), (304, 60), (320, 1), (328, 1),
  (336, 244), (337, 1), (344, 4)]

def witKeyDex : Pubkey := ⟨9, 0, 0, 0⟩
def witKeyOwner : Pubkey := ⟨8, 0, 0, 0⟩
def witKeyM0 : Pubkey := ⟨1, 0, 0, 0⟩
def witKeyM1 : Pubkey := ⟨2, 0, 0, 0⟩

/-- **Non-vacuity.** Concrete two-market portfolio witness satisfying `TwoMktHyps`. -/
theorem twoMarket_witness : TwoMktHyps 1000 witKeyM0 witKeyM1 witM0 witM1 witP 0 1 100 ∧
    (let a := portfolioLayout.readSlotBytes witP 0
     let b := portfolioLayout.readSlotBytes witP 1
    a.active ≠ 0 ∧ a.side ≠ SIDE_FLAT ∧ b.active ≠ 0 ∧ b.side ≠ SIDE_FLAT ∧ a.marketId ≠ b.marketId ∧
      a.market ≠ b.market) ∧ (portfolioLayout.readSlotBytes witP 1).lastRefreshSlot ≠ 1000 ∧
    (Market.readBytes witM1).lastOracleSlot.toNat + (Market.readBytes witM1).maxStaleness.toNat < 1000 ∧
    (witM0.size = Market.size.toNat ∧ witM1.size = Market.size.toNat ∧ witP.size = portfolioLayout.totalSize.toNat) ∧
    ((Market.readBytes witM0).magic = MAGIC_MARKET ∧ (Market.readBytes witM1).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes witP).magic = MAGIC_PORTFOLIO) ∧
    ((Market.readBytes witM0).dex = witKeyDex ∧ (Market.readBytes witM1).dex = witKeyDex ∧
      (PortfolioHeader.readBytes witP).dex = witKeyDex ∧ (PortfolioHeader.readBytes witP).owner = witKeyOwner) ∧
    [witKeyDex, witKeyM0, witKeyM1, witKeyOwner].Nodup := by
  unfold TwoMktHyps
  dsimp only
  repeat' refine And.intro ?_ ?_
  all_goals first | decide +kernel | exact fun h => absurd h (by decide +kernel)

end Percolator.Verify.TypedMultiMarketOutageExit
