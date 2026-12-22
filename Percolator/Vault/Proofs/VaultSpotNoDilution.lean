import Percolator.Vault.Proofs.VaultSpotSettle

/-!
# Percolator.Vault.Proofs.VaultSpotNoDilution

**Half 2 (`S03.a`) — `VaultSpotNoDilution` (`dispatch_spot_no_dilution`):**
Proves Op 2 (`DepositVault`, when `totalShares > 0`) spot NAV non-dilution directly over REAL
compiled `Percolator.PercolatorVault.dispatch` under ANY `cpiH : VerifyCpiHandler`.
-/
namespace Percolator.Vault.Proofs.SpotNoDilution

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.CpiCallerFrame
open Percolator Percolator.PercolatorVault Percolator.Vault.Audit
open Percolator.Vault.Proofs.Cpi Percolator.Vault.Proofs.SpotCpiBase
open Percolator.Vault.Proofs.SpotCpi7 Percolator.Vault.Proofs.SpotFrames
open Percolator.Vault.Proofs.SpotEquity Percolator.Vault.Proofs.SpotSettle
open Percolator.Verify Percolator.Verify.PromiseVaultWithdrawStack

/-! ### 1. Op 2 (`DepositVault`) Reusable Helpers -/

private theorem pubkeyCopy_writeBox {dst src : Ptr} {s t : SvmState}
    (hFit : dst.toNat + 32 < 2 ^ 64)
    (hRun : LeanSVM.pubkeyCopy dst src s = .ok () t) :
    WriteBox dst.toNat (dst.toNat + 32) s t := by
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  unfold LeanSVM.pubkeyCopy rawLoadU64 rawStoreU64 at hRun
  obtain ⟨_, _, hL0, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL0
  obtain ⟨_, s1, hS0, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, hL1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL1
  obtain ⟨_, s2, hS1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, hL2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL2
  obtain ⟨_, s3, hS2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, hL3, hS3⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL3
  have hS0' : storeU64 dst 0 (s.readU64 src) s = .ok () s1 := by
    unfold storeU64 rawStoreU64
    simpa [u64_add_0] using hS0
  have hS1' : storeU64 dst 8 (s1.readU64 (src + 8)) s1 = .ok () s2 := hS1
  have hS2' : storeU64 dst 16 (s2.readU64 (src + 16)) s2 = .ok () s3 := hS2
  have hS3' : storeU64 dst 24 (s3.readU64 (src + 24)) s3 = .ok () t := hS3
  exact ((writeBox_storeU64 (by omega) hS0').1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hS1').1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hS2').1.widen (by omega) (by omega)).trans
      ((writeBox_storeU64 (by omega) hS3').1.widen (by omega) (by omega))

private theorem pureM_ammOptIxU64 (ix : LeanSVM.ByteSlice) (minLen off : UInt64) :
    PureM (OracleAmmMatcher.ammOptIxU64 ix minLen off) := by
  unfold OracleAmmMatcher.ammOptIxU64
  apply PureM.ite
  · intro _
    exact PureOp.pureM
  · intro _
    exact PureM.pure _

private theorem pvApplyDepositReceipt_spec {rData vData : Ptr} {existing : Bool}
    {curSlot amount mintSh newTotSh : UInt64} {s t : SvmState}
    (hvFit : vData.toNat + PvOff.size.toNat < 2 ^ 64)
    (hrFit : rData.toNat + PvRecOff.size.toNat < 2 ^ 64)
    (hDisj : vData.toNat + PvOff.size.toNat ≤ rData.toNat ∨
      rData.toNat + PvRecOff.size.toNat ≤ vData.toNat)
    (hRun : pvApplyDepositReceipt rData vData existing curSlot amount mintSh newTotSh s = .ok () t) :
    t.stackSp = s.stackSp ∧
    t.cpiTrace = s.cpiTrace ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    t.readU64 (vData + PvOff.totalShares) = newTotSh ∧
    (∀ a : UInt64,
      ¬ (vData.toNat ≤ a.toNat ∧ a.toNat < vData.toNat + PvOff.size.toNat) →
      ¬ (rData.toNat ≤ a.toNat ∧ a.toNat < rData.toNat + PvRecOff.size.toNat) →
      t.mem a = s.mem a) := by
  have hPvN : PvOff.size.toNat = 304 := rfl
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have hvO1 : PvOff.totalShares.toNat + 8 ≤ 304 := by decide
  have hvO2 : PvOff.totalDeposited.toNat + 8 ≤ 304 := by decide
  have hvDisj : PvOff.totalShares.toNat + 8 ≤ PvOff.totalDeposited.toNat ∨
      PvOff.totalDeposited.toNat + 8 ≤ PvOff.totalShares.toNat := by decide
  have hrO1 : PvRecOff.shares.toNat + 8 ≤ 152 := by decide
  have hrO2 : PvRecOff.lastDepositSlot.toNat + 8 ≤ 152 := by decide
  have hrO3 : PvRecOff.startSlot.toNat + 8 ≤ 152 := by decide
  have hrO4 : PvRecOff.lastAccrualSlot.toNat + 8 ≤ 152 := by decide
  have hrO5 : PvRecOff.minShares.toNat + 8 ≤ 152 := by decide
  unfold pvApplyDepositReceipt at hRun
  have hAfterAcc : ∃ s0,
      WriteBox rData.toNat (rData.toNat + PvRecOff.size.toNat) s s0 ∧
      (do
        let oldRecSh ← loadU64 rData PvRecOff.shares
        let oldMin ← loadU64 rData PvRecOff.minShares
        let newRecSh ← checkedAdd64 oldRecSh mintSh
        let newMin :=
          if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
        storeU64 vData PvOff.totalShares newTotSh
        storeU64 rData PvRecOff.shares newRecSh
        storeU64 rData PvRecOff.lastDepositSlot curSlot
        storeU64 rData PvRecOff.startSlot curSlot
        storeU64 rData PvRecOff.lastAccrualSlot curSlot
        storeU64 rData PvRecOff.minShares newMin
        let oldDep ← loadU64 vData PvOff.totalDeposited
        storeU64 vData PvOff.totalDeposited (PercolatorVault.satAdd64 oldDep amount)) s0 = .ok () t := by
    split at hRun
    · obtain ⟨_, s0, hAcc, hCont⟩ := (bind_ok_iff ..).mp hRun
      exact ⟨s0, accruePvReceipt_writeBox hrFit hAcc, hCont⟩
    · exact ⟨s, WriteBox.refl _ _ s, hRun⟩
  obtain ⟨s0, b0, hRun⟩ := hAfterAcc
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨newRecSh, sAdd, hAdd, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, hsAdd⟩ := checkedAdd64_ok_spec hAdd
  rw [hsAdd] at hRun
  obtain ⟨_, s1, hStTot, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s2, hR1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s3, hR2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s4, hR3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s5, hR4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s6, hR5, hRun⟩ := (bind_ok_iff ..).mp hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨bTotRaw, rTot⟩ := writeBox_storeU64 (by omega) hStTot
  have bTot : WriteBox vData.toNat (vData.toNat + 304) s0 s1 := bTotRaw.widen (by omega) (by omega)
  have bRec : WriteBox rData.toNat (rData.toNat + 152) s1 s6 :=
    ((writeBox_storeU64 (by omega) hR1).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hR2).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hR3).1.widen (by omega) (by omega)).trans <|
    ((writeBox_storeU64 (by omega) hR4).1.widen (by omega) (by omega)).trans
      ((writeBox_storeU64 (by omega) hR5).1.widen (by omega) (by omega))
  obtain ⟨bDepRaw, _⟩ := writeBox_storeU64 (by omega) hRun
  have bDep : WriteBox vData.toNat (vData.toNat + 304) s6 t := bDepRaw.widen (by omega) (by omega)
  have hTotRead : t.readU64 (vData + PvOff.totalShares) = newTotSh := by
    have hVOff : (vData + PvOff.totalShares).toNat = vData.toNat + PvOff.totalShares.toNat :=
      u64_add_toNat_noWrap (by omega)
    have h1 : t.readU64 (vData + PvOff.totalShares) = s6.readU64 (vData + PvOff.totalShares) :=
      writeBox_readU64_outside bDepRaw (by omega) (by omega)
    have h2 : s6.readU64 (vData + PvOff.totalShares) = s1.readU64 (vData + PvOff.totalShares) :=
      writeBox_readU64_outside bRec (by omega) (by omega)
    exact h1.trans (h2.trans rTot)
  refine ⟨bDep.sp.trans (bRec.sp.trans (bTot.sp.trans b0.sp)),
    bDep.tr.trans (bRec.tr.trans (bTot.tr.trans b0.tr)),
    bDep.priv.trans (bRec.priv.trans (bTot.priv.trans b0.priv)),
    hTotRead,
    fun a hNotV hNotR => (bDep.mem a hNotV).trans
      ((bRec.mem a hNotR).trans ((bTot.mem a hNotV).trans (b0.mem a hNotR)))⟩

private theorem checkPvVault_size {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (cpiH : VerifyCpiHandler)
    (hPos : 0 < ms.length) {s1 : SvmState}
    (hRun : checkPvVault (S.slots.slotPtr 0) S.slots.progIdPtr (sPreCpi S cpiH) = .ok () s1) :
    s1 = sPreCpi S cpiH ∧
    UInt64.ofNat (c.acctOrEmpty (ms[0]'hPos).key).data.size = PvOff.size := by
  have hs1 := pureM_checkPvVault _ _ _ _ _ hRun
  unfold checkPvVault at hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨sz, s2, hDL, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hDLPre := dataLen_sPreCpi S cpiH hPos
  rw [hDLPre] at hDL
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hDL
  obtain ⟨hEq, _⟩ := SvmPeel.bind_require_ok hRun
  exact ⟨hs1, beq_iff_eq.mp hEq⟩

private theorem pvDepositMktCount_pflSize {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h6 : 6 ≤ ms.length) {n nMk : UInt64} {s t : SvmState}
    (hHdr : SlotHdrAgree S s)
    (hRun : pvDepositMktCount (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5) n s =
      .ok nMk t) :
    UInt64.ofNat (c.acctOrEmpty (ms[5]'(by omega)).key).data.size = PflOff.size := by
  unfold pvDepositMktCount at hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨sz, _, hDL, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold AccountView.dataLen rawLoadU64 at hDL
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hDL
  obtain ⟨hEq, _⟩ := SvmPeel.bind_require_ok hRun
  have hSPre : s.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) =
      S.slots.sPre.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) :=
    readU64_of_mem_eq (fun k hk => (hHdr 5 (by omega)).2 k hk)
  have hPreDL := (SvmStep.ok.inj (dataLen_sPreCpi S defaultCpiHandler (i := 5) (by omega))).1
  dsimp only [AccountView.dataLen, rawLoadU64, sPreCpi] at hPreDL
  rw [readU64_with_cpiH] at hPreDL
  rw [hSPre, hPreDL] at hEq
  exact beq_iff_eq.mp hEq

private theorem handleDeposit_peel_prefix {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length) (h9 : 9 ≤ ix.size)
    (hRun : handleDepositVault ACC_MEM_LO (sPreCpi S cpiH) = .ok () post) :
    UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = PvOff.size ∧
    ∃ sR0,
      WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152)
        (sPreCpi S cpiH) sR0 ∧
      (do
        let minSharesOut ← OracleAmmMatcher.ammOptIxU64 (TxBuilderAuto.ixSlice S.slots) 17 9
        let curSlot ← PercolatorVault.getClockSlot
        let nMkts ← pvDepositMktCount (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
          (UInt64.ofNat ms.length)
        let mktStart ← if nMkts > 0 then AccountView.nextCursor (S.slots.slotPtr 9) else pure 0
        let mCtx ← stackAlloc 24
        storeU64 mCtx 0 mktStart
        storeU64 mCtx 8 (AccountView.keyPtr (S.slots.slotPtr 9))
        storeU64 mCtx 16 nMkts
        let (totCap, navDep) ← loadFreshPvNav (AccountView.dataPtr (S.slots.slotPtr 0))
          (S.slots.slotPtr 5) (S.slots.slotPtr 9) mCtx curSlot 1
        pvCheckDepositSpotAligned (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
          (S.slots.slotPtr 9) mCtx
        SolanaM.require (navDep == totCap) PErr.nonzeroState
        let depCap ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.depositCap
        let postNav ← checkedAdd64 navDep (byteArrayReadU64 ix 1)
        if depCap > 0 then SolanaM.require (postNav <= depCap) VErr.capExceeded
        let totSh ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.totalShares
        let (mintSh, newTotSh) ← if totSh == 0 then do
            let minDep ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.minDeposit
            SolanaM.require
              (byteArrayReadU64 ix 1 >= minDep && byteArrayReadU64 ix 1 > DEAD_PV_SHARES)
              PErr.invalidParams
            let tot ← checkedAdd64 navDep (byteArrayReadU64 ix 1)
            pure (byteArrayReadU64 ix 1 - DEAD_PV_SHARES, tot)
          else do
            SolanaM.require (navDep > 0) PErr.nonzeroState
            let m ← Math.mulDiv64 (byteArrayReadU64 ix 1) totSh navDep
            SolanaM.require (m > 0) PErr.invalidParams
            let tot ← checkedAdd64 totSh m
            pure (m, tot)
        SolanaM.require (mintSh >= minSharesOut) VErr.minSharesNotMet
        pvApplyDepositReceipt (AccountView.dataPtr (S.slots.slotPtr 1))
          (AccountView.dataPtr (S.slots.slotPtr 0))
          ((sPreCpi S cpiH).readU32 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.magic) != 0)
          curSlot (byteArrayReadU64 ix 1) mintSh newTotSh
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 (S.slots.slotPtr 4)
        storeU64 accs7 8 (S.slots.slotPtr 5)
        storeU64 accs7 16 (S.slots.slotPtr 2)
        storeU64 accs7 24 (S.slots.slotPtr 3)
        storeU64 accs7 32 (S.slots.slotPtr 6)
        storeU64 accs7 40 (S.slots.slotPtr 7)
        storeU64 accs7 48 (S.slots.slotPtr 8)
        cpiVaultTransfer7 (S.slots.slotPtr 9) accs7 IxOp.depositCollateral
          (byteArrayReadU64 ix 1) 0 0 0) sR0 = .ok () post := by
  unfold handleDepositVault at hRun
  rw [CheckedDispatch.bind_ok (parseIxOnly_sPreCpi S cpiH)] at hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 0) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 1) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 2) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 3) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 4) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 5) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 6) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 7) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 8) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 0) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 1) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 2) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 3) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 4) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 5) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 6) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 7) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 8) (by omega))] at hRun
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 9) (by omega))] at hRun
  simp only [Nat.reduceAdd] at hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, sPv, hPv, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hsPv, hVSz⟩ := checkPvVault_size S cpiH (by omega) hPv
  rw [hsPv] at hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel (pureM_checkSplTokenProg _) hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  replace hRun := SvmPeel.bind_loadU32_ok hRun
  have hAmtEq : (sPreCpi S cpiH).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) =
      byteArrayReadU64 ix 1 := by
    dsimp only [sPreCpi]
    rw [readU64_with_cpiH]
    exact TxBuilderAuto.readIxWord S.slots 1 (by
      change 1 + 8 ≤ ix.size
      omega)
  rw [hAmtEq] at hRun
  have hB1 := slotPtr_bounds S (j := 1) (by omega)
  dsimp only at hB1
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMaxD : 304 ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have hD1 : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  refine ⟨hVSz, ?_⟩
  split at hRun
  · obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
    obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
    obtain ⟨_, sZ, hZ, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, sM, hM, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, sV, hV, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, sO, hO, hCont⟩ := (bind_ok_iff ..).mp hRun
    have e0 : (0 : UInt64).toNat = 0 := rfl
    have hSh : (PvRecOff.size >>> 3).toNat = 19 := by decide
    have hMagOff : PvRecOff.magic.toNat = 0 := rfl
    have hVOff : PvRecOff.vault.toNat + 32 ≤ 152 := by decide
    have hOOff : PvRecOff.owner.toNat + 32 ≤ 152 := by decide
    have hPV : (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.vault).toNat =
        (S.slots.slotPtr 1).toNat + 88 + PvRecOff.vault.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hD1]
    have hPO : (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.owner).toNat =
        (S.slots.slotPtr 1).toNat + 88 + PvRecOff.owner.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hD1]
    have bZ : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152)
        (sPreCpi S cpiH) sZ :=
      (zeroWords_writeBox (AccountView.dataPtr (S.slots.slotPtr 1)) 0 (PvRecOff.size >>> 3)
        (sPreCpi S cpiH) sZ (by omega) hZ).widen (by omega) (by omega)
    have bM : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152) sZ sM :=
      (writeBox_storeU32 (by omega) hM).widen (by omega) (by omega)
    have bV : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152) sM sV :=
      (pubkeyCopy_writeBox (by omega) hV).widen (by omega) (by omega)
    have bO : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152) sV sO :=
      (pubkeyCopy_writeBox (by omega) hO).widen (by omega) (by omega)
    exact ⟨sO, bZ.trans (bM.trans (bV.trans bO)), hCont⟩
  · obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
    obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
    obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
    obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
    obtain ⟨_, hCont⟩ := SvmPeel.bind_require_ok hRun
    exact ⟨sPreCpi S cpiH, WriteBox.refl _ _ _, hCont⟩

/-! ### 2. Op 2 (`DepositVault`) Spot NAV Non-Dilution Theorem (`S03.a`) -/

theorem depositVault_spotNoDilution {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid)
    (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 2)
    (hOk : vaultDispatchWith c pid ms sg ix cpiH = .ok () post) :
    ∃ vault receipt depositor depTok dex vaultPfl mint dexVault tokProg percProg rest,
      ms = vault :: receipt :: depositor :: depTok :: dex :: vaultPfl :: mint :: dexVault ::
        tokProg :: percProg :: rest ∧
      let deposit := byteArrayReadU64 ix 1
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let c' := runVaultWith c pid ms sg ix cpiH
      let v1 := readVault (c'.acctOrEmpty vault.key).data
      let spotEquity := spotEquityOf (c.acctOrEmpty vaultPfl.key).data
      0 < deposit ∧
      DepositCpiTransfer post percProg.key deposit ∧
      (0 < v0.totalShares → (c.acctOrEmpty vault.key).lamports ≠ 0 →
        let minted := v1.totalShares - v0.totalShares
        0 < spotEquity ∧
        spotEquity + deposit.toNat < 2 ^ 64 ∧
        0 < minted ∧
        v0.totalShares.toNat + minted.toNat < 2 ^ 64 ∧
        v1.totalShares = v0.totalShares + minted ∧
        minted.toNat ≤ deposit.toNat * v0.totalShares.toNat / spotEquity) := by
  obtain ⟨vault, receipt, depositor, depTok, dex, vaultPfl, mint, dexVault, tokProg, percProg,
    rest, hMsEq, hIxSz, _, hWrV, _, _, _, _, _, _, _, hRSz, _, hDepPos⟩ :=
    depositVaultSafetyAndAuth_proved c pid ms sg ix cpiH post S hIx hTag hOk
  subst hMsEq
  let ms' := vault :: receipt :: depositor :: depTok :: dex :: vaultPfl :: mint :: dexVault ::
    tokProg :: percProg :: rest
  have h10 : 10 ≤ ms'.length := by simp [ms']
  have h9 : 9 ≤ ix.size := by omega
  have hSpEq : (sPreCpi S cpiH).stackSp = STACK_MEM_HI := rfl
  have hStackLo : 3000 ≤ STACK_MEM_HI.toNat := by decide
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hCnt : ms'.length ≤ MAX_TX_ACCOUNTS := S.count
  have hMaxA : MAX_TX_ACCOUNTS ≤ 256 := by decide
  have hNLen : (UInt64.ofNat ms'.length).toNat = ms'.length := by
    change ms'.length % 2 ^ 64 = ms'.length
    exact Nat.mod_eq_of_lt (by omega)
  have hOp := dispatch_op_eq_cpi S cpiH 2 hIx hTag
  obtain ⟨hVSz, sR0, bR0, hRun⟩ := handleDeposit_peel_prefix S h10 h9
    ((TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).symm.trans hOk)
  have hVSzNat : (c.acctOrEmpty vault.key).data.size = PvOff.size.toNat := by
    have hMax := S.sizes vault (by simp)
    have hMaxN : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
    have hEqN := congrArg UInt64.toNat hVSz
    change (c.acctOrEmpty vault.key).data.size % 2 ^ 64 = PvOff.size.toNat at hEqN
    rw [Nat.mod_eq_of_lt (by omega)] at hEqN
    exact hEqN
  have hV0DL := slot_dataLen_eq_of_size S (j := 0) (by simp) hVSz
  have hR1DL := slot_dataLen_eq_of_size S (j := 1) (by simp) hRSz
  have hB0 := slotPtr_bounds S (j := 0) (by simp)
  have hB1 := slotPtr_bounds S (j := 1) (by simp)
  have hB5 := slotPtr_bounds S (j := 5) (by simp)
  dsimp only at hB0 hB1 hB5
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMaxD : 304 ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide
  have hPvN : PvOff.size.toNat = 304 := rfl
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have hD0 : (AccountView.dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  have hD1 : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  have hD5 : (AccountView.dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  obtain ⟨hDisjR0, hKeyR0, hLamR0, hDLR0⟩ :=
    slot01_data_writes_preserve S (by simp) (pIdx := 9) (by simp) hV0DL hR1DL
      (fun a _ hNot1 => bR0.mem a hNot1)
  have hHdrR0 : SlotHdrAgree S sR0 :=
    slotHdrAgree_of_mem_outside_spans S (slotHdrAgree_of_mem_ge S (fun _ _ => rfl)) hDisjR0
  -- Step `ammOptIxU64`, `getClockSlot`, `pvDepositMktCount`, `mktStart`, `mCtx`, `loadFreshPvNav`,
  -- and `pvCheckDepositSpotAligned`
  obtain ⟨minSharesOut, hRun⟩ := pure_bind_peel (pureM_ammOptIxU64 _ _ _) hRun
  obtain ⟨curSlot, sClk, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, hTrClk, hPrClk, hSpLoClk, hSpHiClk, hMemClk⟩ :=
    getClockSlot_frame (by
      rw [bR0.sp, hSpEq]
      omega) hClk
  have hHdrClk : SlotHdrAgree S sClk := slotHdrAgree_of_mem_outside_spans S hHdrR0 (fun j hj => by
    have hBJ := slotPtr_bounds S hj
    dsimp only at hBJ
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    refine ⟨hMemClk _ (by
      rw [bR0.sp, hSpEq]
      omega), fun k hk => ?_⟩
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hA80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
      u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accDataLenOffset) (by omega)
    have hX : (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (S.slots.slotPtr j).toNat + 80 + k := by
      rw [u64_add_toNat_noWrap (a := S.slots.slotPtr j + ABI.accDataLenOffset)
        (b := UInt64.ofNat k) (by omega), hA80, hK]
    exact hMemClk _ (by
      rw [bR0.sp, hSpEq]
      omega))
  obtain ⟨nMk, sMk, hMk, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hPflSz := pvDepositMktCount_pflSize S (by simp) hHdrClk hMk
  obtain ⟨hsMk, _⟩ := pvDepositMktCount_ok_spec (by
    dsimp only [ms'] at h10 hNLen
    change 10 ≤ (UInt64.ofNat _).toNat
    omega) hMk
  rw [hsMk] at hRun
  have hPflSzNat : (c.acctOrEmpty vaultPfl.key).data.size = PflOff.size.toNat := by
    have hMax := S.sizes vaultPfl (by simp)
    have hMaxN : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
    have hEqN := congrArg UInt64.toNat hPflSz
    change (c.acctOrEmpty vaultPfl.key).data.size % 2 ^ 64 = PflOff.size.toNat at hEqN
    rw [Nat.mod_eq_of_lt (by omega)] at hEqN
    exact hEqN
  have hPflDL := slot_dataLen_eq_of_size S (j := 5) (by simp) hPflSz
  have hAfterMkt : ∃ mktStart : UInt64,
      (do
        let mCtx ← stackAlloc 24
        storeU64 mCtx 0 mktStart
        storeU64 mCtx 8 (AccountView.keyPtr (S.slots.slotPtr 9))
        storeU64 mCtx 16 nMk
        let (totCap, navDep) ← loadFreshPvNav (AccountView.dataPtr (S.slots.slotPtr 0))
          (S.slots.slotPtr 5) (S.slots.slotPtr 9) mCtx curSlot 1
        pvCheckDepositSpotAligned (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
          (S.slots.slotPtr 9) mCtx
        SolanaM.require (navDep == totCap) PErr.nonzeroState
        let depCap ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.depositCap
        let postNav ← checkedAdd64 navDep (byteArrayReadU64 ix 1)
        if depCap > 0 then SolanaM.require (postNav <= depCap) VErr.capExceeded
        let totSh ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.totalShares
        let (mintSh, newTotSh) ← if totSh == 0 then do
            let minDep ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.minDeposit
            SolanaM.require (byteArrayReadU64 ix 1 >= minDep && byteArrayReadU64 ix 1 > DEAD_PV_SHARES)
              PErr.invalidParams
            let tot ← checkedAdd64 navDep (byteArrayReadU64 ix 1)
            pure (byteArrayReadU64 ix 1 - DEAD_PV_SHARES, tot)
          else do
            SolanaM.require (navDep > 0) PErr.nonzeroState
            let m ← Math.mulDiv64 (byteArrayReadU64 ix 1) totSh navDep
            SolanaM.require (m > 0) PErr.invalidParams
            let tot ← checkedAdd64 totSh m
            pure (m, tot)
        SolanaM.require (mintSh >= minSharesOut) VErr.minSharesNotMet
        pvApplyDepositReceipt (AccountView.dataPtr (S.slots.slotPtr 1))
          (AccountView.dataPtr (S.slots.slotPtr 0))
          ((sPreCpi S cpiH).readU32 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.magic) != 0)
          curSlot (byteArrayReadU64 ix 1) mintSh newTotSh
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 (S.slots.slotPtr 4)
        storeU64 accs7 8 (S.slots.slotPtr 5)
        storeU64 accs7 16 (S.slots.slotPtr 2)
        storeU64 accs7 24 (S.slots.slotPtr 3)
        storeU64 accs7 32 (S.slots.slotPtr 6)
        storeU64 accs7 40 (S.slots.slotPtr 7)
        storeU64 accs7 48 (S.slots.slotPtr 8)
        cpiVaultTransfer7 (S.slots.slotPtr 9) accs7 IxOp.depositCollateral
          (byteArrayReadU64 ix 1) 0 0 0) sClk = .ok () post := by
    dsimp only at hRun
    split at hRun
    · obtain ⟨mktStart, sNC, hNC, hCont⟩ := (bind_ok_iff ..).mp hRun
      rw [PureM.nextCursor _ _ _ _ hNC] at hCont
      exact ⟨mktStart, hCont⟩
    · obtain ⟨mktStart, sNC, hNC, hCont⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hNC
      exact ⟨mktStart, hCont⟩
  obtain ⟨mktStart, hRun⟩ := hAfterMkt
  obtain ⟨mCtx, sM, hSpM, hTrM, hPrM, _, hMemM, hRun⟩ :=
    mCtx_setup_bind (by
      rw [bR0.sp, hSpEq] at hSpLoClk hSpHiClk
      omega) hRun
  obtain ⟨⟨totCap, navDep⟩, sNav, hNav, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hCapSumM, hCapFit, hsNav⟩ := loadFreshPvNav_cap_eq hNav
  rw [hsNav] at hRun
  obtain ⟨_, sAl, hAl, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hTrAl, hPrAl, hSpLoAl, hSpHiAl, hMemAl⟩ :=
    pvCheckDepositSpotAligned_frame (by
      rw [bR0.sp, hSpEq] at hSpLoClk hSpHiClk
      omega) hAl
  obtain ⟨hSymNav, hRun⟩ := SvmPeel.bind_require_ok hRun
  have hNavEqCap : navDep = totCap := beq_iff_eq.mp hSymNav
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨postNav, sAddNav, hAddNav, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hNavPlusDepFit, _, hsAddNav⟩ := checkedAdd64_ok_spec hAddNav
  rw [hsAddNav] at hRun
  have hAfterDepCap :
      (do
        let totSh ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.totalShares
        let (mintSh, newTotSh) ← if totSh == 0 then do
            let minDep ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.minDeposit
            SolanaM.require (byteArrayReadU64 ix 1 >= minDep && byteArrayReadU64 ix 1 > DEAD_PV_SHARES)
              PErr.invalidParams
            let tot ← checkedAdd64 navDep (byteArrayReadU64 ix 1)
            pure (byteArrayReadU64 ix 1 - DEAD_PV_SHARES, tot)
          else do
            SolanaM.require (navDep > 0) PErr.nonzeroState
            let m ← Math.mulDiv64 (byteArrayReadU64 ix 1) totSh navDep
            SolanaM.require (m > 0) PErr.invalidParams
            let tot ← checkedAdd64 totSh m
            pure (m, tot)
        SolanaM.require (mintSh >= minSharesOut) VErr.minSharesNotMet
        pvApplyDepositReceipt (AccountView.dataPtr (S.slots.slotPtr 1))
          (AccountView.dataPtr (S.slots.slotPtr 0))
          ((sPreCpi S cpiH).readU32 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.magic) != 0)
          curSlot (byteArrayReadU64 ix 1) mintSh newTotSh
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 (S.slots.slotPtr 4)
        storeU64 accs7 8 (S.slots.slotPtr 5)
        storeU64 accs7 16 (S.slots.slotPtr 2)
        storeU64 accs7 24 (S.slots.slotPtr 3)
        storeU64 accs7 32 (S.slots.slotPtr 6)
        storeU64 accs7 40 (S.slots.slotPtr 7)
        storeU64 accs7 48 (S.slots.slotPtr 8)
        cpiVaultTransfer7 (S.slots.slotPtr 9) accs7 IxOp.depositCollateral
          (byteArrayReadU64 ix 1) 0 0 0) sAl = .ok () post := by
    dsimp only at hRun
    split at hRun
    · exact (SvmPeel.bind_require_ok hRun).2
    · exact hRun
  replace hRun := SvmPeel.bind_loadU64_ok hAfterDepCap
  -- Relate `totCap` to `spotEquityOf` and `totSh` to `v0.totalShares`
  have hMemAboveR0 : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sAl.mem x = sR0.mem x := fun x hx =>
    (hMemAl x (by
      rw [bR0.sp, hSpEq] at hSpHiClk
      omega)).trans
      ((hMemM x (by
        rw [bR0.sp, hSpEq] at hSpHiClk
        omega)).trans
        (hMemClk x (by
          rw [bR0.sp, hSpEq]
          omega)))
  have hSlot15Disj : ∀ {a : UInt64},
      (S.slots.slotPtr 5).toNat ≤ a.toNat →
      a.toNat < (S.slots.slotPtr 5).toNat + 88 + PflOff.size.toNat →
      sR0.mem a = S.slots.sPre.mem a := by
    intro a haLo haHi
    have hv := S.slots.hB.valid_input pid
    have hD15 := hv.slots_disjoint (txAccSpecs_length c ms' sg ▸ (by simp [ms'] : 1 < ms'.length))
      (txAccSpecs_length c ms' sg ▸ (by simp [ms'] : 5 < ms'.length)) (by decide)
    unfold spansDisjoint at hD15
    change (S.slots.slotPtr 1).toNat + _ ≤ (S.slots.slotPtr 5).toNat ∨
      (S.slots.slotPtr 5).toNat + _ ≤ (S.slots.slotPtr 1).toNat at hD15
    rw [hR1DL] at hB1
    rw [hPflDL] at hB5
    exact bR0.mem a (by omega)
  have hSlot10Disj : ∀ {a : UInt64},
      (S.slots.slotPtr 0).toNat ≤ a.toNat →
      a.toNat < (S.slots.slotPtr 0).toNat + 88 + PvOff.size.toNat →
      sR0.mem a = S.slots.sPre.mem a := by
    intro a haLo haHi
    have hv := S.slots.hB.valid_input pid
    have hD01 := hv.slots_disjoint (txAccSpecs_length c ms' sg ▸ (by simp [ms'] : 0 < ms'.length))
      (txAccSpecs_length c ms' sg ▸ (by simp [ms'] : 1 < ms'.length)) (by decide)
    unfold spansDisjoint at hD01
    change (S.slots.slotPtr 0).toNat + _ ≤ (S.slots.slotPtr 1).toNat ∨
      (S.slots.slotPtr 1).toNat + _ ≤ (S.slots.slotPtr 0).toNat at hD01
    rw [hV0DL] at hB0
    rw [hR1DL] at hB1
    exact bR0.mem a (by omega)
  have hCapEqSpot : totCap.toNat = spotEquityOf (c.acctOrEmpty vaultPfl.key).data := by
    have hPflRead (off : UInt64) (hoff : off.toNat + 8 ≤ PflOff.size.toNat) :
        sM.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + off) =
          (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + off) := by
      apply readU64_of_mem_eq
      intro k hk
      have hK : (UInt64.ofNat k).toNat = k := by
        change k % 2 ^ 64 = k
        exact Nat.mod_eq_of_lt (by omega)
      have hPflN : PflOff.size.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide
      have h1 : (AccountView.dataPtr (S.slots.slotPtr 5) + off).toNat =
          (S.slots.slotPtr 5).toNat + 88 + off.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hD5]
      have hX : (AccountView.dataPtr (S.slots.slotPtr 5) + off + UInt64.ofNat k).toNat =
          (S.slots.slotPtr 5).toNat + 88 + off.toNat + k := by
        rw [u64_add_toNat_noWrap (by omega), h1, hK]
      exact (hMemM _ (by
        rw [bR0.sp, hSpEq] at hSpHiClk
        omega)).trans
        ((hMemClk _ (by
          rw [bR0.sp, hSpEq]
          omega)).trans (hSlot15Disj (by omega) (by omega)))
    rw [hCapSumM, hPflRead PflOff.capital (by decide), hPflRead PflOff.totalLockedMm (by decide)]
    exact spotEquityOf_eq_sPre S cpiH (pflIdx := 5) (by simp) hPflSzNat
  have hTotShEq : sAl.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) =
      (readVault (c.acctOrEmpty vault.key).data).totalShares := by
    have hPre := readData_u64_sPreCpi S cpiH (i := 0) (by simp)
      (off := PvOff.totalShares.toNat) (by
        simp only [List.getElem_cons_zero]
        rw [hVSzNat]
        decide)
    have hO : UInt64.ofNat PvOff.totalShares.toNat = PvOff.totalShares := rfl
    rw [hO] at hPre
    have hOff : PvOff.totalShares.toNat + 8 ≤ 304 := by decide
    have hEq : sAl.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) =
        (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) := by
      apply readU64_of_mem_eq
      intro k hk
      have hK : (UInt64.ofNat k).toNat = k := by
        change k % 2 ^ 64 = k
        exact Nat.mod_eq_of_lt (by omega)
      have h1 : (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares).toNat =
          (S.slots.slotPtr 0).toNat + 88 + PvOff.totalShares.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hD0]
      have hX : (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares + UInt64.ofNat k).toNat =
          (S.slots.slotPtr 0).toNat + 88 + PvOff.totalShares.toNat + k := by
        rw [u64_add_toNat_noWrap (by omega), h1, hK]
      exact (hMemAboveR0 _ (by omega)).trans (hSlot10Disj (by omega) (by omega))
    exact hEq.trans hPre
  -- Step share-minting branch
  have hAfterMint : ∃ mintSh newTotSh : UInt64,
      (0 < (readVault (c.acctOrEmpty vault.key).data).totalShares →
        0 < spotEquityOf (c.acctOrEmpty vaultPfl.key).data ∧
        0 < mintSh ∧
        (readVault (c.acctOrEmpty vault.key).data).totalShares.toNat + mintSh.toNat < 2 ^ 64 ∧
        newTotSh = (readVault (c.acctOrEmpty vault.key).data).totalShares + mintSh ∧
        mintSh.toNat =
          (byteArrayReadU64 ix 1).toNat *
            (readVault (c.acctOrEmpty vault.key).data).totalShares.toNat /
            spotEquityOf (c.acctOrEmpty vaultPfl.key).data) ∧
      (do
        SolanaM.require (mintSh >= minSharesOut) VErr.minSharesNotMet
        pvApplyDepositReceipt (AccountView.dataPtr (S.slots.slotPtr 1))
          (AccountView.dataPtr (S.slots.slotPtr 0))
          ((sPreCpi S cpiH).readU32 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.magic) != 0)
          curSlot (byteArrayReadU64 ix 1) mintSh newTotSh
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 (S.slots.slotPtr 4)
        storeU64 accs7 8 (S.slots.slotPtr 5)
        storeU64 accs7 16 (S.slots.slotPtr 2)
        storeU64 accs7 24 (S.slots.slotPtr 3)
        storeU64 accs7 32 (S.slots.slotPtr 6)
        storeU64 accs7 40 (S.slots.slotPtr 7)
        storeU64 accs7 48 (S.slots.slotPtr 8)
        cpiVaultTransfer7 (S.slots.slotPtr 9) accs7 IxOp.depositCollateral
          (byteArrayReadU64 ix 1) 0 0 0) sAl = .ok () post := by
    rw [hTotShEq, hNavEqCap] at hRun
    dsimp only at hRun
    split at hRun
    · rename_i hZ
      have hTotZ : (readVault (c.acctOrEmpty vault.key).data).totalShares = 0 := beq_iff_eq.mp hZ
      replace hRun := SvmPeel.bind_loadU64_ok hRun
      obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
      obtain ⟨tot, sT, hT, hRun⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨_, _, hsT⟩ := checkedAdd64_ok_spec hT
      rw [hsT] at hRun
      obtain ⟨⟨mintSh, newTotSh⟩, sMint, hRet, hCont⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨_, hsM⟩ := (pure_ok_iff ..).mp hRet
      rw [hsM] at hCont
      exact ⟨mintSh, newTotSh, fun hPos => by
        rw [hTotZ] at hPos
        exact absurd (UInt64.lt_iff_toNat_lt.mp hPos) (Nat.not_lt_zero 0), hCont⟩
    · obtain ⟨hNavPos, hRun⟩ := SvmPeel.bind_require_ok hRun
      obtain ⟨m, sMD, hMD, hRun⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨_, hMEq, hsMD⟩ := (Math.mulDiv64_ok_iff ..).mp hMD
      rw [hsMD] at hRun
      obtain ⟨hMPos, hRun⟩ := SvmPeel.bind_require_ok hRun
      obtain ⟨tot, sTot, hTot, hRun⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨hTotFit, rfl, hsTot⟩ := checkedAdd64_ok_spec hTot
      rw [hsTot] at hRun
      obtain ⟨⟨mintSh, newTotSh⟩, sMint, hRet, hCont⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨hPair, hsM⟩ := (pure_ok_iff ..).mp hRet
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      rw [hsM] at hCont
      have hSpotPos : 0 < spotEquityOf (c.acctOrEmpty vaultPfl.key).data := by
        rw [← hCapEqSpot]
        exact UInt64.lt_iff_toNat_lt.mp (by simpa using hNavPos)
      rw [hCapEqSpot] at hMEq
      exact ⟨mintSh, (readVault (c.acctOrEmpty vault.key).data).totalShares + mintSh,
        fun _ => ⟨hSpotPos, by simpa using hMPos, hTotFit, rfl, hMEq⟩, hCont⟩
  obtain ⟨mintSh, newTotSh, hMintSpec, hRun⟩ := hAfterMint
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  -- Step `pvApplyDepositReceipt`
  obtain ⟨_, sApp, hApp, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hDisj01 : (AccountView.dataPtr (S.slots.slotPtr 0)).toNat + PvOff.size.toNat ≤
        (AccountView.dataPtr (S.slots.slotPtr 1)).toNat ∨
      (AccountView.dataPtr (S.slots.slotPtr 1)).toNat + PvRecOff.size.toNat ≤
        (AccountView.dataPtr (S.slots.slotPtr 0)).toNat := by
    have hv := S.slots.hB.valid_input pid
    have hD01 := hv.slots_disjoint (txAccSpecs_length c ms' sg ▸ (by simp [ms'] : 0 < ms'.length))
      (txAccSpecs_length c ms' sg ▸ (by simp [ms'] : 1 < ms'.length)) (by decide)
    unfold spansDisjoint at hD01
    change (S.slots.slotPtr 0).toNat + _ ≤ (S.slots.slotPtr 1).toNat ∨
      (S.slots.slotPtr 1).toNat + _ ≤ (S.slots.slotPtr 0).toNat at hD01
    rw [hV0DL] at hB0
    rw [hR1DL] at hB1
    omega
  obtain ⟨hSpApp, hTrApp, hPrApp, hReadTotApp, hMemApp⟩ :=
    pvApplyDepositReceipt_spec (by omega) (by omega) hDisj01 hApp
  obtain ⟨hDisjApp, hKeyApp, hLamApp, hDLApp⟩ :=
    slot01_data_writes_preserve S (by simp) (pIdx := 9) (by simp) hV0DL hR1DL
      (fun a h0 h1 => hMemApp a (by omega) (by omega))
  -- Step `accs7` + `cpiVaultTransfer7` (pIdx = 9, nTrail = 0, op = depositCollateral)
  obtain ⟨accs7, sA, hSpA, hTrA, hPrA, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hMemA, hCpi⟩ :=
    accs7_setup_bind (by
      rw [hSpApp]
      rw [bR0.sp, hSpEq] at hSpLoClk hSpHiClk
      omega) hRun
  have hHdrAl : SlotHdrAgree S sAl := slotHdrAgree_of_mem_outside_spans S hHdrR0 (fun j hj => by
    have hBJ := slotPtr_bounds S hj
    dsimp only at hBJ
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    refine ⟨hMemAboveR0 _ (by omega), fun k hk => ?_⟩
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hA80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
      u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accDataLenOffset) (by omega)
    have hX : (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (S.slots.slotPtr j).toNat + 80 + k := by
      rw [u64_add_toNat_noWrap (a := S.slots.slotPtr j + ABI.accDataLenOffset)
        (b := UInt64.ofNat k) (by omega), hA80, hK]
    exact hMemAboveR0 _ (by omega))
  have hHdrApp : SlotHdrAgree S sApp := slotHdrAgree_of_mem_outside_spans S hHdrAl hDisjApp
  have hHdrA : SlotHdrAgree S sA := slotHdrAgree_of_mem_outside_spans S hHdrApp (fun j hj => by
    have hBJ := slotPtr_bounds S hj
    dsimp only at hBJ
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    refine ⟨hMemA _ (by
      rw [hSpApp]
      rw [bR0.sp, hSpEq] at hSpHiClk
      omega), fun k hk => ?_⟩
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hA80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
      u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accDataLenOffset) (by omega)
    have hX : (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (S.slots.slotPtr j).toNat + 80 + k := by
      rw [u64_add_toNat_noWrap (a := S.slots.slotPtr j + ABI.accDataLenOffset)
        (b := UInt64.ofNat k) (by omega), hA80, hK]
    exact hMemA _ (by
      rw [hSpApp]
      rw [bR0.sp, hSpEq] at hSpHiClk
      omega))
  have hKeyA : ∀ k : Nat, k < 32 →
      sA.mem (AccountView.keyPtr (S.slots.slotPtr 9) + UInt64.ofNat k) =
        S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr 9) + UInt64.ofNat k) := by
    intro k hk
    have hB9 := slotPtr_bounds S (j := 9) (by simp)
    dsimp only at hB9
    have hKP : (AccountView.keyPtr (S.slots.slotPtr 9)).toNat = (S.slots.slotPtr 9).toNat + 8 := by
      unfold AccountView.keyPtr
      exact u64_add_toNat_noWrap (by
        change _ + 8 < _
        omega)
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hX : (AccountView.keyPtr (S.slots.slotPtr 9) + UInt64.ofNat k).toNat =
        (S.slots.slotPtr 9).toNat + 8 + k := by
      rw [u64_add_toNat_noWrap (by omega), hKP, hK]
    exact (hMemA _ (by
      rw [hSpApp]
      rw [bR0.sp, hSpEq] at hSpHiClk
      omega)).trans <|
      (hKeyApp k hk).trans <| (hMemAboveR0 _ (by omega)).trans (hKeyR0 k hk)
  have hTrANil : sA.cpiTrace = [] := by
    have hTr0 : (sPreCpi S cpiH).cpiTrace = [] := rfl
    exact hTrA.trans (hTrApp.trans (hTrAl.trans (hTrM.trans (hTrClk.trans (bR0.tr.trans hTr0)))))
  have hPrAEq : sA.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges :=
    hPrA.trans (hPrApp.trans (hPrAl.trans (hPrM.trans (hPrClk.trans bR0.priv))))
  obtain ⟨hDepCpi, hSlot0Post⟩ := cpiVaultTransfer7_ok_spec S (pIdx := 9) (by simp) (by simp)
    (j0 := 4) (j1 := 5) (j2 := 2) (j3 := 3) (j4 := 6) (j5 := 7) (j6 := 8)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    hA0 hA1 hA2 hA3 hA4 hA5 hA6 (fun h => by
      exfalso
      exact Nat.not_lt_zero 0 h)
    (by
      rw [hSpApp] at hSpA
      rw [bR0.sp, hSpEq] at hSpLoClk hSpHiClk
      omega)
    hTrANil hPrAEq hHdrA hKeyA hCpi
  -- Commit `v1.totalShares = newTotSh` whenever pre-state vault has nonzero lamports
  have hV1Tot : (c.acctOrEmpty vault.key).lamports ≠ 0 →
      (readVault ((runVaultWith c pid ms' sg ix cpiH).acctOrEmpty vault.key).data).totalShares =
        newTotSh := by
    intro hLamNz
    rw [hV0DL] at hB0
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hTotOff : PvOff.totalShares.toNat + 8 ≤ 304 := by decide
    have hPostApp : ∀ x : UInt64,
        (S.slots.slotPtr 0).toNat ≤ x.toNat →
        x.toNat < (S.slots.slotPtr 0).toNat + 88 + 304 →
        post.mem x = sApp.mem x := fun x hxLo hxHi =>
      (hSlot0Post x hxLo (by omega)).trans
        (hMemA x (by
          rw [hSpApp]
          rw [bR0.sp, hSpEq] at hSpHiClk
          omega))
    have hLamEq : post.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) := by
      have h1 : post.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
          sApp.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) := by
        apply readU64_of_mem_eq
        intro k hk
        have hK : (UInt64.ofNat k).toNat = k := by
          change k % 2 ^ 64 = k
          exact Nat.mod_eq_of_lt (by omega)
        have hA72 : (S.slots.slotPtr 0 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 0).toNat + 72 :=
          u64_add_toNat_noWrap (a := S.slots.slotPtr 0) (b := ABI.accLamportsOffset) (by omega)
        have hX : (S.slots.slotPtr 0 + ABI.accLamportsOffset + UInt64.ofNat k).toNat =
            (S.slots.slotPtr 0).toNat + 72 + k := by
          rw [u64_add_toNat_noWrap (a := S.slots.slotPtr 0 + ABI.accLamportsOffset)
            (b := UInt64.ofNat k) (by omega), hA72, hK]
        exact hPostApp _ (by omega) (by omega)
      have h2 : sAl.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
          sR0.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) := by
        apply readU64_of_mem_eq
        intro k hk
        have hK : (UInt64.ofNat k).toNat = k := by
          change k % 2 ^ 64 = k
          exact Nat.mod_eq_of_lt (by omega)
        have hA72 : (S.slots.slotPtr 0 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 0).toNat + 72 :=
          u64_add_toNat_noWrap (a := S.slots.slotPtr 0) (b := ABI.accLamportsOffset) (by omega)
        have hX : (S.slots.slotPtr 0 + ABI.accLamportsOffset + UInt64.ofNat k).toNat =
            (S.slots.slotPtr 0).toNat + 72 + k := by
          rw [u64_add_toNat_noWrap (a := S.slots.slotPtr 0 + ABI.accLamportsOffset)
            (b := UInt64.ofNat k) (by omega), hA72, hK]
        exact hMemAboveR0 _ (by omega)
      exact h1.trans (hLamApp.trans (h2.trans (hLamR0.trans (readU64_with_cpiH S.slots.sPre cpiH _))))
    have hDLEq : post.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
      have hDLPre : S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
        have h2 := (SvmStep.ok.inj (dataLen_sPreCpi S defaultCpiHandler (i := 0) (by simp))).1
        dsimp only [AccountView.dataLen, rawLoadU64, sPreCpi] at h2
        rw [readU64_with_cpiH] at h2
        exact h2.trans hVSz
      rw [← hDLPre]
      have h1 : post.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
          sApp.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) := by
        apply readU64_of_mem_eq
        intro k hk
        have hK : (UInt64.ofNat k).toNat = k := by
          change k % 2 ^ 64 = k
          exact Nat.mod_eq_of_lt (by omega)
        have hA80 : (S.slots.slotPtr 0 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 0).toNat + 80 :=
          u64_add_toNat_noWrap (a := S.slots.slotPtr 0) (b := ABI.accDataLenOffset) (by omega)
        have hX : (S.slots.slotPtr 0 + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
            (S.slots.slotPtr 0).toNat + 80 + k := by
          rw [u64_add_toNat_noWrap (a := S.slots.slotPtr 0 + ABI.accDataLenOffset)
            (b := UInt64.ofNat k) (by omega), hA80, hK]
        exact hPostApp _ (by omega) (by omega)
      have h2 : sAl.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
          sR0.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) := by
        apply readU64_of_mem_eq
        intro k hk
        have hK : (UInt64.ofNat k).toNat = k := by
          change k % 2 ^ 64 = k
          exact Nat.mod_eq_of_lt (by omega)
        have hA80 : (S.slots.slotPtr 0 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 0).toNat + 80 :=
          u64_add_toNat_noWrap (a := S.slots.slotPtr 0) (b := ABI.accDataLenOffset) (by omega)
        have hX : (S.slots.slotPtr 0 + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
            (S.slots.slotPtr 0).toNat + 80 + k := by
          rw [u64_add_toNat_noWrap (a := S.slots.slotPtr 0 + ABI.accDataLenOffset)
            (b := UInt64.ofNat k) (by omega), hA80, hK]
        exact hMemAboveR0 _ (by omega)
      exact h1.trans (hDLApp.trans (h2.trans (hDLR0.trans (readU64_with_cpiH S.slots.sPre cpiH _))))
    have hTotEq : post.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) =
        newTotSh := by
      have h1 : post.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) =
          sApp.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) := by
        apply readU64_of_mem_eq
        intro k hk
        have hK : (UInt64.ofNat k).toNat = k := by
          change k % 2 ^ 64 = k
          exact Nat.mod_eq_of_lt (by omega)
        have hAT : (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares).toNat =
            (S.slots.slotPtr 0).toNat + 88 + PvOff.totalShares.toNat := by
          rw [u64_add_toNat_noWrap (by omega), hD0]
        have hX : (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares + UInt64.ofNat k).toNat =
            (S.slots.slotPtr 0).toNat + 88 + PvOff.totalShares.toNat + k := by
          rw [u64_add_toNat_noWrap (by omega), hAT, hK]
        exact hPostApp _ (by omega) (by omega)
      exact h1.trans hReadTotApp
    exact commit_slot0_totalShares S cpiH (by simp) hOk hWrV hLamNz
      (hLamEq.trans (sPre_lamports_eq S (by simp))) hDLEq hTotEq
  refine ⟨vault, receipt, depositor, depTok, dex, vaultPfl, mint, dexVault, tokProg, percProg,
    rest, rfl, hDepPos, hDepCpi, fun hTotPos hLamNz => ?_⟩
  have hV1 := hV1Tot hLamNz
  obtain ⟨hSpotPos, hMPos, hTotFit, hNewTotEq, hMEq⟩ := hMintSpec hTotPos
  have hMintedEq : (readVault ((runVaultWith c pid ms' sg ix cpiH).acctOrEmpty vault.key).data).totalShares -
      (readVault (c.acctOrEmpty vault.key).data).totalShares = mintSh := by
    rw [hV1, hNewTotEq]
    apply UInt64.toNat_inj.mp
    have hAddN := u64_add_toNat_noWrap hTotFit
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hAddN]
    omega
  rw [hNavEqCap, hCapEqSpot] at hNavPlusDepFit
  dsimp only
  rw [hMintedEq]
  exact ⟨hSpotPos, hNavPlusDepFit, hMPos, hTotFit, hV1.trans hNewTotEq, Nat.le_of_eq hMEq⟩

/-! ### 3. Half 2 (`S03.a`) Master Theorem (`VaultSpotNoDilution`) -/

/-- **Half 2 (`S03.a`) Proved (`dispatch_spot_no_dilution`):** Under ANY `cpiH : VerifyCpiHandler`,
    REAL `Percolator.PercolatorVault.dispatch` preserves LP spot NAV per share on Op 2
    (`DepositVault`, when `totalShares > 0`). -/
theorem vaultSpotNoDilution_proved : VaultSpotNoDilution :=
  fun _ _ _ _ _ _ _ S hIx hTag hOk => depositVault_spotNoDilution S hIx hTag hOk

end Percolator.Vault.Proofs.SpotNoDilution

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SpotNoDilution.")
