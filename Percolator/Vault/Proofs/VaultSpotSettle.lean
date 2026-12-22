import Percolator.Vault.Proofs.VaultSpotEquity

/-!
# Percolator.Vault.Proofs.VaultSpotSettle

**Half 1 (`S03.b`) — Op 9 (`SettleMaturedWithdrawVault`)** spot-equity payout cap and combined
**`withdrawVaultSpotEquityCap_proved : WithdrawVaultSpotEquityCap`** (Ops 3 & 9) directly over
REAL compiled `Percolator.PercolatorVault.dispatch` under ANY `cpiH : VerifyCpiHandler`.
-/
namespace Percolator.Vault.Proofs.SpotSettle

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.CpiCallerFrame
open Percolator Percolator.PercolatorVault Percolator.Vault.Audit
open Percolator.Vault.Proofs.Cpi Percolator.Vault.Proofs.SpotCpiBase
open Percolator.Vault.Proofs.SpotCpi7 Percolator.Vault.Proofs.SpotFrames
open Percolator.Vault.Proofs.SpotEquity
open Percolator.Verify Percolator.Verify.PromiseVaultWithdrawStack

/-! ### 1. Op 9 (`SettleMaturedWithdrawVault`) Reusable Helpers -/

theorem pure_bind_peel {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PureM m) {s t : SvmState} {r : β} (h : (m >>= f) s = .ok r t) :
    ∃ a, f a s = .ok r t := by
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  rw [hm s a s1 h1] at h2
  exact ⟨a, h2⟩

theorem pureM_checkPvVault (v : AccountView) (pid : Ptr) :
    PureM (checkPvVault v pid) := by
  unfold checkPvVault
  repeat' with_reducible first | exact PureOp.pureM | apply PureM.bind | intro _

theorem pureM_checkSplTokenProg (tok : AccountView) :
    PureM (checkSplTokenProg tok) := by
  unfold checkSplTokenProg
  repeat' with_reducible first | exact PureOp.pureM | apply PureM.bind | intro _

theorem pureM_checkSplTokenOwnerPtr (ownPtr : Ptr) :
    PureM (checkSplTokenOwnerPtr ownPtr) := by
  unfold checkSplTokenOwnerPtr
  repeat' with_reducible first | exact PureOp.pureM | apply PureM.bind | intro _

private theorem pvExitCapLimit_ok_spec {rData burnSh livePayout curSlot pay : UInt64} {s t : SvmState}
    (hRun : pvExitCapLimit rData burnSh livePayout curSlot s = .ok pay t) :
    t = s ∧ pay.toNat ≤ livePayout.toNat := by
  unfold pvExitCapLimit at hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨capLim, s1, hMD, hRet⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, hs1⟩ := (Math.mulDiv64_ok_iff ..).mp hMD
  rw [hs1] at hRet
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hRet
  refine ⟨rfl, ?_⟩
  split
  · exact Nat.le_refl _
  · rename_i hNotLe
    have : ¬ (livePayout.toNat ≤ capLim.toNat) := fun h => hNotLe (UInt64.le_iff_toNat_le.mpr h)
    omega

theorem accruePvReceipt_writeBox {rData curSlot : UInt64} {s t : SvmState}
    (hFit : rData.toNat + PvRecOff.size.toNat < 2 ^ 64)
    (hRun : accruePvReceipt rData curSlot s = .ok () t) :
    WriteBox rData.toNat (rData.toNat + PvRecOff.size.toNat) s t := by
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have ho1 : PvRecOff.cumShareSlots.toNat + 8 ≤ 152 := by decide
  have ho2 : PvRecOff.lastAccrualSlot.toNat + 8 ≤ 152 := by decide
  unfold accruePvReceipt at hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨_, s1, hSt1, hSt2⟩ := (bind_ok_iff ..).mp hRun
  have b1 : WriteBox rData.toNat (rData.toNat + PvRecOff.size.toNat) s s1 :=
    (writeBox_storeU64 (by omega) hSt1).1.widen (by omega) (by omega)
  have b2 : WriteBox rData.toNat (rData.toNat + PvRecOff.size.toNat) s1 t :=
    (writeBox_storeU64 (by omega) hSt2).1.widen (by omega) (by omega)
  exact b1.trans b2

private theorem pvCommitExitQueue_writeBox {rData burnSh : UInt64} {s t : SvmState}
    (hFit : rData.toNat + PvRecOff.size.toNat < 2 ^ 64)
    (hRun : pvCommitExitQueue rData burnSh s = .ok () t) :
    WriteBox rData.toNat (rData.toNat + PvRecOff.size.toNat) s t := by
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have ho1 : PvRecOff.pendingWithdrawShares.toNat + 8 ≤ 152 := by decide
  have ho2 : PvRecOff.withdrawRequestSlot.toNat + 8 ≤ 152 := by decide
  have ho3 : PvRecOff.withdrawUnlockSlot.toNat + 8 ≤ 152 := by decide
  have ho4 : PvRecOff.exitCapPayout.toNat + 8 ≤ 152 := by decide
  unfold pvCommitExitQueue at hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  split at hRun
  · split at hRun
    · obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨_, s2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨_, s3, h3, h4⟩ := (bind_ok_iff ..).mp hRun
      exact ((writeBox_storeU64 (by omega) h1).1.widen (by omega) (by omega)).trans <|
        ((writeBox_storeU64 (by omega) h2).1.widen (by omega) (by omega)).trans <|
        ((writeBox_storeU64 (by omega) h3).1.widen (by omega) (by omega)).trans
          ((writeBox_storeU64 (by omega) h4).1.widen (by omega) (by omega))
    · replace hRun := SvmPeel.bind_loadU64_ok hRun
      obtain ⟨used, s0, hMD, hRun⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨_, _, hs0⟩ := (Math.mulDiv64_ok_iff ..).mp hMD
      rw [hs0] at hRun
      obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp hRun
      exact ((writeBox_storeU64 (by omega) h1).1.widen (by omega) (by omega)).trans
        ((writeBox_storeU64 (by omega) h2).1.widen (by omega) (by omega))
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun
    exact WriteBox.refl _ _ t

private theorem pvApplyWithdrawReceipt_preserves {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h11 : 11 ≤ ms.length)
    (hV0Sz : ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen = PvOff.size)
    (hR1Sz : ((txAccSpecs c ms sg)[1]'(txAccSpecs_length c ms sg ▸ by omega)).dataLen = PvRecOff.size)
    {remSh burnSh : UInt64} {s t : SvmState}
    (hRun : pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) remSh burnSh s = .ok () t) :
    t.stackSp = s.stackSp ∧
    t.cpiTrace = s.cpiTrace ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    (∀ (j : Nat) (_hj : j < ms.length),
      t.mem (S.slots.slotPtr j) = s.mem (S.slots.slotPtr j) ∧
      ∀ k : Nat, k < 8 →
        t.mem (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k) =
          s.mem (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k)) ∧
    (∀ k : Nat, k < 32 →
      t.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) =
        s.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k)) ∧
    (∀ a : UInt64,
      (S.slots.slotPtr 0).toNat ≤ a.toNat →
      a.toNat < (S.slots.slotPtr 0).toNat +
        ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).stride.toNat →
      t.mem a = s.mem a) := by
  unfold pvApplyWithdrawReceipt at hRun
  split at hRun
  · exact pvCloseReceipt_preserves_hdr_key_slot0 S (by omega) (pIdx := 10) (by omega) hR1Sz hRun
  · have hB0 := slotPtr_bounds S (j := 0) (by omega)
    have hB1 := slotPtr_bounds S (j := 1) (by omega)
    dsimp only at hB0 hB1
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hMaxD : 152 ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide
    have hRecN : PvRecOff.size.toNat = 152 := rfl
    have hD1 : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 := by
      unfold AccountView.dataPtr
      exact u64_add_toNat_noWrap (by omega)
    have ho1 : PvRecOff.shares.toNat + 8 ≤ 152 := by decide
    have ho2 : PvRecOff.minShares.toNat + 8 ≤ 152 := by decide
    replace hRun := SvmPeel.bind_loadU64_ok hRun
    obtain ⟨_, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨_, s2, h2, hQ⟩ := (bind_ok_iff ..).mp hRun
    have b1 : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152) s s1 :=
      (writeBox_storeU64 (by omega) h1).1.widen (by omega) (by omega)
    have b2 : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152) s1 s2 :=
      (writeBox_storeU64 (by omega) h2).1.widen (by omega) (by omega)
    have b3 : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152) s2 t :=
      (pvCommitExitQueue_writeBox (by omega) hQ).widen (by omega) (by omega)
    have bAll := b1.trans (b2.trans b3)
    obtain ⟨hDisj, hKey10, _, _⟩ :=
      slot01_data_writes_preserve S (by omega) (pIdx := 10) (by omega) hV0Sz hR1Sz
        (fun a _ hNot1 => bAll.mem a hNot1)
    have hv := S.slots.hB.valid_input pid
    have hD01 := hv.slots_disjoint (txAccSpecs_length c ms sg ▸ (by omega : 0 < ms.length))
      (txAccSpecs_length c ms sg ▸ (by omega : 1 < ms.length)) (by decide)
    unfold spansDisjoint at hD01
    change (S.slots.slotPtr 0).toNat + _ ≤ (S.slots.slotPtr 1).toNat ∨
      (S.slots.slotPtr 1).toNat + _ ≤ (S.slots.slotPtr 0).toNat at hD01
    rw [hR1Sz] at hB1
    exact ⟨bAll.sp, bAll.tr, bAll.priv, hDisj, hKey10, fun a haLo haHi => bAll.mem a (by omega)⟩

private theorem settlePayTail_spec {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h11 : 11 ≤ ms.length) {payout mktStart nMkts : UInt64} {s post : SvmState}
    (hTrail : 0 < nMkts.toNat → mktStart = S.slots.slotPtr 11 ∧ 11 + nMkts.toNat ≤ ms.length)
    (hSp : 2600 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTr : s.cpiTrace = [])
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hHdr : SlotHdrAgree S s)
    (hKey10 : ∀ k : Nat, k < 32 →
      s.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) =
        S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k))
    (hRun : (do
      if payout > 0 then
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 (S.slots.slotPtr 4)
        storeU64 accs7 8 (S.slots.slotPtr 5)
        storeU64 accs7 16 (S.slots.slotPtr 6)
        storeU64 accs7 24 (S.slots.slotPtr 3)
        storeU64 accs7 32 (S.slots.slotPtr 7)
        storeU64 accs7 40 (S.slots.slotPtr 8)
        storeU64 accs7 48 (S.slots.slotPtr 9)
        let bump ← loadU8 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.pdaBump
        cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral payout
          (AccountView.keyPtr (S.slots.slotPtr 0)) bump 1 mktStart nMkts
      pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) payout) s = .ok () post) :
    WithdrawCpiPayout post (ms[10]'(by omega)).key payout ∧
    (∀ x : UInt64,
      (S.slots.slotPtr 0).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 0).toNat +
        ((txAccSpecs c ms sg)[0]'(txAccSpecs_length c ms sg ▸ by omega)).stride.toNat →
      post.mem x = s.mem x) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  by_cases hPos : payout > 0
  · rw [ite_eq_left hPos] at hRun
    obtain ⟨accs7, sA, hSpA, hTrA, hPrA, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hMemA, hRun⟩ :=
      accs7_setup_bind (by omega) hRun
    replace hRun := SvmPeel.bind_loadU8_ok hRun
    obtain ⟨_, s2, hCall, hGate⟩ := (bind_ok_iff ..).mp hRun
    have hGateEq : post = s2 := pvRequireExitGate_ok_eq hGate
    subst hGateEq
    have hHdrA : SlotHdrAgree S sA := slotHdrAgree_of_mem_outside_spans S hHdr (fun j hj => by
      have hBJ := slotPtr_bounds S hj
      dsimp only at hBJ
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      refine ⟨hMemA _ (by omega), fun k hk => ?_⟩
      have hK : (UInt64.ofNat k).toNat = k := by
        change k % 2 ^ 64 = k
        exact Nat.mod_eq_of_lt (by omega)
      have hA80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
        u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accDataLenOffset) (by omega)
      have hX : (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
          (S.slots.slotPtr j).toNat + 80 + k := by
        rw [u64_add_toNat_noWrap (a := S.slots.slotPtr j + ABI.accDataLenOffset)
          (b := UInt64.ofNat k) (by omega), hA80, hK]
      exact hMemA _ (by omega))
    have hKeyA : ∀ k : Nat, k < 32 →
        sA.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) =
          S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) := by
      intro k hk
      have hB10 := slotPtr_bounds S (j := 10) (by omega)
      dsimp only at hB10
      have hKP : (AccountView.keyPtr (S.slots.slotPtr 10)).toNat = (S.slots.slotPtr 10).toNat + 8 := by
        unfold AccountView.keyPtr
        exact u64_add_toNat_noWrap (by
        change _ + 8 < _
        omega)
      have hK : (UInt64.ofNat k).toNat = k := by
        change k % 2 ^ 64 = k
        exact Nat.mod_eq_of_lt (by omega)
      have hX : (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k).toNat =
          (S.slots.slotPtr 10).toNat + 8 + k := by
        rw [u64_add_toNat_noWrap (by omega), hKP, hK]
      exact (hMemA _ (by omega)).trans (hKey10 k hk)
    obtain ⟨hCpi, hS0⟩ := cpiVaultTransfer7_ok_spec S (pIdx := 10) (by omega) (by omega)
      (j0 := 4) (j1 := 5) (j2 := 6) (j3 := 3) (j4 := 7) (j5 := 8) (j6 := 9)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hA0 hA1 hA2 hA3 hA4 hA5 hA6 hTrail (by omega) (hTrA.trans hTr) (hPrA.trans hPriv)
      hHdrA hKeyA hCall
    have hB0 := slotPtr_bounds S (j := 0) (by omega)
    dsimp only at hB0
    exact ⟨Or.inr ⟨hPos, hCpi⟩, fun x hxLo hxHi => (hS0 x hxLo hxHi).trans (hMemA x (by omega))⟩
  · rw [ite_eq_right hPos] at hRun
    have hGateEq : post = s := pvRequireExitGate_ok_eq hRun
    subst hGateEq
    have hP0 : payout = 0 := UInt64.toNat_inj.mp (by
      have : ¬ (0 < payout.toNat) := fun h => hPos (UInt64.lt_iff_toNat_lt.mpr h)
      change payout.toNat = 0
      omega)
    exact ⟨Or.inl ⟨hP0, hTr⟩, fun _ _ _ => rfl⟩

private theorem handleSettle_peel_prefix {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (h11 : 11 ≤ ms.length)
    (hRun : handleSettleMaturedWithdrawVault ACC_MEM_LO (sPreCpi S cpiH) = .ok () post) :
    (do
      let vData := AccountView.dataPtr (S.slots.slotPtr 0)
      let rData := AccountView.dataPtr (S.slots.slotPtr 1)
      let curSlot ← PercolatorVault.getClockSlot
      let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot) (← loadU64 vData PvOff.lockupSlots)
      SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive
      SolanaM.require ((← AccountView.dataLen (S.slots.slotPtr 5)) == PflOff.size) Err.invalidAccountData
      let preIm ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 5)) PflOff.totalIm
      SolanaM.require (preIm == 0 || curSlot > (← loadU64 rData PvRecOff.lastDepositSlot)) VErr.lockupActive
      let burnSh ← loadU64 rData PvRecOff.pendingWithdrawShares
      SolanaM.require (burnSh > 0) VErr.withdrawNotRequested
      SolanaM.require (curSlot >= (← loadU64 rData PvRecOff.withdrawUnlockSlot)) VErr.withdrawTimerActive
      let curPend ← loadU64 vData PvOff.totalPendingShares
      let newPend ← checkedSub64 curPend burnSh
      storeU64 vData PvOff.totalPendingShares newPend
      let nMkts ← pvDepositMktCount vData (S.slots.slotPtr 5) (UInt64.ofNat ms.length - 1)
      let mktStart ← if UInt64.ofNat ms.length > 11 then AccountView.nextCursor (S.slots.slotPtr 10) else pure 0
      let mCtx ← stackAlloc 24
      storeU64 mCtx 0 mktStart
      storeU64 mCtx 8 (AccountView.keyPtr (S.slots.slotPtr 10))
      storeU64 mCtx 16 nMkts
      let loadedCount ← loadU64 mCtx 16
      SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
      let nMkts := if preIm == 0 then UInt64.ofNat ms.length - 11 else loadedCount
      SolanaM.require (UInt64.ofNat ms.length >= 11 + nMkts) Err.notEnoughAccountKeys
      let (cap, _) ← loadFreshPvNav vData (S.slots.slotPtr 5) (S.slots.slotPtr 10) mCtx curSlot
      pvCheckDepositSpotAligned vData (S.slots.slotPtr 5) (S.slots.slotPtr 10) mCtx true
      let curSh ← loadU64 rData PvRecOff.shares
      let totSh ← loadU64 vData PvOff.totalShares
      SolanaM.require (burnSh <= curSh && curSh <= totSh &&
                       totSh - burnSh >= DEAD_PV_SHARES) PErr.insufficientFunds
      let livePayout ← if cap == 0 then pure 0 else Math.mulDiv64 burnSh cap totSh
      let payout ← pvExitCapLimit rData burnSh livePayout curSlot
      accruePvReceipt rData curSlot
      storeU64 vData PvOff.totalShares (totSh - burnSh)
      pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) (curSh - burnSh) burnSh
      if payout > 0 then
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 (S.slots.slotPtr 4)
        storeU64 accs7 8 (S.slots.slotPtr 5)
        storeU64 accs7 16 (S.slots.slotPtr 6)
        storeU64 accs7 24 (S.slots.slotPtr 3)
        storeU64 accs7 32 (S.slots.slotPtr 7)
        storeU64 accs7 40 (S.slots.slotPtr 8)
        storeU64 accs7 48 (S.slots.slotPtr 9)
        let bump ← loadU8 vData PvOff.pdaBump
        cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral payout
          (AccountView.keyPtr (S.slots.slotPtr 0)) bump 1 mktStart nMkts
      pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) payout) (sPreCpi S cpiH) = .ok () post := by
  unfold handleSettleMaturedWithdrawVault at hRun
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
  rw [CheckedDispatch.bind_ok (nextCursor_sPreCpi S cpiH (i := 9) (by omega))] at hRun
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
  rw [CheckedDispatch.bind_ok (requireNonDup_sPreCpi S cpiH (i := 10) (by omega))] at hRun
  simp only [Nat.reduceAdd] at hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel (pureM_checkPvVault _ _) hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel (pureM_checkSplTokenProg _) hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  replace hRun := SvmPeel.bind_loadU32_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel (pureM_checkSplTokenOwnerPtr _) hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  replace hRun := SvmPeel.bind_loadU8_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  exact hRun

/-! ### 2. Master Op 9 (`SettleMaturedWithdrawVault`) Spot-Equity Cap Theorem (`S03.b`) -/

theorem settleMatured_spotEquityCap {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hIx : 0 < ix.size) (hTag : byteArrayRead ix 0 = 9)
    (hOk : vaultDispatchWith c pid ms sg ix cpiH = .ok () post) :
    ∃ vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg rest pay,
      ms = vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
        mint :: dexVault :: tokProg :: percProg :: rest ∧
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let r0 := readReceipt (c.acctOrEmpty receipt.key).data
      let c' := runVaultWith c pid ms sg ix cpiH
      let v1 := readVault (c'.acctOrEmpty vault.key).data
      let burn := r0.pendingWithdrawShares
      let spotEquity := spotEquityOf (c.acctOrEmpty vaultPfl.key).data
      WithdrawCpiPayout post percProg.key pay ∧
      0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ v0.totalShares ∧
      spotEquity < 2 ^ 64 ∧
      pay.toNat ≤ burn.toNat * spotEquity / v0.totalShares.toNat ∧
      pay.toNat ≤ spotEquity ∧
      ((c.acctOrEmpty vault.key).lamports ≠ 0 → v1.totalShares = v0.totalShares - burn) := by
  obtain ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg,
    percProg, rest, hMsEq, hChk⟩ :=
    settleMaturedWithdrawGuard_proved c pid ms sg ix cpiH post S hIx hTag hOk
  subst hMsEq
  let ms' := vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
    mint :: dexVault :: tokProg :: percProg :: rest
  have h11 : 11 ≤ ms'.length := by simp [ms']
  obtain ⟨hWrV, _, _, _, _, hVSz, _, _, _, _, _, hRSz, _, _, _, _, _, _, _, _, _, _, hBurnPos, _, _,
    hPflSz⟩ := hChk
  have hVSzNat : (c.acctOrEmpty vault.key).data.size = PvOff.size.toNat := by
    have hMax := S.sizes vault (by simp)
    have hMaxN : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
    have hEqN := congrArg UInt64.toNat hVSz
    change (c.acctOrEmpty vault.key).data.size % 2 ^ 64 = PvOff.size.toNat at hEqN
    rw [Nat.mod_eq_of_lt (by omega)] at hEqN
    exact hEqN
  have hRSzNat : (c.acctOrEmpty receipt.key).data.size = PvRecOff.size.toNat := by
    have hMax := S.sizes receipt (by simp)
    have hMaxN : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
    have hEqN := congrArg UInt64.toNat hRSz
    change (c.acctOrEmpty receipt.key).data.size % 2 ^ 64 = PvRecOff.size.toNat at hEqN
    rw [Nat.mod_eq_of_lt (by omega)] at hEqN
    exact hEqN
  have hPflSzNat : (c.acctOrEmpty vaultPfl.key).data.size = PflOff.size.toNat := by
    have hMax := S.sizes vaultPfl (by simp)
    have hMaxN : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
    have hEqN := congrArg UInt64.toNat hPflSz
    change (c.acctOrEmpty vaultPfl.key).data.size % 2 ^ 64 = PflOff.size.toNat at hEqN
    rw [Nat.mod_eq_of_lt (by omega)] at hEqN
    exact hEqN
  have hV0DL := slot_dataLen_eq_of_size S (j := 0) (by simp) hVSz
  have hR1DL := slot_dataLen_eq_of_size S (j := 1) (by simp) hRSz
  have hSpEq : (sPreCpi S cpiH).stackSp = STACK_MEM_HI := rfl
  have hStackLo : 3000 ≤ STACK_MEM_HI.toNat := by decide
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hCnt : ms'.length ≤ MAX_TX_ACCOUNTS := S.count
  have hMaxA : MAX_TX_ACCOUNTS ≤ 256 := by decide
  have hNLen : (UInt64.ofNat ms'.length).toNat = ms'.length := by
    change ms'.length % 2 ^ 64 = ms'.length
    exact Nat.mod_eq_of_lt (by omega)
  have hOp := dispatch_op_eq_cpi S cpiH 9 hIx hTag
  have hRun := handleSettle_peel_prefix S h11
    ((TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).symm.trans hOk)
  -- Step `getClockSlot` + lockup + `burnSh` + `storeU64 totalPendingShares`
  obtain ⟨curSlot, sClk, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, hTrClk, hPrClk, hSpLoClk, hSpHiClk, hMemClk⟩ :=
    getClockSlot_frame (by
      rw [hSpEq]
      omega) hClk
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel (PureM.checkedAdd64 _ _) hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨_, hRun⟩ := pure_bind_peel PureOp.pureM hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨newPend, sSub, hSub, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, hsSub⟩ := checkedSub64_ok_spec hSub
  rw [hsSub] at hRun
  obtain ⟨_, sPend, hStPend, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hB0 := slotPtr_bounds S (j := 0) (by simp)
  have hB1 := slotPtr_bounds S (j := 1) (by simp)
  have hB5 := slotPtr_bounds S (j := 5) (by simp)
  dsimp only at hB0 hB1 hB5
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hMaxD : 304 ≤ MAX_ACCOUNT_DATA_LEN.toNat := by decide
  have hD0 : (AccountView.dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  have hD1 : (AccountView.dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  have hD5 : (AccountView.dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 := by
    unfold AccountView.dataPtr
    exact u64_add_toNat_noWrap (by omega)
  have hPvN : PvOff.size.toNat = 304 := rfl
  have hRecN : PvRecOff.size.toNat = 152 := rfl
  have hPendOff : PvOff.totalPendingShares.toNat + 8 ≤ 304 := by decide
  obtain ⟨bPendRaw, _⟩ := writeBox_storeU64 (by omega) hStPend
  have bPend : WriteBox ((S.slots.slotPtr 0).toNat + 88) ((S.slots.slotPtr 0).toNat + 88 + 304)
      sClk sPend := bPendRaw.widen (by omega) (by omega)
  have hHdrClk : SlotHdrAgree S sClk := slotHdrAgree_of_mem_ge S
    (fun x hx => hMemClk x (by
      rw [hSpEq]
      omega))
  obtain ⟨hDisjPend, hKeyPend, hLamPend, hDLPend⟩ :=
    slot01_data_writes_preserve S (by simp) (pIdx := 10) (by simp) hV0DL hR1DL
      (fun a hNot0 _ => bPend.mem a hNot0)
  have hHdrPend : SlotHdrAgree S sPend := slotHdrAgree_of_mem_outside_spans S hHdrClk hDisjPend
  -- Step `pvDepositMktCount`, `mktStart`, `mCtx`, `loadFreshPvNav`, `pvCheckDepositSpotAligned`
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have hN1 : (UInt64.ofNat ms'.length - 1).toNat = ms'.length - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hNLen, e1]
  obtain ⟨nMk, sMk, hMk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hsMk, hMkLe⟩ := pvDepositMktCount_ok_spec (by
    change 10 ≤ (UInt64.ofNat ms'.length - 1).toNat
    omega) hMk
  rw [hsMk] at hRun
  have hMktStep : ∃ mktStart,
      (11 < ms'.length → mktStart = S.slots.slotPtr 11) ∧
      (do
        let mCtx ← stackAlloc 24
        storeU64 mCtx 0 mktStart
        storeU64 mCtx 8 (AccountView.keyPtr (S.slots.slotPtr 10))
        storeU64 mCtx 16 nMk
        let loadedCount ← loadU64 mCtx 16
        SolanaM.require
          (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0 ||
            decide (loadedCount ≤ MAX_LEGS))
          Err.invalidInstructionData
        let nMkts :=
          if sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0 then
            UInt64.ofNat ms'.length - 11
          else loadedCount
        SolanaM.require (decide (UInt64.ofNat ms'.length ≥ 11 + nMkts)) Err.notEnoughAccountKeys
        let (cap, _) ← loadFreshPvNav (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
          (S.slots.slotPtr 10) mCtx curSlot
        pvCheckDepositSpotAligned (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
          (S.slots.slotPtr 10) mCtx true
        let curSh ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) PvRecOff.shares
        let totSh ← loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.totalShares
        SolanaM.require
          (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares) <= curSh &&
            curSh <= totSh &&
            totSh - sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares) >=
              DEAD_PV_SHARES)
          PErr.insufficientFunds
        let livePayout ← if cap == 0 then pure 0
          else (Math.mulDiv64
            (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares))
            cap totSh)
        let payout ← pvExitCapLimit (AccountView.dataPtr (S.slots.slotPtr 1))
          (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares))
          livePayout curSlot
        accruePvReceipt (AccountView.dataPtr (S.slots.slotPtr 1)) curSlot
        storeU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.totalShares
          (totSh - sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares))
        pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2)
          (curSh - sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares))
          (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares))
        if payout > 0 then
          let accs7 ← stackAlloc 56
          storeU64 accs7 0 (S.slots.slotPtr 4)
          storeU64 accs7 8 (S.slots.slotPtr 5)
          storeU64 accs7 16 (S.slots.slotPtr 6)
          storeU64 accs7 24 (S.slots.slotPtr 3)
          storeU64 accs7 32 (S.slots.slotPtr 7)
          storeU64 accs7 40 (S.slots.slotPtr 8)
          storeU64 accs7 48 (S.slots.slotPtr 9)
          let bump ← loadU8 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.pdaBump
          cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral payout
            (AccountView.keyPtr (S.slots.slotPtr 0)) bump 1 mktStart nMkts
        pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) payout) sPend = .ok () post := by
    split at hRun
    · rename_i hGt11
      have h11Lt : 11 < ms'.length := by
        have := UInt64.lt_iff_toNat_lt.mp hGt11
        change 11 < (UInt64.ofNat ms'.length).toNat at this
        omega
      obtain ⟨mktStart, sNC, hNC, hCont⟩ := (bind_ok_iff ..).mp hRun
      rw [nextCursor_of_agree S hHdrPend (by omega)] at hNC
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hNC
      exact ⟨S.slots.slotPtr 11, fun _ => rfl, hCont⟩
    · rename_i hLe11
      have hNotGt : ¬ (11 < ms'.length) := fun h => hLe11 (UInt64.lt_iff_toNat_lt.mpr (by
        change 11 < (UInt64.ofNat ms'.length).toNat
        omega))
      obtain ⟨_, sNC, hNC, hCont⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hNC
      exact ⟨0, fun h => absurd h hNotGt, hCont⟩
  obtain ⟨mktStart, hMktEq, hRun⟩ := hMktStep
  have hSpPend : sPend.stackSp = sClk.stackSp := bPend.sp
  obtain ⟨mCtx, sM, hSpM, hTrM, hPrM, hM16, hMemM, hRun⟩ :=
    mCtx_setup_bind (by
      rw [hSpPend]
      rw [hSpEq] at hSpLoClk hSpHiClk
      omega) hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨hNGeMkts, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨⟨cap, navDep⟩, sNav, hNav, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hCapSumM, hCapFit, hsNav⟩ := loadFreshPvNav_cap_eq hNav
  rw [hsNav] at hRun
  obtain ⟨_, sAl, hAl, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hTrAl, hPrAl, hSpLoAl, hSpHiAl, hMemAl⟩ :=
    pvCheckDepositSpotAligned_frame (by
      rw [hSpPend] at hSpM
      rw [hSpEq] at hSpLoClk hSpHiClk
      omega) hAl
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  replace hRun := SvmPeel.bind_loadU64_ok hRun
  obtain ⟨hBndReq, hRun⟩ := SvmPeel.bind_require_ok hRun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBndReq
  -- Relate `burn`, `curSh`, `totSh`, `cap` to pre-state bytes
  have hMemAbovePend : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → sAl.mem x = sPend.mem x := fun x hx =>
    (hMemAl x (by
      rw [hSpPend] at hSpM
      rw [hSpEq] at hSpHiClk
      omega)).trans
      (hMemM x (by
        rw [hSpPend]
        rw [hSpEq] at hSpHiClk
        omega))
  have hSlot05Disj : ∀ {a : UInt64},
      (S.slots.slotPtr 5).toNat ≤ a.toNat →
      a.toNat < (S.slots.slotPtr 5).toNat + 88 + PflOff.size.toNat →
      sPend.mem a = S.slots.sPre.mem a := by
    intro a haLo haHi
    have hv := S.slots.hB.valid_input pid
    have hD05 := hv.slots_disjoint (txAccSpecs_length c ms' sg ▸ (by simp [ms'] : 0 < ms'.length))
      (txAccSpecs_length c ms' sg ▸ (by simp [ms'] : 5 < ms'.length)) (by decide)
    unfold spansDisjoint at hD05
    change (S.slots.slotPtr 0).toNat + _ ≤ (S.slots.slotPtr 5).toNat ∨
      (S.slots.slotPtr 5).toNat + _ ≤ (S.slots.slotPtr 0).toNat at hD05
    rw [hV0DL] at hB0
    have hPflDL := slot_dataLen_eq_of_size S (j := 5) (by simp) hPflSz
    rw [hPflDL] at hB5
    exact (bPend.mem a (by omega)).trans (hMemClk a (by
      rw [hSpEq]
      omega))
  have hSlot01Disj : ∀ {a : UInt64},
      (S.slots.slotPtr 1).toNat ≤ a.toNat →
      a.toNat < (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat →
      sAl.mem a = S.slots.sPre.mem a := by
    intro a haLo haHi
    have hv := S.slots.hB.valid_input pid
    have hD01 := hv.slots_disjoint (txAccSpecs_length c ms' sg ▸ (by simp [ms'] : 0 < ms'.length))
      (txAccSpecs_length c ms' sg ▸ (by simp [ms'] : 1 < ms'.length)) (by decide)
    unfold spansDisjoint at hD01
    change (S.slots.slotPtr 0).toNat + _ ≤ (S.slots.slotPtr 1).toNat ∨
      (S.slots.slotPtr 1).toNat + _ ≤ (S.slots.slotPtr 0).toNat at hD01
    rw [hV0DL] at hB0
    rw [hR1DL] at hB1
    exact (hMemAbovePend a (by omega)).trans ((bPend.mem a (by omega)).trans (hMemClk a (by
      rw [hSpEq]
      omega)))
  have hBurnEq : sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares) =
      (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares := by
    have hPre := readData_u64_sPreCpi S cpiH (i := 1) (by simp)
      (off := PvRecOff.pendingWithdrawShares.toNat) (by
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [hRSzNat]
        decide)
    have hO : UInt64.ofNat PvRecOff.pendingWithdrawShares.toNat = PvRecOff.pendingWithdrawShares := rfl
    rw [hO] at hPre
    have hEq : sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares) =
        (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares) := by
      apply readU64_of_mem_eq
      intro k hk
      have hK : (UInt64.ofNat k).toNat = k := by
        change k % 2 ^ 64 = k
        exact Nat.mod_eq_of_lt (by omega)
      have hOff : PvRecOff.pendingWithdrawShares.toNat + 8 ≤ 152 := by decide
      have h1 : (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares).toNat =
          (S.slots.slotPtr 1).toNat + 88 + PvRecOff.pendingWithdrawShares.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hD1]
      have hX : (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares +
          UInt64.ofNat k).toNat = (S.slots.slotPtr 1).toNat + 88 + PvRecOff.pendingWithdrawShares.toNat + k := by
        rw [u64_add_toNat_noWrap (by omega), h1, hK]
      exact hMemClk _ (by
        rw [hSpEq]
        omega)
    exact hEq.trans hPre
  have hCurShEq : sAl.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.shares) =
      (readReceipt (c.acctOrEmpty receipt.key).data).shares := by
    have hPre := readData_u64_sPreCpi S cpiH (i := 1) (by simp)
      (off := PvRecOff.shares.toNat) (by
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [hRSzNat]
        decide)
    have hO : UInt64.ofNat PvRecOff.shares.toNat = PvRecOff.shares := rfl
    rw [hO] at hPre
    have hEq : sAl.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.shares) =
        (sPreCpi S cpiH).readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.shares) := by
      apply readU64_of_mem_eq
      intro k hk
      have hK : (UInt64.ofNat k).toNat = k := by
        change k % 2 ^ 64 = k
        exact Nat.mod_eq_of_lt (by omega)
      have hOff : PvRecOff.shares.toNat + 8 ≤ 152 := by decide
      have h1 : (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.shares).toNat =
          (S.slots.slotPtr 1).toNat + 88 + PvRecOff.shares.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hD1]
      have hX : (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.shares + UInt64.ofNat k).toNat =
          (S.slots.slotPtr 1).toNat + 88 + PvRecOff.shares.toNat + k := by
        rw [u64_add_toNat_noWrap (by omega), h1, hK]
      exact hSlot01Disj (by omega) (by omega)
    exact hEq.trans hPre
  have hTotShEq : sAl.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) =
      (readVault (c.acctOrEmpty vault.key).data).totalShares := by
    have hPre := readData_u64_sPreCpi S cpiH (i := 0) (by simp)
      (off := PvOff.totalShares.toNat) (by
        simp only [List.getElem_cons_zero]
        rw [hVSzNat]
        decide)
    have hO : UInt64.ofNat PvOff.totalShares.toNat = PvOff.totalShares := rfl
    rw [hO] at hPre
    have hDisjOff : PvOff.totalShares.toNat + 8 ≤ PvOff.totalPendingShares.toNat ∨
        PvOff.totalPendingShares.toNat + 8 ≤ PvOff.totalShares.toNat := by decide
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
      exact (hMemAbovePend _ (by omega)).trans
        ((bPendRaw.mem _ (by omega)).trans (hMemClk _ (by
          rw [hSpEq]
          omega)))
    exact hEq.trans hPre
  have hCapEqSpot : cap.toNat = spotEquityOf (c.acctOrEmpty vaultPfl.key).data := by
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
        rw [hSpPend]
        rw [hSpEq] at hSpHiClk
        omega)).trans
        (hSlot05Disj (by omega) (by omega))
    rw [hCapSumM, hPflRead PflOff.capital (by decide), hPflRead PflOff.totalLockedMm (by decide)]
    exact spotEquityOf_eq_sPre S cpiH (pflIdx := 5) (by simp) hPflSzNat
  -- Step `livePayout`, `pvExitCapLimit`, `accruePvReceipt`, `storeU64 totalShares`, `pvApplyWithdrawReceipt`, CPI
  have hAfterLive : ∃ livePayout : UInt64,
      livePayout.toNat =
        (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares.toNat *
          spotEquityOf (c.acctOrEmpty vaultPfl.key).data /
          (readVault (c.acctOrEmpty vault.key).data).totalShares.toNat ∧
      (do
        let payout ← pvExitCapLimit (AccountView.dataPtr (S.slots.slotPtr 1))
          (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares))
          livePayout curSlot
        accruePvReceipt (AccountView.dataPtr (S.slots.slotPtr 1)) curSlot
        storeU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.totalShares
          (sAl.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) -
            sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares))
        pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2)
          (sAl.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.shares) -
            sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares))
          (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares))
        if payout > 0 then
          let accs7 ← stackAlloc 56
          storeU64 accs7 0 (S.slots.slotPtr 4)
          storeU64 accs7 8 (S.slots.slotPtr 5)
          storeU64 accs7 16 (S.slots.slotPtr 6)
          storeU64 accs7 24 (S.slots.slotPtr 3)
          storeU64 accs7 32 (S.slots.slotPtr 7)
          storeU64 accs7 40 (S.slots.slotPtr 8)
          storeU64 accs7 48 (S.slots.slotPtr 9)
          let bump ← loadU8 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.pdaBump
          cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral payout
            (AccountView.keyPtr (S.slots.slotPtr 0)) bump 1 mktStart
            (if (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0) = true
              then UInt64.ofNat ms'.length - 11
              else sM.readU64 (mCtx + 16))
        pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) payout) sAl = .ok () post := by
    dsimp only at hRun
    split at hRun
    · rename_i hCap0
      obtain ⟨livePayout, sLive, hLive, hCont⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hLive
      have hCapZ : cap = 0 := beq_iff_eq.mp hCap0
      have hSpotZ : spotEquityOf (c.acctOrEmpty vaultPfl.key).data = 0 := by
        rw [← hCapEqSpot, hCapZ]
        rfl
      rw [hSpotZ, Nat.mul_zero, Nat.zero_div]
      exact ⟨0, rfl, hCont⟩
    · obtain ⟨livePayout, sLive, hLive, hCont⟩ := (bind_ok_iff ..).mp hRun
      obtain ⟨_, hEqMD, hsL⟩ := (Math.mulDiv64_ok_iff ..).mp hLive
      rw [hsL] at hCont
      rw [hBurnEq, hTotShEq, hCapEqSpot] at hEqMD
      exact ⟨livePayout, hEqMD, hCont⟩
  obtain ⟨livePayout, hLiveEq, hRun⟩ := hAfterLive
  obtain ⟨payout, sCap, hExitCap, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hsCap, hPayLeLive⟩ := pvExitCapLimit_ok_spec hExitCap
  rw [hsCap] at hRun
  obtain ⟨_, sAcc, hAcc, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sTot, hStTot, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sRec, hAppRec, hTail⟩ := (bind_ok_iff ..).mp hRun
  have bAcc : WriteBox ((S.slots.slotPtr 1).toNat + 88) ((S.slots.slotPtr 1).toNat + 88 + 152) sAl sAcc :=
    (accruePvReceipt_writeBox (by omega) hAcc).widen (by omega) (by omega)
  have hTotOff : PvOff.totalShares.toNat + 8 ≤ 304 := by decide
  obtain ⟨bTotRaw, hReadTot⟩ := writeBox_storeU64 (by omega) hStTot
  have bTot : WriteBox ((S.slots.slotPtr 0).toNat + 88) ((S.slots.slotPtr 0).toNat + 88 + 304) sAcc sTot :=
    bTotRaw.widen (by omega) (by omega)
  obtain ⟨hDisjTot, hKeyTot, hLamTot, hDLTot⟩ :=
    slot01_data_writes_preserve S (by simp) (pIdx := 10) (by simp) hV0DL hR1DL
      (fun a hNot0 hNot1 => (bTot.mem a hNot0).trans (bAcc.mem a hNot1))
  obtain ⟨hSpRec, hTrRec, hPrRec, hDisjRec, hKeyRec, hSlot0Rec⟩ :=
    pvApplyWithdrawReceipt_preserves S h11 hV0DL hR1DL hAppRec
  have hHdrAl : SlotHdrAgree S sAl := slotHdrAgree_of_mem_outside_spans S hHdrPend (fun j hj => by
    have hBJ := slotPtr_bounds S hj
    dsimp only at hBJ
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    refine ⟨hMemAbovePend _ (by omega), fun k hk => ?_⟩
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hA80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
      u64_add_toNat_noWrap (a := S.slots.slotPtr j) (b := ABI.accDataLenOffset) (by omega)
    have hX : (S.slots.slotPtr j + ABI.accDataLenOffset + UInt64.ofNat k).toNat =
        (S.slots.slotPtr j).toNat + 80 + k := by
      rw [u64_add_toNat_noWrap (a := S.slots.slotPtr j + ABI.accDataLenOffset)
        (b := UInt64.ofNat k) (by omega), hA80, hK]
    exact hMemAbovePend _ (by omega))
  have hHdrRec : SlotHdrAgree S sRec :=
    slotHdrAgree_of_mem_outside_spans S (slotHdrAgree_of_mem_outside_spans S hHdrAl hDisjTot) hDisjRec
  have hKeyRec10 : ∀ k : Nat, k < 32 →
      sRec.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) =
        S.slots.sPre.mem (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k) := by
    intro k hk
    have hB10 := slotPtr_bounds S (j := 10) (by simp)
    dsimp only at hB10
    have hKP : (AccountView.keyPtr (S.slots.slotPtr 10)).toNat = (S.slots.slotPtr 10).toNat + 8 := by
      unfold AccountView.keyPtr
      exact u64_add_toNat_noWrap (by
        change _ + 8 < _
        omega)
    have hK : (UInt64.ofNat k).toNat = k := by
      change k % 2 ^ 64 = k
      exact Nat.mod_eq_of_lt (by omega)
    have hX : (AccountView.keyPtr (S.slots.slotPtr 10) + UInt64.ofNat k).toNat =
        (S.slots.slotPtr 10).toNat + 8 + k := by
      rw [u64_add_toNat_noWrap (by omega), hKP, hK]
    exact (hKeyRec k hk).trans <| (hKeyTot k hk).trans <|
      (hMemAbovePend _ (by omega)).trans <| (hKeyPend k hk).trans (hMemClk _ (by
        rw [hSpEq]
        omega))
  have hTrRecNil : sRec.cpiTrace = [] := by
    have hTr0 : (sPreCpi S cpiH).cpiTrace = [] := rfl
    exact hTrRec.trans (bTot.tr.trans (bAcc.tr.trans (hTrAl.trans (hTrM.trans (bPend.tr.trans (hTrClk.trans hTr0))))))
  have hPrRecEq : sRec.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges :=
    hPrRec.trans (bTot.priv.trans (bAcc.priv.trans (hPrAl.trans (hPrM.trans (bPend.priv.trans hPrClk)))))
  have hTrailOk : 0 < (if (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0) = true
        then UInt64.ofNat ms'.length - 11 else sM.readU64 (mCtx + 16)).toNat →
      mktStart = S.slots.slotPtr 11 ∧
      11 + (if (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0) = true
        then UInt64.ofNat ms'.length - 11 else sM.readU64 (mCtx + 16)).toNat ≤ ms'.length := by
    intro hPosN
    have hGeN : (11 : UInt64) +
        (if (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0) = true
          then UInt64.ofNat ms'.length - 11 else sM.readU64 (mCtx + 16)) ≤
        UInt64.ofNat ms'.length := by
      simpa using hNGeMkts
    have hGeNat := UInt64.le_iff_toNat_le.mp hGeN
    have hLe256 : (if (sClk.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) == 0) = true
        then UInt64.ofNat ms'.length - 11 else sM.readU64 (mCtx + 16)).toNat ≤ 256 := by
      dsimp only [ms'] at h11 hN1 hNLen hCnt hMkLe ⊢
      split
      · have e11 : (11 : UInt64).toNat = 11 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hNLen, e11]
        omega
      · rw [hM16]
        omega
    have e11 : (11 : UInt64).toNat = 11 := rfl
    rw [u64_add_toNat_noWrap (by omega), e11, hNLen] at hGeNat
    exact ⟨hMktEq (by omega), hGeNat⟩
  obtain ⟨hCpiPay, hSlot0Post⟩ := settlePayTail_spec S h11 hTrailOk
    (by
      rw [hSpRec, bTot.sp, bAcc.sp]
      rw [hSpPend] at hSpM
      rw [hSpEq] at hSpLoClk hSpHiClk
      omega)
    hTrRecNil hPrRecEq hHdrRec hKeyRec10 hTail
  -- Committed `v1.totalShares = v0.totalShares - burn`
  have hSlot0Fields :
      post.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) ∧
      post.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size ∧
      post.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) =
        (readVault (c.acctOrEmpty vault.key).data).totalShares -
          (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares := by
    rw [hV0DL] at hB0
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hSlot0FromTot : ∀ x : UInt64,
        (S.slots.slotPtr 0).toNat ≤ x.toNat →
        x.toNat < (S.slots.slotPtr 0).toNat + 88 + 304 →
        post.mem x = sTot.mem x := fun x hxLo hxHi =>
      (hSlot0Post x hxLo (by omega)).trans (hSlot0Rec x hxLo (by omega))
    have hLamEq : post.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) := by
      have h1 : post.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
          sTot.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) := by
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
        exact hSlot0FromTot _ (by omega) (by omega)
      have hAlPend : sAl.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
          sPend.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) := by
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
        exact hMemAbovePend _ (by omega)
      have hClkPre : sClk.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) := by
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
        exact hMemClk _ (by
          rw [hSpEq]
          omega)
      exact h1.trans (hLamTot.trans (hAlPend.trans (hLamPend.trans hClkPre)))
    have hDLEq : post.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
      have hDLPre : S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
        have h2 := dataLen_sPreCpi S defaultCpiHandler (i := 0) (by simp)
        unfold AccountView.dataLen rawLoadU64 at h2
        exact (SvmStep.ok.inj h2).1.trans hVSz
      rw [← hDLPre]
      have h1 : post.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
          sTot.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) := by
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
        exact hSlot0FromTot _ (by omega) (by omega)
      have hAlPend : sAl.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
          sPend.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) := by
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
        exact hMemAbovePend _ (by omega)
      have hClkPre : sClk.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) := by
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
        exact hMemClk _ (by
          rw [hSpEq]
          omega)
      exact h1.trans (hDLTot.trans (hAlPend.trans (hDLPend.trans hClkPre)))
    have hTotEq : post.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) =
        (readVault (c.acctOrEmpty vault.key).data).totalShares -
          (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares := by
      have h1 : post.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) =
          sTot.readU64 (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.totalShares) := by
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
        exact hSlot0FromTot _ (by omega) (by omega)
      rw [h1, hReadTot, hTotShEq, hBurnEq]
    exact ⟨hLamEq, hDLEq, hTotEq⟩
  rw [hBurnEq, hCurShEq, hTotShEq] at hBndReq
  have hPayCap : payout.toNat ≤
      (readReceipt (c.acctOrEmpty receipt.key).data).pendingWithdrawShares.toNat *
        spotEquityOf (c.acctOrEmpty vaultPfl.key).data /
        (readVault (c.acctOrEmpty vault.key).data).totalShares.toNat := by
    omega
  have hPayLeEq : payout.toNat ≤ spotEquityOf (c.acctOrEmpty vaultPfl.key).data :=
    payout_le_equity_of_cap
      (Nat.le_trans (UInt64.le_iff_toNat_le.mp hBndReq.1.1) (UInt64.le_iff_toNat_le.mp hBndReq.1.2))
      hPayCap
  exact ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg,
    percProg, rest, payout, rfl, hCpiPay, hBurnPos, hBndReq.1.1, hBndReq.1.2,
    hCapEqSpot ▸ hCapFit, hPayCap, hPayLeEq, fun hLamNz =>
      commit_slot0_totalShares S cpiH (by simp) hOk hWrV hLamNz
        (hSlot0Fields.1.trans (sPre_lamports_eq S (by simp)))
        hSlot0Fields.2.1 hSlot0Fields.2.2⟩

/-! ### 3. Combined Half 1 (`S03.b`) Master Theorem (`WithdrawVaultSpotEquityCap`) -/

/-- **Half 1 (`S03.b`) Proved:** Every passing Op 3 (`WithdrawVault`) or Op 9
    (`SettleMaturedWithdrawVault`) on REAL `Percolator.PercolatorVault.dispatch` under ANY
    `cpiH : VerifyCpiHandler` emits a Core `WithdrawCollateral` payout bounded by
    `⌊burn · spotEquity / v0.totalShares⌋` and commits `v1.totalShares = v0.totalShares - burn`. -/
theorem withdrawVaultSpotEquityCap_proved : WithdrawVaultSpotEquityCap := by
  intro c pid ms sg ix cpiH post S hIx hTag hOk
  rcases hTag with h3 | h9
  · obtain ⟨v, r, o, dt, dx, pf, au, mi, dv, tp, pp, rs, pay, hMs, hPay, hBP, hBR, hRV,
      hFit, hCap, hLe, hCom⟩ := withdrawVault_spotEquityCap S hIx h3 hOk
    exact ⟨v, r, o, dt, dx, pf, au, mi, dv, tp, pp, rs, pay, hMs, by
      dsimp only
      rw [ite_eq_left h3]
      exact ⟨hPay, hBP, hBR, hRV, hFit, hCap, hLe, hCom⟩⟩
  · obtain ⟨v, r, o, dt, dx, pf, au, mi, dv, tp, pp, rs, pay, hMs, hPay, hBP, hBR, hRV,
      hFit, hCap, hLe, hCom⟩ := settleMatured_spotEquityCap S hIx h9 hOk
    have hNe3 : byteArrayRead ix 0 ≠ 3 := by
      rw [h9]
      decide
    exact ⟨v, r, o, dt, dx, pf, au, mi, dv, tp, pp, rs, pay, hMs, by
      dsimp only
      rw [ite_eq_right hNe3]
      exact ⟨hPay, hBP, hBR, hRV, hFit, hCap, hLe, hCom⟩⟩

end Percolator.Vault.Proofs.SpotSettle

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SpotSettle.")
