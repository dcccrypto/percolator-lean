import Percolator.Vault.Proofs.VaultSettleClock
import Percolator.Verify.PromiseVaultWithdrawStack

/-!
# Percolator.Vault.Proofs.VaultSettlePre

Executes `PercolatorVault.dispatch` opcode 9 (`handleSettleMaturedWithdrawVault`) from
entry through `getClockSlot`, lockup/matured checks, Issue `#194` `destTok` pinning,
`storeU64 totalPendingShares`, `loadFreshPvNav` + `pvCheckDepositSpotAligned` (via
`withdrawClock_idle_tail` / `withdrawClock_open_tail` on `pendChain`), `livePayout`,
`pvExitCapLimit` (`auditSettleMaturedPayout`), `accruePvReceipt`, and `storeU64 totalShares`,
returning a clean `Op9PreApply` bundle right before `pvApplyWithdrawReceipt`.
-/
namespace Percolator.Vault.Proofs.SettlePre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.CpiCallerTransport
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.CpiSlotEffect
open Percolator Percolator.PercolatorVault Percolator.Core.Kernels.Specs
open Percolator.Vault.Audit Percolator.Vault.CrossAudit
open Percolator.Vault.Proofs.ExitFwd Percolator.Vault.Proofs.SettleClock
open Percolator.Verify Percolator.Verify.PromiseVaultPayFwd
open Percolator.Verify.PromiseVaultDelayedExitFwd Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.PromiseInsBufWithdrawFwd Percolator.Verify.PromiseCoreDebitFwd

/-- Post-`storeU64 totalShares` execution bundle right before `pvApplyWithdrawReceipt` in Op 9. -/
structure Op9PreApply {c : Chain} {pid corePid vault receipt owner destTok dex pfl auth mint dexVault : Pubkey}
    {trail : List Pubkey} {m : Nat}
    (wm : List TxAccMeta) (hLenM : 11 + m ≤ wm.length)
    (S : Prefix (11 + m) c wm [] settleMaturedIx pid)
    (wClk w0 sTot : SvmState) : Prop where
  roomW : StackRoom wClk 1265
  allocW : wClk.txDataAllocated = 0
  slotW : wClk.slot = c.slot
  cfgW : CfgEq (swapCpi (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid] S.slots.sPre) wClk
  memW0 : MemStackOr S.slots.sPre w0 (fun _ => False)
  wClkMem : ∀ x, wClk.mem x = (w0.writeU64 (S.slots.dataPtr 0 + PvOff.totalPendingShares)
    ((readVault (c.acctOrEmpty vault).data).totalPendingShares -
      (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares)).mem x
  sTotSp : sTot.stackSp = wClk.stackSp
  sTotAlloc : sTot.txDataAllocated = 0
  sTotSlot : sTot.slot = c.slot
  sTotCfg : CfgEq (swapCpi (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid] S.slots.sPre) sTot
  memStTot : MemStackOr (swapCpi (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid] S.slots.sPre) sTot
    (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1))
  sTotMem : ∀ x,
    let v0 := readVault (c.acctOrEmpty vault).data
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    let burn := r0.pendingWithdrawShares
    let active := if r0.shares ≥ burn then r0.shares - burn else 0
    let dt := if c.slot > r0.lastAccrualSlot then c.slot - r0.lastAccrualSlot else 0
    let newCum := PercolatorVault.satAdd64 r0.cumShareSlots (PercolatorVault.satMul64 active dt)
    sTot.mem x =
      ((((w0.writeU64 (S.slots.dataPtr 0 + PvOff.totalPendingShares) (v0.totalPendingShares - burn)).writeU64
        (S.slots.dataPtr 0 + PvOff.totalShares) (v0.totalShares - burn)).writeU64
        (S.slots.dataPtr 1 + PvRecOff.cumShareSlots) newCum).writeU64
        (S.slots.dataPtr 1 + PvRecOff.lastAccrualSlot) c.slot).mem x
  sTotRec : ∀ (off : UInt64), off.toNat + 8 ≤ PvRecOff.size.toNat →
    (off.toNat + 8 ≤ PvRecOff.cumShareSlots.toNat ∨ PvRecOff.cumShareSlots.toNat + 8 ≤ off.toNat) →
    (off.toNat + 8 ≤ PvRecOff.lastAccrualSlot.toNat ∨ PvRecOff.lastAccrualSlot.toNat + 8 ≤ off.toNat) →
    sTot.readU64 (S.slots.dataPtr 1 + off) = byteArrayReadU64 (c.acctOrEmpty receipt).data off.toNat
  dispatchToApply :
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    let burn := r0.pendingWithdrawShares
    let pay := auditSettleMaturedPayout c vault receipt pfl
    let mktStart : UInt64 := if UInt64.ofNat wm.length > 11 then S.slots.slotPtr 11 else 0
    let st := swapCpi (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid] S.slots.sPre
    PercolatorVault.dispatch ACC_MEM_LO st =
      (do
        pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) (r0.shares - burn) burn
        if pay > 0 then
          let accs7 ← stackAlloc 56
          storeU64 accs7 0  (S.slots.slotPtr 4)
          storeU64 accs7 8  (S.slots.slotPtr 5)
          storeU64 accs7 16 (S.slots.slotPtr 6)
          storeU64 accs7 24 (S.slots.slotPtr 3)
          storeU64 accs7 32 (S.slots.slotPtr 7)
          storeU64 accs7 40 (S.slots.slotPtr 8)
          storeU64 accs7 48 (S.slots.slotPtr 9)
          let bump ← loadU8 (S.slots.dataPtr 0) PvOff.pdaBump
          cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral pay
            (AccountView.keyPtr (S.slots.slotPtr 0)) bump 1 mktStart (UInt64.ofNat m)
        pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) pay) sTot

theorem op9_to_apply
    {c : Chain} {pid corePid vault receipt owner destTok dex pfl auth mint dexVault : Pubkey}
    {trail : List Pubkey} {m : Nat}
    (hLenM : 11 + m ≤ (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail).length)
    (hSetup : LocalTxSetup c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) [] settleMaturedIx pid)
    (hSz1856 : ∀ a ∈ withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail, (c.acctOrEmpty a.key).data.size ≤ 1856)
    (hPre : AuditVaultExitPre c pid corePid vault receipt owner dex pfl
      (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares)
    (hUnlock : (readReceipt (c.acctOrEmpty receipt).data).withdrawUnlockSlot ≤ c.slot)
    (hDstOwn : (c.acctOrEmpty destTok).owner = splTokenProgId)
    (hDstSz : 165 ≤ (c.acctOrEmpty destTok).data.size)
    (hDstState : readSplState (c.acctOrEmpty destTok).data = 1)
    (hDstHolder : readSplOwner (c.acctOrEmpty destTok).data = owner)
    (hDexSz : (c.acctOrEmpty dex).data.size = DexOff.size.toNat)
    (hDstMint : readSplMint (c.acctOrEmpty destTok).data = (Dex.readBytes (c.acctOrEmpty dex).data).quoteMint)
    (hFresh : AuditPortfolioFresh c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) vault pfl corePid m hLenM) :
    ∃ wClk w0 sTot, Op9PreApply (pid := pid) (corePid := corePid) (vault := vault) (receipt := receipt)
      (owner := owner) (destTok := destTok) (dex := dex) (pfl := pfl) (auth := auth) (mint := mint)
      (dexVault := dexVault) (trail := trail) (withdrawVaultMetas vault receipt owner destTok dex pfl
      auth mint dexVault splTokenProgId corePid trail) hLenM
      (prefix_of_localSetup hLenM hSetup (auditPortfolioFresh_len_le64 hFresh) (by decide) hSz1856)
      wClk w0 sTot := by
  let wm := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
    splTokenProgId corePid trail
  let ix := settleMaturedIx
  let v0 := readVault (c.acctOrEmpty vault).data
  let r0 := readReceipt (c.acctOrEmpty receipt).data
  let burn := r0.pendingWithdrawShares
  let pay := auditSettleMaturedPayout c vault receipt pfl
  have hLen11 : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  have hK0 : (wm[0]'(by omega)).key = vault := rfl
  have hK1 : (wm[1]'(by omega)).key = receipt := rfl
  have hK2 : (wm[2]'(by omega)).key = owner := rfl
  have hK3 : (wm[3]'(by omega)).key = destTok := rfl
  have hK4 : (wm[4]'(by omega)).key = dex := rfl
  have hK5 : (wm[5]'(by omega)).key = pfl := rfl
  have hK9 : (wm[9]'(by omega)).key = splTokenProgId := rfl
  have hK10 : (wm[10]'(by omega)).key = corePid := rfl
  let S : Prefix (11 + m) c wm [] ix pid :=
    prefix_of_localSetup hLenM hSetup (auditPortfolioFresh_len_le64 hFresh) (by decide) hSz1856
  have hWr (j : Nat) (hj : j < wm.length) (hw : (wm[j]'hj).isWritable = true) :
      metaIsWritable wm (wm[j]'hj).key = true :=
    List.any_eq_true.mpr ⟨wm[j]'hj, List.getElem_mem hj, by simp [hw]⟩
  have hWrV : metaIsWritable wm vault = true := hWr 0 (by omega) rfl
  have hWrR : metaIsWritable wm receipt = true := hWr 1 (by omega) rfl
  have hWrO : metaIsWritable wm owner = true := hWr 2 (by omega) rfl
  let runtime := coreSplCpiHandler corePid pid
  let linked := [pubkeyToBytes corePid]
  let st := swapCpi runtime linked S.slots.sPre
  have hValidSt : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := S.slots.sPre) rfl S.slots.validInput
  have hSpLen : S.slots.specs.length = wm.length := by simp [TxSlotBundle.specs, txAccSpecs_length]
  have hLenS : 11 + m ≤ S.slots.specs.length := hSpLen.symm ▸ hLenM
  have hNdSpec (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(by omega)).isDup = false :=
    S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ hj)
  have hWmLt64 : wm.length < 2 ^ 64 := by
    have := S.slots.validInput.lenLt64
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using this
  have hRoute : PercolatorVault.dispatch ACC_MEM_LO st = handleSettleMaturedWithdrawVault ACC_MEM_LO st := by
    have hOp : CheckedDispatch.OpcodeInput 9 ACC_MEM_LO st := by
      obtain ⟨n0, a0, slice, pidPtr, hP, hL, hB⟩ :=
        StrictInput.opcode S.bounds (show byteArrayRead ix 0 = 9 from rfl) (by decide) pid STACK_MEM_HI
      have hv0 : ValidSerializedInput (vEntry S STACK_MEM_HI) ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
        Contract.stack_input STACK_MEM_HI S.slots.validInput
      have hInj := SvmStep.ok.inj (hv0.parseIxOnly_valid.symm.trans hP)
      exact ⟨n0, a0, slice, pidPtr, hInj.1 ▸ hValidSt.parseIxOnly_valid, hL, hB⟩
    exact TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp
  have hImg (j : Nat) (hj : j < 11 + m) := AccountImage.of_input (bundleM S hLenM) (st := st) rfl ⟨j, hj⟩ rfl
  have hBnd (j : Nat) (hj : j < 11 + m) :=
    slot_bounds hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdSpec j hj)
  have hEnd (j : Nat) (hj : j < 11 + m) :
      (S.slots.slotPtr j).toNat + 88 + (c.acctOrEmpty (wm[j]'(by omega)).key).data.size < 2 ^ 64 := by
    have h0 := (hBnd j hj).1.2
    have hL : (st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (wm[j]'(by omega)).key).data.size := (hImg j hj).2.size
    change (S.slots.slotPtr j).toNat +
      (88 + (st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat) < 2 ^ 64 at h0
    rw [hL] at h0
    omega
  have hDPtr (j : Nat) (hj : j < 11 + m) : (S.slots.dataPtr j).toNat = (S.slots.slotPtr j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by
      have := hEnd j hj
      omega)
  have hStU64 (j : Nat) (hj : j < 11 + m) (off : UInt64)
      (ho : off.toNat + 8 ≤ (c.acctOrEmpty (wm[j]'(by omega)).key).data.size) :
      st.readU64 (S.slots.dataPtr j + off) =
        byteArrayReadU64 (c.acctOrEmpty (wm[j]'(by omega)).key).data off.toNat := by
    have hB1 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr j).toNat := (hBnd j hj).1.1
    have hE := hEnd j hj
    have hD := hDPtr j hj
    have hSzLt : (c.acctOrEmpty (wm[j]'(by omega)).key).data.size < 2 ^ 64 := by omega
    have hSpan : SpanValid (S.slots.dataPtr j) (UInt64.ofNat (c.acctOrEmpty (wm[j]'(by omega)).key).data.size) :=
      ⟨by omega, by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
        omega⟩
    exact (rb_u64_of_mem (fun k hk => (hImg j hj).2.bytes k (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt] at hk
      exact hk)) hSpan (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
      exact ho)).symm
  have hStU32 (j : Nat) (hj : j < 11 + m) (off : UInt64)
      (ho : off.toNat + 4 ≤ (c.acctOrEmpty (wm[j]'(by omega)).key).data.size) :
      st.readU32 (S.slots.dataPtr j + off) =
        byteArrayReadU32 (c.acctOrEmpty (wm[j]'(by omega)).key).data off.toNat := by
    have hB1 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr j).toNat := (hBnd j hj).1.1
    have hE := hEnd j hj
    have hD := hDPtr j hj
    have hSzLt : (c.acctOrEmpty (wm[j]'(by omega)).key).data.size < 2 ^ 64 := by omega
    have hSpan : SpanValid (S.slots.dataPtr j) (UInt64.ofNat (c.acctOrEmpty (wm[j]'(by omega)).key).data.size) :=
      ⟨by omega, by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
        omega⟩
    exact (rb_u32_of_mem (fun k hk => (hImg j hj).2.bytes k (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt] at hk
      exact hk)) hSpan (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
      exact ho)).symm
  have hStPk (j : Nat) (hj : j < 11 + m) (off : UInt64)
      (ho : off.toNat + 32 ≤ (c.acctOrEmpty (wm[j]'(by omega)).key).data.size) :
      readPubkey st (S.slots.dataPtr j + off) =
        byteArrayReadPubkey (c.acctOrEmpty (wm[j]'(by omega)).key).data off.toNat := by
    have hE := hEnd j hj
    have hD := hDPtr j hj
    have hAdd : (S.slots.dataPtr j + off).toNat = (S.slots.dataPtr j).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hU (w : Nat) (hw : w < 4) :
        st.readU64 (S.slots.dataPtr j + off + UInt64.ofNat (w * 8)) =
          byteArrayReadU64 (c.acctOrEmpty (wm[j]'(by omega)).key).data (off.toNat + w * 8) := by
      have hAssoc : S.slots.dataPtr j + off + UInt64.ofNat (w * 8) =
          S.slots.dataPtr j + (off + UInt64.ofNat (w * 8)) := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (k := w * 8) (by omega), hAdd,
          u64_add_toNat_noWrap (by
            rw [u64_add_ofNat_toNat_noWrap (k := w * 8) (by omega)]
            omega),
          u64_add_ofNat_toNat_noWrap (k := w * 8) (by omega)]
        omega
      rw [hAssoc, hStU64 j hj (off + UInt64.ofNat (w * 8)) (by
        rw [u64_add_ofNat_toNat_noWrap (k := w * 8) (by omega)]
        omega), u64_add_ofNat_toNat_noWrap (k := w * 8) (by omega)]
    unfold readPubkey byteArrayReadPubkey
    have h0 := hU 0 (by decide)
    have h1 := hU 1 (by decide)
    have h2 := hU 2 (by decide)
    have h3 := hU 3 (by decide)
    rw [show UInt64.ofNat (0 * 8) = 0 from rfl, u64_add_0, Nat.zero_mul, Nat.add_zero] at h0
    rw [show UInt64.ofNat (1 * 8) = 8 from rfl] at h1
    rw [show UInt64.ofNat (2 * 8) = 16 from rfl] at h2
    rw [show UInt64.ofNat (3 * 8) = 24 from rfl] at h3
    rw [h0, h1, h2, h3]
  have hRoom0 : StackRoom st 41 := by
    have hHi : st.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    exact ⟨by
      change 41 ≤ STACK_MEM_HI.toNat
      decide, Nat.le_refl _⟩
  have hAlign0 : st.stackSp.toNat % 8 = 0 := by
    have hHi : st.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    rw [hHi]
    decide
  obtain ⟨s1, hClk, hPl1, hMem1, hSp1⟩ := getClockSlot_plain_pv st hRoom0 hAlign0
  obtain ⟨m1, sp1, hS1Eq⟩ := hPl1
  have hSl1 : s1.slot = c.slot := by
    rw [hS1Eq]
    rfl
  have hTs1 : s1.unixTimestamp = c.unixTimestamp := by
    rw [hS1Eq]
    rfl
  have hAgree1 (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : s1.mem x = st.mem x :=
    hMem1 x fun bad => by
      rcases bad with hLo | hF
      · exact Nat.not_lt_of_ge hx hLo
      · exact hF
  have hS1U64 (j : Nat) (hj : j < 11 + m) (off : UInt64)
      (ho : off.toNat + 8 ≤ (c.acctOrEmpty (wm[j]'(by omega)).key).data.size) :
      s1.readU64 (S.slots.dataPtr j + off) =
        byteArrayReadU64 (c.acctOrEmpty (wm[j]'(by omega)).key).data off.toNat := by
    have hB1 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr j).toNat := (hBnd j hj).1.1
    have hE := hEnd j hj
    have hD := hDPtr j hj
    have hAdd : (S.slots.dataPtr j + off).toNat = (S.slots.dataPtr j).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_mem_agree (by omega) fun z hz => hAgree1 z (by
      have := hz.1
      omega)).trans (hStU64 j hj off ho)
  let newPend := v0.totalPendingShares - burn
  let sPend := s1.writeU64 (S.slots.dataPtr 0 + PvOff.totalPendingShares) newPend
  have hPendCover : burn ≤ v0.totalPendingShares := by
    have hPc := hPre.pendCover
    have hGe : burn ≥ burn := UInt64.le_refl _
    simpa only [burn, r0, v0, hGe, ↓reduceIte] using hPc
  let SP := pendPrefix S hLenM newPend
  have hPvPendFit : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat := by decide
  have hS1Hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hHi : st.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    omega
  have hS1Lo : 1337 ≤ s1.stackSp.toNat := by
    have hHi : st.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
    omega
  have hS1Al : s1.stackSp.toNat % 8 = 0 := by
    have hHi : st.stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
    omega
  let capNat := (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital +
    (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm
  let mktStart : UInt64 := if UInt64.ofNat wm.length > 11 then S.slots.slotPtr 11 else 0
  obtain ⟨wClk, hPlW, hMemW, hRoomW, hNavSpotRun⟩ :=
    op9_nav_spot hLenM hSetup hPre hFresh S s1 hAgree1 hSl1 hTs1 hS1Hi hS1Lo hS1Al newPend
  obtain ⟨mW, spW, hWEq⟩ := hPlW
  have hWSl : wClk.slot = c.slot := by
    rw [hWEq]
    exact hSl1
  have hWAlloc : wClk.txDataAllocated = 0 := by
    rw [hWEq]
    change s1.txDataAllocated = 0
    rw [hS1Eq]
    rfl
  have hWCfg : CfgEq st wClk := by
    rw [hWEq]
    change CfgEq st { s1 with mem := mW, stackSp := spW }
    rw [hS1Eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hMemStW : MemStackOr st wClk (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) := by
    intro x hx
    have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hLt => hx (Or.inl hLt)
    have hWSP : wClk.mem x = SP.slots.sPre.mem x := hMemW x fun bad => by
      rcases bad with hLo | hF
      · exact Nat.not_lt_of_ge hGe hLo
      · exact hF
    rw [hWSP, pendChain_sPre_mem S hLenM hSetup.keys newPend hPre.vaultSize x]
    have hE0 := hEnd 0 (by omega)
    have hD0 := hDPtr 0 (by omega)
    rw [hK0, hPre.vaultSize] at hE0
    have hOff : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat =
        (S.slots.dataPtr 0).toNat + PvOff.totalPendingShares.toNat := u64_add_toNat_noWrap (by omega)
    have hLim : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 := by omega
    rw [mem_writeU64_outside_span _ _ _ _ hLim (fun hIn => hx (Or.inr (Or.inl ⟨by
      change (S.slots.dataPtr 0).toNat ≤ x.toNat
      have := hIn.1
      omega, by
      change x.toNat < (S.slots.dataPtr 0).toNat + PvOff.size.toNat
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have := hIn.2
      omega⟩)))]
    rfl
  have hWReadSlot (j : Nat) (hj : j < 11 + m) (hNe0 : j ≠ 0) (off : UInt64)
      (ho : off.toNat + 8 ≤ (c.acctOrEmpty (wm[j]'(by omega)).key).data.size) :
      wClk.readU64 (S.slots.dataPtr j + off) =
        byteArrayReadU64 (c.acctOrEmpty (wm[j]'(by omega)).key).data off.toNat := by
    have hB := hBnd j hj
    have hB1 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr j).toNat := hB.1.1
    have hE := hEnd j hj
    have hD := hDPtr j hj
    have hAdd : (S.slots.dataPtr j + off).toNat = (S.slots.dataPtr j).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hDisj := slot_disj_of_nonDup S (a := 0) (b := j) (by omega) (by omega) (Ne.symm hNe0)
      (hNdSpec 0 (by omega)) (hNdSpec j hj)
    refine (readU64_eq_of_mem_agree (by omega) fun z hz => ?_).trans (hStU64 j hj off ho)
    have hGe : STACK_MEM_HI.toNat ≤ z.toNat := by
      have := hz.1
      omega
    have hWSP : wClk.mem z = SP.slots.sPre.mem z := hMemW z fun bad => by
      rcases bad with hLo | hF
      · exact Nat.not_lt_of_ge hGe hLo
      · exact hF
    rw [hWSP, pendChain_sPre_mem S hLenM hSetup.keys newPend hPre.vaultSize z]
    have hE0 := hEnd 0 (by omega)
    have hD0 := hDPtr 0 (by omega)
    rw [hK0, hPre.vaultSize] at hE0
    have hOff : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat =
        (S.slots.dataPtr 0).toNat + PvOff.totalPendingShares.toNat := u64_add_toNat_noWrap (by omega)
    have hLim : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 := by omega
    rw [mem_writeU64_outside_span _ _ _ _ hLim (fun hIn => by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rcases hDisj with hL | hR
      · change (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty vault).data.size ≤ (S.slots.slotPtr j).toNat at hL
        rw [hPre.vaultSize] at hL
        have := hIn.2
        have := hz.1
        omega
      · change (S.slots.slotPtr j).toNat + 88 + (c.acctOrEmpty (wm[j]'(by omega)).key).data.size ≤
          (S.slots.slotPtr 0).toNat at hR
        have := hIn.1
        have := hz.2
        omega)]
    rfl
  have hWTotSh : wClk.readU64 (S.slots.dataPtr 0 + PvOff.totalShares) = v0.totalShares := by
    have hB0 := hBnd 0 (by omega)
    have hE0 := hEnd 0 (by omega)
    have hD0 := hDPtr 0 (by omega)
    rw [hK0, hPre.vaultSize] at hE0
    have hTotFit : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat := by decide
    have hAdd : (S.slots.dataPtr 0 + PvOff.totalShares).toNat = (S.slots.dataPtr 0).toNat + PvOff.totalShares.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hOff : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat =
        (S.slots.dataPtr 0).toNat + PvOff.totalPendingShares.toNat := u64_add_toNat_noWrap (by omega)
    have hLim : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 := by omega
    refine (readU64_eq_of_mem_agree (by omega) fun z hz => ?_).trans (hStU64 0 (by omega) PvOff.totalShares (by
      rw [hK0, hPre.vaultSize]
      decide))
    have hGe : STACK_MEM_HI.toNat ≤ z.toNat := by
      have hB01 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 0).toNat := hB0.1.1
      have := hz.1
      omega
    have hWSP : wClk.mem z = SP.slots.sPre.mem z := hMemW z fun bad => by
      rcases bad with hLo | hF
      · exact Nat.not_lt_of_ge hGe hLo
      · exact hF
    rw [hWSP, pendChain_sPre_mem S hLenM hSetup.keys newPend hPre.vaultSize z]
    rw [mem_writeU64_outside_span _ _ _ _ hLim (fun hIn => by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hSep : PvOff.totalShares.toNat + 8 ≤ PvOff.totalPendingShares.toNat := by decide
      have := hIn.1
      have := hIn.2
      have := hz.1
      have := hz.2
      omega)]
    rfl
  have hTotPos : 0 < v0.totalShares := UInt64.lt_iff_toNat_lt.mpr (by
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h1 : (0 : UInt64).toNat < r0.pendingWithdrawShares.toNat := UInt64.lt_iff_toNat_lt.mp hPre.burnPos
    have h2 : r0.pendingWithdrawShares.toNat ≤ r0.shares.toNat := UInt64.le_iff_toNat_le.mp hPre.burnLeShares
    have h3 : r0.shares.toNat ≤ v0.totalShares.toNat := UInt64.le_iff_toNat_le.mp hPre.totCover
    omega)
  have hTotNz : v0.totalShares ≠ 0 := fun h => by
    rw [h] at hTotPos
    exact absurd hTotPos (by decide)
  let liveVal := auditProRata burn capNat v0.totalShares
  have hBurnNz : burn ≠ 0 := fun h => by
    have hP := hPre.burnPos
    change 0 < burn at hP
    rw [h] at hP
    exact absurd hP (by decide)
  have hRecRd (off : UInt64) (ho : off.toNat + 8 ≤ PvRecOff.size.toNat) :
      wClk.readU64 (S.slots.dataPtr 1 + off) = byteArrayReadU64 (c.acctOrEmpty receipt).data off.toNat :=
    hWReadSlot 1 (by omega) (by decide) off (by
      rw [hK1, hPre.recSize]
      exact ho)
  have hCapLimitRun : pvExitCapLimit (S.slots.dataPtr 1) burn liveVal c.slot wClk = .ok pay wClk := by
    unfold pvExitCapLimit
    refine (bind_ok (rfl : loadU64 _ PvRecOff.pendingWithdrawShares wClk = _)).trans ?_
    rw [hRecRd PvRecOff.pendingWithdrawShares (by decide)]
    refine (bind_ok (rfl : loadU64 _ PvRecOff.withdrawUnlockSlot wClk = _)).trans ?_
    rw [hRecRd PvRecOff.withdrawUnlockSlot (by decide)]
    refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hPre.burnPos))).trans ?_
    refine (bind_ok (require_succeeds _ _ _ (decide_eq_true (UInt64.le_refl burn)))).trans ?_
    refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hUnlock))).trans ?_
    refine (bind_ok (rfl : loadU64 _ PvRecOff.exitCapPayout wClk = _)).trans ?_
    rw [hRecRd PvRecOff.exitCapPayout (by decide)]
    have hBurnPosNat : 0 < burn.toNat := UInt64.lt_iff_toNat_lt.mp hPre.burnPos
    have hCancel : burn.toNat * r0.exitCapPayout.toNat / burn.toNat = r0.exitCapPayout.toNat :=
      Nat.mul_div_cancel_left r0.exitCapPayout.toNat hBurnPosNat
    have hFitCap : burn.toNat * r0.exitCapPayout.toNat / burn.toNat < 2 ^ 64 := by
      rw [hCancel]
      exact r0.exitCapPayout.toNat_lt
    have hMd : Math.mulDiv64 burn r0.exitCapPayout burn wClk = .ok r0.exitCapPayout wClk := by
      rw [Math.mulDiv64_eval, ite_eq_left ⟨hBurnNz, hFitCap⟩, hCancel, UInt64.ofNat_toNat]
    refine (bind_ok hMd).trans ?_
    rfl
  let afterLive (livePayout : UInt64) : SolanaM Unit := do
    let payout ← pvExitCapLimit (S.slots.dataPtr 1) burn livePayout c.slot
    accruePvReceipt (S.slots.dataPtr 1) c.slot
    storeU64 (S.slots.dataPtr 0) PvOff.totalShares (v0.totalShares - burn)
    pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) (r0.shares - burn) burn
    if payout > 0 then
      let accs7 ← stackAlloc 56
      storeU64 accs7 0  (S.slots.slotPtr 4)
      storeU64 accs7 8  (S.slots.slotPtr 5)
      storeU64 accs7 16 (S.slots.slotPtr 6)
      storeU64 accs7 24 (S.slots.slotPtr 3)
      storeU64 accs7 32 (S.slots.slotPtr 7)
      storeU64 accs7 40 (S.slots.slotPtr 8)
      storeU64 accs7 48 (S.slots.slotPtr 9)
      let bump ← loadU8 (S.slots.dataPtr 0) PvOff.pdaBump
      cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral payout
        (AccountView.keyPtr (S.slots.slotPtr 0)) bump 1 mktStart (UInt64.ofNat m)
      pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) payout
    else pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) payout
  have hPrefixToAccrue :
      handleSettleMaturedWithdrawVault ACC_MEM_LO st =
        (if (capNat == 0) = true then Pure.pure (0 : UInt64) >>= afterLive
         else Math.mulDiv64 burn capNat v0.totalShares >>= afterLive) wClk := by
    unfold handleSettleMaturedWithdrawVault
    have hInj := SvmStep.ok.inj
      (S.slots.validInput.parseIxOnly_valid.symm.trans (TxBuilderAuto.parseIxOnly_ok S.slots))
    rw [bind_ok (hInj.1 ▸ hValidSt.parseIxOnly_valid)]
    dsimp only
    have hGe11 : (decide (UInt64.ofNat wm.length ≥ 11) && decide ((ixSlice S.slots).len ≥ 1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
        change 11 ≤ wm.length
        omega), by
        change (1 : UInt64) ≤ UInt64.ofNat settleMaturedIx.size
        decide⟩
    rw [bind_ok (require_succeeds _ _ _ hGe11)]
    have hNc (j : Nat) (hj : j < 10) :
        AccountView.nextCursor (S.slots.slotPtr j) st = .ok (S.slots.slotPtr (j + 1)) st :=
      hValidSt.nextCursor_at (by omega)
    have hNd (j : Nat) (hj : j < 11) :
        PercolatorVault.requireNonDup (S.slots.slotPtr j) st = .ok () st := by
      have hSv := hValidSt.slotsValid j (by omega)
      have hD := hNdSpec j (by omega)
      simp only [ValidAccSlot, hD, Bool.false_eq_true, ↓reduceIte] at hSv
      unfold PercolatorVault.requireNonDup
      refine (bind_ok (rfl : rawLoadU8 (S.slots.slotPtr j) st = .ok (st.readU8 (S.slots.slotPtr j)) st)).trans ?_
      have hSv1 : st.readU8 (S.slots.slotPtr j) = ABI.nonDupMarker := hSv.1
      rw [hSv1]
      exact require_succeeds _ _ _ rfl
    have hIsWr (j : Nat) (hj : j < 11) (hw : metaIsWritable wm (wm[j]'(by omega)).key = true) :
        AccountView.isWritable (S.slots.slotPtr j) st = .ok true st := by
      have hSv := hValidSt.slotsValid j (by omega)
      have hD := hNdSpec j (by omega)
      simp only [ValidAccSlot, hD, Bool.false_eq_true, ↓reduceIte] at hSv
      have hF := (txAccSpecs_nonDup_fields c wm [] (by omega) hD).2.2.2.2.1
      have hWrB : st.readU8 (S.slots.slotPtr j + ABI.accIsWritableOffset) = 1 := by
        have h1 : st.readU8 (S.slots.slotPtr j + ABI.accIsWritableOffset) =
            (S.slots.specs[j]'(by omega)).isWritable := hSv.2.2.1
        rw [h1]
        change ((txAccSpecs c wm [])[j]'(by
          rw [txAccSpecs_length]
          omega)).isWritable = 1
        rw [hF, hw]
        rfl
      unfold AccountView.isWritable
      refine (bind_ok (rfl : rawLoadU8 _ st = .ok (st.readU8 _) st)).trans ?_
      rw [hWrB]
      rfl
    rw [bind_ok (hNc 0 (by decide)), bind_ok (hNc 1 (by decide)), bind_ok (hNc 2 (by decide)),
      bind_ok (hNc 3 (by decide)), bind_ok (hNc 4 (by decide)), bind_ok (hNc 5 (by decide)),
      bind_ok (hNc 6 (by decide)), bind_ok (hNc 7 (by decide)), bind_ok (hNc 8 (by decide)),
      bind_ok (hNc 9 (by decide)),
      bind_ok (hNd 0 (by decide)), bind_ok (hNd 1 (by decide)), bind_ok (hNd 2 (by decide)),
      bind_ok (hNd 3 (by decide)), bind_ok (hNd 4 (by decide)), bind_ok (hNd 5 (by decide)),
      bind_ok (hNd 6 (by decide)), bind_ok (hNd 7 (by decide)), bind_ok (hNd 8 (by decide)),
      bind_ok (hNd 9 (by decide)), bind_ok (hNd 10 (by decide)),
      bind_ok (hIsWr 0 (by decide) hWrV), bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (hIsWr 1 (by decide) hWrR), bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (hIsWr 2 (by decide) hWrO), bind_ok (require_succeeds _ _ _ rfl)]
    rw [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl,
      show (2 : Nat) + 1 = 3 from rfl, show (3 : Nat) + 1 = 4 from rfl,
      show (4 : Nat) + 1 = 5 from rfl, show (5 : Nat) + 1 = 6 from rfl,
      show (6 : Nat) + 1 = 7 from rfl, show (7 : Nat) + 1 = 8 from rfl,
      show (8 : Nat) + 1 = 9 from rfl, show (9 : Nat) + 1 = 10 from rfl]
    have hKeyAt (j : Nat) (hj : j < 11 + m) :
        readPubkey st (AccountView.keyPtr (S.slots.slotPtr j)) = (wm[j]'(by omega)).key := (hImg j hj).1
    have hOwnAt (j : Nat) (hj : j < 11 + m) :
        readPubkey st (AccountView.ownerPtr (S.slots.slotPtr j)) =
          (c.acctOrEmpty (wm[j]'(by omega)).key).owner := (hImg j hj).2.owner
    have hLenAt (j : Nat) (hj : j < 11 + m) (n : UInt64)
        (h : (c.acctOrEmpty (wm[j]'(by omega)).key).data.size = n.toNat) :
        st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) = n := (hImg j hj).2.length h
    have hStPk' (j : Nat) (hj : j < 11 + m) (off : UInt64)
        (ho : off.toNat + 32 ≤ (c.acctOrEmpty (wm[j]'(by omega)).key).data.size) :
        readPubkey st (AccountView.dataPtr (S.slots.slotPtr j) + off) =
          byteArrayReadPubkey (c.acctOrEmpty (wm[j]'(by omega)).key).data off.toNat := hStPk j hj off ho
    have hProgId : readPubkey st S.slots.progIdPtr = pid := by
      have hCongr (a b : SvmState) (hm : a.mem = b.mem) (p : Ptr) : readPubkey a p = readPubkey b p := by
        cases a
        cases b
        cases hm
        rfl
      exact (hCongr st S.slots.sPre rfl S.slots.progIdPtr).trans (serializeTx_progId_eq c wm [] ix pid S.slots.hB)
    have hVFit (off : UInt64) (h : off.toNat + 32 ≤ PvOff.size.toNat) :
        off.toNat + 32 ≤ (c.acctOrEmpty (wm[0]'(by omega)).key).data.size := by
      rw [hK0, hPre.vaultSize]
      exact h
    have hRFit (off : UInt64) (h : off.toNat + 32 ≤ PvRecOff.size.toNat) :
        off.toNat + 32 ≤ (c.acctOrEmpty (wm[1]'(by omega)).key).data.size := by
      rw [hK1, hPre.recSize]
      exact h
    have hVSz0 : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat := by
      rw [hK0]
      exact hPre.vaultSize
    have hRSz1 : (c.acctOrEmpty (wm[1]'(by omega)).key).data.size = PvRecOff.size.toNat := by
      rw [hK1]
      exact hPre.recSize
    have hDSz4 : (c.acctOrEmpty (wm[4]'(by omega)).key).data.size = DexOff.size.toNat := by
      rw [hK4]
      exact hDexSz
    have hPSz5 : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat := by
      rw [hK5]
      exact hPre.pflSize
    have hNeRO : receipt ≠ owner :=
      prefix_key_ne S hLenM (i := 1) (j := 2) (by omega) (by omega) (by decide)
    have hPkNeRO : pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 1)) (AccountView.keyPtr (S.slots.slotPtr 2)) st =
        .ok false st :=
      (pubkeyEq_ok_iff ..).mpr ⟨by
        rw [hKeyAt 1 (by omega), hKeyAt 2 (by omega), hK1, hK2]
        exact (decide_eq_false hNeRO).symm, rfl⟩
    rw [bind_ok hPkNeRO, bind_ok (require_succeeds _ _ _ (by decide : (!false) = true))]
    have hCheckV : checkPvVault (S.slots.slotPtr 0) S.slots.progIdPtr st = .ok () st := by
      unfold checkPvVault
      have hOwnV : readPubkey st (AccountView.ownerPtr (S.slots.slotPtr 0)) = readPubkey st S.slots.progIdPtr := by
        rw [hOwnAt 0 (by omega), hK0, hPre.vaultOwner, hProgId]
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hOwnV).symm, rfl⟩)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
      refine (bind_ok (rfl : AccountView.dataLen _ st = _)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr (hLenAt 0 (by omega) _ hVSz0)))).trans ?_
      refine (bind_ok (rfl : loadU32 _ PvOff.magic st = _)).trans ?_
      change SolanaM.require ((st.readU32 (S.slots.dataPtr 0 + PvOff.magic) == MAGIC_PVAULT)) _ st = _
      rw [hStU32 0 (by omega) PvOff.magic (by
        rw [hVSz0]
        decide), hK0]
      exact require_succeeds _ _ _ (beq_iff_eq.mpr hPre.vaultMagic)
    rw [bind_ok hCheckV]
    have hPercEq : pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 10))
        (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.percProg) st = .ok true st :=
      (pubkeyEq_ok_iff ..).mpr ⟨by
        rw [hKeyAt 10 (by omega), hStPk' 0 (by omega) PvOff.percProg (hVFit _ (by decide)), hK10, hK0]
        exact (decide_eq_true hPre.vaultPerc.symm).symm, rfl⟩
    have hDexEq : pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 4))
        (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.dex) st = .ok true st :=
      (pubkeyEq_ok_iff ..).mpr ⟨by
        rw [hKeyAt 4 (by omega), hStPk' 0 (by omega) PvOff.dex (hVFit _ (by decide)), hK4, hK0]
        exact (decide_eq_true hPre.vaultDex.symm).symm, rfl⟩
    have hTokOk : checkSplTokenProg (S.slots.slotPtr 9) st = .ok () st := by
      unfold checkSplTokenProg LeanSVM.Token2022.checkTokenOr2022ProgWithErr
      have hK9Eq : readPubkey st (AccountView.keyPtr (S.slots.slotPtr 9)) = splTokenProgId :=
        (hKeyAt 9 (by omega)).trans hK9
      have hS1 := (LeanSVM.Verify.Token2022Specs.keyIsSplToken_spec (AccountView.keyPtr (S.slots.slotPtr 9))
        true st st).mpr ⟨rfl, (decide_eq_true hK9Eq).symm⟩
      have hS2 := (LeanSVM.Verify.Token2022Specs.keyIsToken2022_spec (AccountView.keyPtr (S.slots.slotPtr 9))
        (decide (readPubkey st (AccountView.keyPtr (S.slots.slotPtr 9)) = splToken2022ProgId)) st st).mpr ⟨rfl, rfl⟩
      refine (bind_ok hS1).trans ((bind_ok hS2).trans (require_succeeds _ _ _ rfl))
    rw [bind_ok hPercEq, bind_ok (require_succeeds _ _ _ rfl),
      bind_ok hDexEq, bind_ok (require_succeeds _ _ _ rfl), bind_ok hTokOk]
    have hRecOwn : pubkeyEq (AccountView.ownerPtr (S.slots.slotPtr 1)) S.slots.progIdPtr st = .ok true st :=
      (pubkeyEq_ok_iff ..).mpr ⟨by
        rw [hOwnAt 1 (by omega), hK1, hPre.recOwner, hProgId]
        exact (decide_eq_true rfl).symm, rfl⟩
    have hRecV : pubkeyEq (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.vault)
        (AccountView.keyPtr (S.slots.slotPtr 0)) st = .ok true st :=
      (pubkeyEq_ok_iff ..).mpr ⟨by
        rw [hStPk' 1 (by omega) PvRecOff.vault (hRFit _ (by decide)), hKeyAt 0 (by omega), hK1, hK0]
        exact (decide_eq_true hPre.recVault).symm, rfl⟩
    have hRecO : pubkeyEq (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.owner)
        (AccountView.keyPtr (S.slots.slotPtr 2)) st = .ok true st :=
      (pubkeyEq_ok_iff ..).mpr ⟨by
        rw [hStPk' 1 (by omega) PvRecOff.owner (hRFit _ (by decide)), hKeyAt 2 (by omega), hK1, hK2]
        exact (decide_eq_true hPre.recHolder).symm, rfl⟩
    rw [bind_ok hRecOwn, bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (rfl : AccountView.dataLen _ st = _),
      bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr (hLenAt 1 (by omega) _ hRSz1))),
      bind_ok (rfl : loadU32 _ PvRecOff.magic st = _),
      bind_ok (require_succeeds _ _ _ (by
        change (st.readU32 (S.slots.dataPtr 1 + PvRecOff.magic) == MAGIC_PVREC) = true
        rw [hStU32 1 (by omega) PvRecOff.magic (by
          rw [hRSz1]
          decide), hK1]
        exact beq_iff_eq.mpr hPre.recMagic)),
      bind_ok hRecV, bind_ok (require_succeeds _ _ _ rfl),
      bind_ok hRecO, bind_ok (require_succeeds _ _ _ rfl)]
    have hDstOwnOk : checkSplTokenOwnerPtr (AccountView.ownerPtr (S.slots.slotPtr 3)) st = .ok () st := by
      unfold checkSplTokenOwnerPtr
      have hO3 : readPubkey st (AccountView.ownerPtr (S.slots.slotPtr 3)) = splTokenProgId :=
        (hOwnAt 3 (by omega)).trans (by
          rw [hK3]
          exact hDstOwn)
      have hS1 := (LeanSVM.Verify.Token2022Specs.keyIsSplToken_spec (AccountView.ownerPtr (S.slots.slotPtr 3))
        true st st).mpr ⟨rfl, (decide_eq_true hO3).symm⟩
      have hS2 := (LeanSVM.Verify.Token2022Specs.keyIsToken2022_spec (AccountView.ownerPtr (S.slots.slotPtr 3))
        (decide (readPubkey st (AccountView.ownerPtr (S.slots.slotPtr 3)) = splToken2022ProgId)) st st).mpr ⟨rfl, rfl⟩
      refine (bind_ok hS1).trans ((bind_ok hS2).trans (require_succeeds _ _ _ rfl))
    have hDstSzGe : decide (st.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) ≥ 165) = true := by
      apply decide_eq_true
      apply UInt64.le_iff_toNat_le.mpr
      have hSz3 : (st.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset)).toNat =
          (c.acctOrEmpty (wm[3]'(by omega)).key).data.size := (hImg 3 (by omega)).2.size
      rw [hSz3, hK3]
      exact hDstSz
    have hDstStateEq : st.readU8 (AccountView.dataPtr (S.slots.slotPtr 3) + 108) = 1 :=
      ((hImg 3 (by omega)).2.bytes 108 (by
        change 108 < (c.acctOrEmpty destTok).data.size
        omega)).symm.trans hDstState
    have hDstOwnPin : pubkeyEq (AccountView.dataPtr (S.slots.slotPtr 3) + 32)
        (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.owner) st = .ok true st :=
      (pubkeyEq_ok_iff ..).mpr ⟨by
        rw [hStPk' 3 (by omega) 32 (by
          rw [hK3]
          change 32 + 32 ≤ _
          omega), hStPk' 1 (by omega) PvRecOff.owner (hRFit _ (by decide)), hK3, hK1]
        exact (decide_eq_true (hDstHolder.trans hPre.recHolder.symm)).symm, rfl⟩
    have hDstMintPin : pubkeyEq (AccountView.dataPtr (S.slots.slotPtr 3))
        (AccountView.dataPtr (S.slots.slotPtr 4) + DexOff.quoteMint) st = .ok true st :=
      (pubkeyEq_ok_iff ..).mpr ⟨by
        have h30 : AccountView.dataPtr (S.slots.slotPtr 3) = AccountView.dataPtr (S.slots.slotPtr 3) + 0 :=
          (u64_add_0 _).symm
        rw [h30, hStPk' 3 (by omega) 0 (by
          rw [hK3]
          change 0 + 32 ≤ _
          omega), hStPk' 4 (by omega) DexOff.quoteMint (by
          rw [hDSz4]
          decide), hK3, hK4]
        exact (decide_eq_true hDstMint).symm, rfl⟩
    rw [bind_ok hDstOwnOk, bind_ok (rfl : AccountView.dataLen _ st = _),
      bind_ok (require_succeeds _ _ _ hDstSzGe),
      bind_ok (rfl : loadU8 _ 108 st = _),
      bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hDstStateEq)),
      bind_ok hDstOwnPin, bind_ok (require_succeeds _ _ _ rfl),
      bind_ok (rfl : AccountView.dataLen _ st = _),
      bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr (hLenAt 4 (by omega) _ hDSz4))),
      bind_ok hDstMintPin, bind_ok (require_succeeds _ _ _ rfl)]
    have hS1U (j : Nat) (hj : j < 11 + m) (off : UInt64)
        (ho : off.toNat + 8 ≤ (c.acctOrEmpty (wm[j]'(by omega)).key).data.size) :
        s1.readU64 (AccountView.dataPtr (S.slots.slotPtr j) + off) =
          byteArrayReadU64 (c.acctOrEmpty (wm[j]'(by omega)).key).data off.toNat := hS1U64 j hj off ho
    have hAddLk : checkedAdd64 (byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.lastDepositSlot.toNat)
        (byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.lockupSlots.toNat) s1 =
        .ok (r0.lastDepositSlot + readVaultLockup (c.acctOrEmpty vault).data) s1 :=
      checkedAdd64_succeeds _ _ s1 hPre.lockupFit
    have hLockDoneB : decide (c.slot ≥ r0.lastDepositSlot + readVaultLockup (c.acctOrEmpty vault).data) = true :=
      decide_eq_true hPre.lockupDone
    rw [bind_ok (show PercolatorVault.getClockSlot st = .ok c.slot s1 from hClk),
      bind_ok (rfl : loadU64 _ PvRecOff.lastDepositSlot s1 = _),
      bind_ok (rfl : loadU64 _ PvOff.lockupSlots s1 = _),
      hS1U 1 (by omega) PvRecOff.lastDepositSlot (by
        rw [hRSz1]
        decide),
      hS1U 0 (by omega) PvOff.lockupSlots (by
        rw [hVSz0]
        decide),
      hK1, hK0,
      bind_ok hAddLk,
      bind_ok (require_succeeds _ _ _ hLockDoneB),
      bind_ok (rfl : AccountView.dataLen _ s1 = _)]
    have hPflLen1 : s1.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size := by
      have hB5 := hBnd 5 (by omega)
      have hE5 := hEnd 5 (by omega)
      have hOff : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      exact (readU64_eq_of_mem_agree (by omega) fun z hz => hAgree1 z (by
        have hB51 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 5).toNat := hB5.1.1
        have := hz.1
        omega)).trans (hLenAt 5 (by omega) _ hPSz5)
    rw [bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hPflLen1)),
      bind_ok (rfl : loadU64 _ PflOff.totalIm s1 = _),
      hS1U 5 (by omega) PflOff.totalIm (by
        rw [hPSz5]
        decide), hK5,
      bind_ok (rfl : loadU64 _ PvRecOff.lastDepositSlot s1 = _),
      hS1U 1 (by omega) PvRecOff.lastDepositSlot (by
        rw [hRSz1]
        decide), hK1]
    have hSameSl : ((byteArrayReadU64 (c.acctOrEmpty pfl).data PflOff.totalIm.toNat == 0) ||
        decide (c.slot > byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.lastDepositSlot.toNat)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact hPre.sameSlotOk
    have hBurnPosB : decide (byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.pendingWithdrawShares.toNat > 0) =
        true := decide_eq_true hPre.burnPos
    have hUnlockB : decide (c.slot ≥ byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.withdrawUnlockSlot.toNat) =
        true := decide_eq_true hUnlock
    have hSubPend : (checkedSub64 (byteArrayReadU64 (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat)
        (byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.pendingWithdrawShares.toNat)) s1 = .ok newPend s1 :=
      checkedSub64_succeeds _ _ _ s1 (UInt64.le_iff_toNat_le.mp hPendCover)
    rw [bind_ok (require_succeeds _ _ _ hSameSl),
      bind_ok (rfl : loadU64 _ PvRecOff.pendingWithdrawShares s1 = _),
      hS1U 1 (by omega) PvRecOff.pendingWithdrawShares (by
        rw [hRSz1]
        decide), hK1,
      bind_ok (require_succeeds _ _ _ hBurnPosB),
      bind_ok (rfl : loadU64 _ PvRecOff.withdrawUnlockSlot s1 = _),
      hS1U 1 (by omega) PvRecOff.withdrawUnlockSlot (by
        rw [hRSz1]
        decide), hK1,
      bind_ok (require_succeeds _ _ _ hUnlockB),
      bind_ok (rfl : loadU64 _ PvOff.totalPendingShares s1 = _),
      hS1U 0 (by omega) PvOff.totalPendingShares (by
        rw [hVSz0]
        decide), hK0,
      bind_ok hSubPend,
      bind_ok (rfl : storeU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.totalPendingShares
        newPend s1 = .ok () sPend)]
    have hReqSh0 : (decide (burn ≤ r0.shares) && decide (r0.shares ≤ v0.totalShares) &&
        decide (v0.totalShares - burn ≥ DEAD_PV_SHARES)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hPre.burnLeShares, hPre.totCover⟩, hPre.deadKeep⟩
    have hRdSh : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) PvRecOff.shares wClk = .ok r0.shares wClk := by
      change SvmStep.ok (wClk.readU64 (S.slots.dataPtr 1 + PvRecOff.shares)) wClk = _
      rw [hRecRd PvRecOff.shares (by decide)]
      rfl
    have hRdTot : loadU64 (AccountView.dataPtr (S.slots.slotPtr 0)) PvOff.totalShares wClk =
        .ok v0.totalShares wClk := by
      change SvmStep.ok (wClk.readU64 (S.slots.dataPtr 0 + PvOff.totalShares)) wClk = _
      rw [hWTotSh]
    obtain ⟨nMkts, sA, hA, hRest⟩ := (bind_ok_iff ..).mp hNavSpotRun
    refine (bind_ok hA).trans ?_
    by_cases hGt : UInt64.ofNat wm.length > 11
    · rw [ite_eq_left hGt]
      have hGt' : UInt64.ofNat (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
          splTokenProgId corePid trail).length > 11 := hGt
      rw [ite_eq_left hGt'] at hRest
      obtain ⟨mktS, sB, hB, mCtx, sC, hC, _, sD, hD, _, sE, hE, _, sF, hF,
        lCnt, sG, hG, _, sH, hH, _, sI, hI, ⟨capV, navV⟩, sJ, hJ, _, sK, hK, hPure⟩ := by
        simp only [bind_ok_iff] at hRest
        exact hRest
      obtain ⟨hTup, rfl⟩ := (pure_ok_iff ..).mp hPure
      have hCapV : capV = capNat := (congrArg Prod.fst hTup).symm
      have hMktV : mktS = mktStart := (congrArg (fun p => p.2.1) hTup).symm
      have hNMktV : (if ((PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm == 0) = true
          then UInt64.ofNat wm.length - 11 else lCnt) = UInt64.ofNat m := (congrArg (fun p => p.2.2) hTup).symm
      refine (bind_ok hB).trans ((bind_ok hC).trans ((bind_ok hD).trans ((bind_ok hE).trans
        ((bind_ok hF).trans ((bind_ok hG).trans ((bind_ok hH).trans ((bind_ok hI).trans
        ((bind_ok hJ).trans ((bind_ok hK).trans ((bind_ok hRdSh).trans ((bind_ok hRdTot).trans
        ((bind_ok (require_succeeds _ _ _ hReqSh0)).trans ?_))))))))))))
      have hPreImFold : byteArrayReadU64 (c.acctOrEmpty pfl).data PflOff.totalIm.toNat =
          (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm := rfl
      have hBurnFold : byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.pendingWithdrawShares.toNat = burn := rfl
      rw [hPreImFold, hBurnFold, hCapV, hMktV, hNMktV]
      rfl
    · rw [ite_eq_right hGt]
      have hGt' : ¬ (UInt64.ofNat (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
          splTokenProgId corePid trail).length > 11) := hGt
      rw [ite_eq_right hGt'] at hRest
      obtain ⟨mktS, sB, hB, mCtx, sC, hC, _, sD, hD, _, sE, hE, _, sF, hF,
        lCnt, sG, hG, _, sH, hH, _, sI, hI, ⟨capV, navV⟩, sJ, hJ, _, sK, hK, hPure⟩ := by
        simp only [bind_ok_iff] at hRest
        exact hRest
      obtain ⟨hTup, rfl⟩ := (pure_ok_iff ..).mp hPure
      have hCapV : capV = capNat := (congrArg Prod.fst hTup).symm
      have hMktV : mktS = mktStart := (congrArg (fun p => p.2.1) hTup).symm
      have hNMktV : (if ((PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm == 0) = true
          then UInt64.ofNat wm.length - 11 else lCnt) = UInt64.ofNat m := (congrArg (fun p => p.2.2) hTup).symm
      refine (bind_ok hB).trans ((bind_ok hC).trans ((bind_ok hD).trans ((bind_ok hE).trans
        ((bind_ok hF).trans ((bind_ok hG).trans ((bind_ok hH).trans ((bind_ok hI).trans
        ((bind_ok hJ).trans ((bind_ok hK).trans ((bind_ok hRdSh).trans ((bind_ok hRdTot).trans
        ((bind_ok (require_succeeds _ _ _ hReqSh0)).trans ?_))))))))))))
      have hPreImFold : byteArrayReadU64 (c.acctOrEmpty pfl).data PflOff.totalIm.toNat =
          (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm := rfl
      have hBurnFold : byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.pendingWithdrawShares.toNat = burn := rfl
      rw [hPreImFold, hBurnFold, hCapV, hMktV, hNMktV]
      rfl
  let active := if r0.shares ≥ burn then r0.shares - burn else 0
  let dt := if c.slot > r0.lastAccrualSlot then c.slot - r0.lastAccrualSlot else 0
  let newCum := PercolatorVault.satAdd64 r0.cumShareSlots (PercolatorVault.satMul64 active dt)
  let sAcc := (wClk.writeU64 (S.slots.dataPtr 1 + PvRecOff.cumShareSlots) newCum).writeU64
    (S.slots.dataPtr 1 + PvRecOff.lastAccrualSlot) c.slot
  let sTot := sAcc.writeU64 (S.slots.dataPtr 0 + PvOff.totalShares) (v0.totalShares - burn)
  have hAccRun : accruePvReceipt (S.slots.dataPtr 1) c.slot wClk = .ok () sAcc := by
    unfold accruePvReceipt
    refine (bind_ok (rfl : loadU64 _ PvRecOff.shares wClk = _)).trans ?_
    rw [hRecRd PvRecOff.shares (by decide)]
    refine (bind_ok (rfl : loadU64 _ PvRecOff.pendingWithdrawShares wClk = _)).trans ?_
    rw [hRecRd PvRecOff.pendingWithdrawShares (by decide)]
    refine (bind_ok (rfl : loadU64 _ PvRecOff.lastAccrualSlot wClk = _)).trans ?_
    rw [hRecRd PvRecOff.lastAccrualSlot (by decide)]
    refine (bind_ok (rfl : loadU64 _ PvRecOff.cumShareSlots wClk = _)).trans ?_
    rw [hRecRd PvRecOff.cumShareSlots (by decide)]
    rfl
  have hDispatchToApply : PercolatorVault.dispatch ACC_MEM_LO st =
      (do
        pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) (r0.shares - burn) burn
        if pay > 0 then
          let accs7 ← stackAlloc 56
          storeU64 accs7 0  (S.slots.slotPtr 4)
          storeU64 accs7 8  (S.slots.slotPtr 5)
          storeU64 accs7 16 (S.slots.slotPtr 6)
          storeU64 accs7 24 (S.slots.slotPtr 3)
          storeU64 accs7 32 (S.slots.slotPtr 7)
          storeU64 accs7 40 (S.slots.slotPtr 8)
          storeU64 accs7 48 (S.slots.slotPtr 9)
          let bump ← loadU8 (S.slots.dataPtr 0) PvOff.pdaBump
          cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral pay
            (AccountView.keyPtr (S.slots.slotPtr 0)) bump 1 mktStart (UInt64.ofNat m)
        pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) pay) sTot := by
    rw [hRoute, hPrefixToAccrue]
    have hAfterLive : afterLive liveVal wClk =
        (do
          pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) (r0.shares - burn) burn
          if pay > 0 then
            let accs7 ← stackAlloc 56
            storeU64 accs7 0  (S.slots.slotPtr 4)
            storeU64 accs7 8  (S.slots.slotPtr 5)
            storeU64 accs7 16 (S.slots.slotPtr 6)
            storeU64 accs7 24 (S.slots.slotPtr 3)
            storeU64 accs7 32 (S.slots.slotPtr 7)
            storeU64 accs7 40 (S.slots.slotPtr 8)
            storeU64 accs7 48 (S.slots.slotPtr 9)
            let bump ← loadU8 (S.slots.dataPtr 0) PvOff.pdaBump
            cpiVaultTransfer7 (S.slots.slotPtr 10) accs7 IxOp.withdrawCollateral pay
              (AccountView.keyPtr (S.slots.slotPtr 0)) bump 1 mktStart (UInt64.ofNat m)
          pvRequireExitGate (AccountView.dataPtr (S.slots.slotPtr 5)) pay) sTot := by
      dsimp only [afterLive]
      refine (bind_ok hCapLimitRun).trans ?_
      refine (bind_ok hAccRun).trans ?_
      exact bind_ok (rfl : storeU64 _ PvOff.totalShares (v0.totalShares - burn) sAcc = .ok () sTot)
    by_cases hC0 : capNat = 0
    · simp only [hC0, beq_self_eq_true, ↓reduceIte]
      have hLv0 : liveVal = 0 := by
        unfold liveVal auditProRata
        rw [hC0, beq_false_of_ne hTotNz]
        simp
      rw [hLv0] at hAfterLive
      exact (bind_ok (rfl : (Pure.pure (0 : UInt64) : SolanaM UInt64) wClk = .ok 0 wClk)).trans hAfterLive
    · rw [ite_eq_right (by
        rw [beq_false_of_ne hC0]
        decide)]
      have hLv : liveVal = UInt64.ofNat (burn.toNat * capNat.toNat / v0.totalShares.toNat) := by
        unfold liveVal auditProRata
        rw [beq_false_of_ne hTotNz]
        rfl
      have hMd : Math.mulDiv64 burn capNat v0.totalShares wClk = .ok liveVal wClk := by
        rw [hLv, Math.mulDiv64_eval, ite_eq_left ⟨hTotNz, hPre.liveFit⟩]
      exact (bind_ok hMd).trans hAfterLive
  have hDisj01 := slot_disj_of_nonDup S (a := 0) (b := 1) (by omega) (by omega) (by decide)
    (hNdSpec 0 (by omega)) (hNdSpec 1 (by omega))
  let w0 : SvmState := { wClk with
    mem := fun x =>
      if (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat ≤ x.toNat ∧
          x.toNat < (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8 then S.slots.sPre.mem x
      else wClk.mem x }
  have hE0V : (S.slots.slotPtr 0).toNat + 88 + PvOff.size.toNat < 2 ^ 64 := by
    have h := hEnd 0 (by omega)
    rw [hK0, hPre.vaultSize] at h
    exact h
  have hE1R : (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat < 2 ^ 64 := by
    have h := hEnd 1 (by omega)
    rw [hK1, hPre.recSize] at h
    exact h
  have hD0 := hDPtr 0 (by omega)
  have hD1 := hDPtr 1 (by omega)
  have hOffP : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat =
      (S.slots.dataPtr 0).toNat + PvOff.totalPendingShares.toNat := u64_add_toNat_noWrap (by omega)
  have hLimP : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 := by omega
  have hMemW0 : MemStackOr S.slots.sPre w0 (fun _ => False) := by
    intro x hx
    have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hLt => hx (Or.inl hLt)
    dsimp only [w0]
    by_cases hIn : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8
    · rw [ite_eq_left hIn]
    · rw [ite_eq_right hIn]
      have hWSP : wClk.mem x = SP.slots.sPre.mem x := hMemW x fun bad => by
        rcases bad with hLo | hF
        · exact Nat.not_lt_of_ge hGe hLo
        · exact hF
      rw [hWSP, pendChain_sPre_mem S hLenM hSetup.keys newPend hPre.vaultSize x,
        mem_writeU64_outside_span _ _ _ _ hLimP hIn]
  have hWClkMem (x : Ptr) :
      wClk.mem x = (w0.writeU64 (S.slots.dataPtr 0 + PvOff.totalPendingShares) newPend).mem x := by
    by_cases hIn : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8
    · rw [mem_writeU64_in_span _ _ _ x hLimP hIn]
      have hB0 := hBnd 0 (by omega)
      have hB01 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 0).toNat := hB0.1.1
      have hGe : STACK_MEM_HI.toNat ≤ x.toNat := by
        have := hIn.1
        omega
      have hWSP : wClk.mem x = SP.slots.sPre.mem x := hMemW x fun bad => by
        rcases bad with hLo | hF
        · exact Nat.not_lt_of_ge hGe hLo
        · exact hF
      rw [hWSP, pendChain_sPre_mem S hLenM hSetup.keys newPend hPre.vaultSize x,
        mem_writeU64_in_span _ _ _ x hLimP hIn]
    · rw [mem_writeU64_outside_span _ _ _ _ hLimP hIn]
      dsimp only [w0]
      rw [ite_eq_right hIn]
  have hTotFit : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat := by decide
  have hCumFit : PvRecOff.cumShareSlots.toNat + 8 ≤ PvRecOff.size.toNat := by decide
  have hLastFit : PvRecOff.lastAccrualSlot.toNat + 8 ≤ PvRecOff.size.toNat := by decide
  have hOff0 : (S.slots.dataPtr 0 + PvOff.totalShares).toNat =
      (S.slots.dataPtr 0).toNat + PvOff.totalShares.toNat := u64_add_toNat_noWrap (by omega)
  have hOffC : (S.slots.dataPtr 1 + PvRecOff.cumShareSlots).toNat =
      (S.slots.dataPtr 1).toNat + PvRecOff.cumShareSlots.toNat := u64_add_toNat_noWrap (by omega)
  have hOffL : (S.slots.dataPtr 1 + PvRecOff.lastAccrualSlot).toNat =
      (S.slots.dataPtr 1).toNat + PvRecOff.lastAccrualSlot.toNat := u64_add_toNat_noWrap (by omega)
  have hLim0 : (S.slots.dataPtr 0 + PvOff.totalShares).toNat + 8 ≤ 2 ^ 64 := by omega
  have hLimC : (S.slots.dataPtr 1 + PvRecOff.cumShareSlots).toNat + 8 ≤ 2 ^ 64 := by omega
  have hLimL : (S.slots.dataPtr 1 + PvRecOff.lastAccrualSlot).toNat + 8 ≤ 2 ^ 64 := by omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hMemStTot : MemStackOr st sTot (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) := by
    intro x hx
    dsimp only [sTot, sAcc]
    rw [mem_writeU64_outside_span _ _ _ _ hLim0 (fun h => hx (Or.inr (Or.inl ⟨by
        change (S.slots.dataPtr 0).toNat ≤ x.toNat
        have := h.1
        omega, by
        change x.toNat < (S.slots.dataPtr 0).toNat + PvOff.size.toNat
        have := h.2
        omega⟩))),
      mem_writeU64_outside_span _ _ _ _ hLimL (fun h => hx (Or.inr (Or.inr ⟨by
        change (S.slots.dataPtr 1).toNat ≤ x.toNat
        have := h.1
        omega, by
        change x.toNat < (S.slots.dataPtr 1).toNat + PvRecOff.size.toNat
        have := h.2
        omega⟩))),
      mem_writeU64_outside_span _ _ _ _ hLimC (fun h => hx (Or.inr (Or.inr ⟨by
        change (S.slots.dataPtr 1).toNat ≤ x.toNat
        have := h.1
        omega, by
        change x.toNat < (S.slots.dataPtr 1).toNat + PvRecOff.size.toNat
        have := h.2
        omega⟩)))]
    exact hMemStW x hx
  have hSTotMem (x : Ptr) :
      sTot.mem x =
        ((((w0.writeU64 (S.slots.dataPtr 0 + PvOff.totalPendingShares) newPend).writeU64
          (S.slots.dataPtr 0 + PvOff.totalShares) (v0.totalShares - burn)).writeU64
          (S.slots.dataPtr 1 + PvRecOff.cumShareSlots) newCum).writeU64
          (S.slots.dataPtr 1 + PvRecOff.lastAccrualSlot) c.slot).mem x := by
    have hDisj0R (off1 : UInt64) (h1 : off1.toNat + 8 ≤ PvRecOff.size.toNat)
        (hIn0 : inSpan (S.slots.dataPtr 0 + PvOff.totalShares) 8 x)
        (hIn1 : inSpan (S.slots.dataPtr 1 + off1) 8 x) : False := by
      have hA1 : (S.slots.dataPtr 1 + off1).toNat = (S.slots.dataPtr 1).toNat + off1.toNat :=
        u64_add_toNat_noWrap (by omega)
      rcases hDisj01 with hL | hR
      · change (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty vault).data.size ≤ (S.slots.slotPtr 1).toNat at hL
        rw [hPre.vaultSize] at hL
        have := hIn0.2
        have := hIn1.1
        omega
      · change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty receipt).data.size ≤ (S.slots.slotPtr 0).toNat at hR
        rw [hPre.recSize] at hR
        have := hIn0.1
        have := hIn1.2
        omega
    by_cases hIn0 : inSpan (S.slots.dataPtr 0 + PvOff.totalShares) 8 x
    · have hOutL : ¬ inSpan (S.slots.dataPtr 1 + PvRecOff.lastAccrualSlot) 8 x :=
        fun h => hDisj0R PvRecOff.lastAccrualSlot (by decide) hIn0 h
      have hOutC : ¬ inSpan (S.slots.dataPtr 1 + PvRecOff.cumShareSlots) 8 x :=
        fun h => hDisj0R PvRecOff.cumShareSlots (by decide) hIn0 h
      dsimp only [sTot]
      rw [mem_writeU64_in_span _ _ _ x hLim0 hIn0,
        mem_writeU64_outside_span _ _ _ _ hLimL hOutL,
        mem_writeU64_outside_span _ _ _ _ hLimC hOutC,
        mem_writeU64_in_span _ _ _ x hLim0 hIn0]
    · dsimp only [sTot, sAcc]
      rw [mem_writeU64_outside_span _ _ _ _ hLim0 hIn0]
      by_cases hInL : inSpan (S.slots.dataPtr 1 + PvRecOff.lastAccrualSlot) 8 x
      · rw [mem_writeU64_in_span _ _ _ x hLimL hInL, mem_writeU64_in_span _ _ _ x hLimL hInL]
      · rw [mem_writeU64_outside_span _ _ _ _ hLimL hInL, mem_writeU64_outside_span _ _ _ _ hLimL hInL]
        by_cases hInC : inSpan (S.slots.dataPtr 1 + PvRecOff.cumShareSlots) 8 x
        · rw [mem_writeU64_in_span _ _ _ x hLimC hInC, mem_writeU64_in_span _ _ _ x hLimC hInC]
        · rw [mem_writeU64_outside_span _ _ _ _ hLimC hInC, mem_writeU64_outside_span _ _ _ _ hLimC hInC,
            mem_writeU64_outside_span _ _ _ _ hLim0 hIn0]
          exact hWClkMem x
  have hSTotRec (off : UInt64) (ho : off.toNat + 8 ≤ PvRecOff.size.toNat)
      (hNeC : off.toNat + 8 ≤ PvRecOff.cumShareSlots.toNat ∨ PvRecOff.cumShareSlots.toNat + 8 ≤ off.toNat)
      (hNeL : off.toNat + 8 ≤ PvRecOff.lastAccrualSlot.toNat ∨ PvRecOff.lastAccrualSlot.toNat + 8 ≤ off.toNat) :
      sTot.readU64 (S.slots.dataPtr 1 + off) = byteArrayReadU64 (c.acctOrEmpty receipt).data off.toNat := by
    have hAdd : (S.slots.dataPtr 1 + off).toNat = (S.slots.dataPtr 1).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun z hz => ?_).trans
      (hWReadSlot 1 (by omega) (by decide) off (by
        rw [hK1, hPre.recSize]
        exact ho))
    dsimp only [sTot, sAcc]
    rw [mem_writeU64_outside_span _ _ _ _ hLim0 (fun h => by
        rcases hDisj01 with hL | hR
        · change (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty vault).data.size ≤ (S.slots.slotPtr 1).toNat at hL
          rw [hPre.vaultSize] at hL
          have := h.2
          have := hz.1
          omega
        · change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty receipt).data.size ≤ (S.slots.slotPtr 0).toNat at hR
          rw [hPre.recSize] at hR
          have := h.1
          have := hz.2
          omega),
      mem_writeU64_outside_span _ _ _ _ hLimL (fun h => by
        have := h.1
        have := h.2
        have := hz.1
        have := hz.2
        omega),
      mem_writeU64_outside_span _ _ _ _ hLimC (fun h => by
        have := h.1
        have := h.2
        have := hz.1
        have := hz.2
        omega)]
  exact ⟨wClk, w0, sTot, ⟨hRoomW, hWAlloc, hWSl, hWCfg, hMemW0, hWClkMem, rfl, hWAlloc, hWSl,
    hWCfg, hMemStTot, hSTotMem, hSTotRec, hDispatchToApply⟩⟩

/-- Execute `pvApplyWithdrawReceipt` on the partial-burn branch (`burn ≠ r0.shares`) from `sTot`,
    producing an opaque post-receipt-update state `tMid` with `Contract.Encodes`, `StackRoom`,
    `CfgEq`, and `MemStackOr` (isolated so `op9_partial_burn` never unfolds `mid`'s 6 `writeU64`s). -/
theorem op9_partial_mid
    {c : Chain} {pid corePid vault receipt owner destTok dex pfl auth mint dexVault : Pubkey}
    {trail : List Pubkey} {m : Nat}
    (hLenM : 11 + m ≤ (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail).length)
    (hPre : AuditVaultExitPre c pid corePid vault receipt owner dex pfl
      (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares)
    (S : Prefix (11 + m) c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) [] settleMaturedIx pid)
    (wClk w0 sTot : SvmState)
    (hP : Op9PreApply (pid := pid) (corePid := corePid) (vault := vault) (receipt := receipt)
      (owner := owner) (destTok := destTok) (dex := dex) (pfl := pfl) (auth := auth) (mint := mint)
      (dexVault := dexVault) (trail := trail)
      (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
        splTokenProgId corePid trail) hLenM S wClk w0 sTot)
    (hFull : (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares ≠
      (readReceipt (c.acctOrEmpty receipt).data).shares) :
    let wm := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail
    let v0 := readVault (c.acctOrEmpty vault).data
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    let burn := r0.pendingWithdrawShares
    let remSh := r0.shares - burn
    let aPart := settlePartialLocal vault receipt v0 r0 c.slot burn
    let runtime := coreSplCpiHandler corePid pid
    let linked := [pubkeyToBytes corePid]
    let st := swapCpi runtime linked S.slots.sPre
    ∃ tMid : SvmState,
      pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) remSh burn sTot = .ok () tMid ∧
      Contract.Encodes c ⟨pid, wm, []⟩ (aPart.apply c.acctOrEmpty) tMid ∧
      StackRoom tMid 1265 ∧
      tMid.txDataAllocated = 0 ∧
      tMid.slot = c.slot ∧
      CfgEq (swapCpi runtime linked (vEntry S STACK_MEM_HI)) tMid ∧
      MemStackOr st tMid (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) := by
  intro wm v0 r0 burn remSh aPart runtime linked st
  have hLen11 : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  have hNeVR : vault ≠ receipt := prefix_key_ne S hLenM (i := 0) (j := 1) (by omega) (by omega) (by decide)
  have hValidSt : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat settleMaturedIx.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := S.slots.sPre) rfl S.slots.validInput
  have hSpLen : S.slots.specs.length = wm.length := by
    simp only [TxSlotBundle.specs, txAccSpecs_length]
    rfl
  have hLenS : 11 + m ≤ S.slots.specs.length := hSpLen.symm ▸ hLenM
  have hNdSpec (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(by omega)).isDup = false :=
    S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ hj)
  have hImg (j : Nat) (hj : j < 11 + m) := AccountImage.of_input (bundleM S hLenM) (st := st) rfl ⟨j, hj⟩ rfl
  have hBnd (j : Nat) (hj : j < 11 + m) := slot_bounds hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdSpec j hj)
  have hEnd (j : Nat) (hj : j < 11 + m) :
      (S.slots.slotPtr j).toNat + 88 + (c.acctOrEmpty (wm[j]'(by omega)).key).data.size < 2 ^ 64 := by
    have h0 := (hBnd j hj).1.2
    have hL : (st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (wm[j]'(by omega)).key).data.size := (hImg j hj).2.size
    change (S.slots.slotPtr j).toNat +
      (88 + (st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat) < 2 ^ 64 at h0
    rw [hL] at h0
    omega
  have hDPtr (j : Nat) (hj : j < 11 + m) : (S.slots.dataPtr j).toNat = (S.slots.slotPtr j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by
      have := hEnd j hj
      omega)
  have hE1R : (S.slots.slotPtr 1).toNat + 88 + PvRecOff.size.toNat < 2 ^ 64 := by
    have h := hEnd 1 (by omega)
    change (S.slots.slotPtr 1).toNat + 88 + (c.acctOrEmpty receipt).data.size < 2 ^ 64 at h
    rw [hPre.recSize] at h
    exact h
  have hD1 := hDPtr 1 (by omega)
  have hRemNz : remSh ≠ 0 := by
    intro h0
    have hFull' : burn ≠ r0.shares := hFull
    have hLe : burn ≤ r0.shares := hPre.burnLeShares
    have hSub : (r0.shares - burn).toNat = r0.shares.toNat - burn.toNat := UInt64.toNat_sub_of_le _ _ hLe
    have hZ : (r0.shares - burn).toNat = 0 := congrArg UInt64.toNat h0
    have hLeNat : burn.toNat ≤ r0.shares.toNat := UInt64.le_iff_toNat_le.mp hLe
    exact hFull' (UInt64.toNat_inj.mp (by omega))
  let newMin := if r0.minShares ≤ remSh then r0.minShares else remSh
  let mid := (((((sTot.writeU64 (S.slots.dataPtr 1 + PvRecOff.shares) remSh).writeU64
    (S.slots.dataPtr 1 + PvRecOff.minShares) newMin).writeU64
    (S.slots.dataPtr 1 + PvRecOff.pendingWithdrawShares) 0).writeU64
    (S.slots.dataPtr 1 + PvRecOff.withdrawRequestSlot) 0).writeU64
    (S.slots.dataPtr 1 + PvRecOff.withdrawUnlockSlot) 0).writeU64
    (S.slots.dataPtr 1 + PvRecOff.exitCapPayout) 0
  have hApplyPart : pvApplyWithdrawReceipt (S.slots.slotPtr 1) (S.slots.slotPtr 2) remSh burn sTot = .ok () mid := by
    unfold pvApplyWithdrawReceipt
    rw [beq_false_of_ne hRemNz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (bind_ok (rfl : loadU64 _ PvRecOff.minShares sTot = _)).trans ?_
    have hMinRd : sTot.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.minShares) =
        byteArrayReadU64 (c.acctOrEmpty receipt).data PvRecOff.minShares.toNat :=
      hP.sTotRec PvRecOff.minShares (by decide) (by decide) (by decide)
    rw [hMinRd]
    refine (bind_ok (rfl : storeU64 _ PvRecOff.shares remSh sTot = _)).trans ?_
    refine (bind_ok (rfl : storeU64 _ PvRecOff.minShares newMin _ = _)).trans ?_
    unfold pvCommitExitQueue
    refine (bind_ok (rfl : loadU64 _ PvRecOff.pendingWithdrawShares _ = _)).trans ?_
    have hPendRd : ((sTot.writeU64 (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.shares) remSh).writeU64
        (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.minShares) newMin).readU64
        (AccountView.dataPtr (S.slots.slotPtr 1) + PvRecOff.pendingWithdrawShares) = burn := by
      have hF1 : PvRecOff.shares.toNat + 8 ≤ PvRecOff.size.toNat := by decide
      have hF2 : PvRecOff.minShares.toNat + 8 ≤ PvRecOff.size.toNat := by decide
      have hF3 : PvRecOff.pendingWithdrawShares.toNat + 8 ≤ PvRecOff.size.toNat := by decide
      have hA1 : (S.slots.dataPtr 1 + PvRecOff.shares).toNat = (S.slots.dataPtr 1).toNat + PvRecOff.shares.toNat :=
        u64_add_toNat_noWrap (by omega)
      have hA2 : (S.slots.dataPtr 1 + PvRecOff.minShares).toNat =
          (S.slots.dataPtr 1).toNat + PvRecOff.minShares.toNat :=
        u64_add_toNat_noWrap (by omega)
      have hA3 : (S.slots.dataPtr 1 + PvRecOff.pendingWithdrawShares).toNat =
          (S.slots.dataPtr 1).toNat + PvRecOff.pendingWithdrawShares.toNat := u64_add_toNat_noWrap (by omega)
      have hW6 := readU64_writeU64_disjoint_span
        (sTot.writeU64 (S.slots.dataPtr 1 + PvRecOff.shares) remSh)
        (S.slots.dataPtr 1 + PvRecOff.minShares) (S.slots.dataPtr 1 + PvRecOff.pendingWithdrawShares) newMin
        (by omega) (by omega) (Or.inr (by
          have : PvRecOff.minShares.toNat = 128 := rfl
          have : PvRecOff.pendingWithdrawShares.toNat = 88 := rfl
          have : (8 : UInt64).toNat = 8 := rfl
          omega))
      have hW7 := readU64_writeU64_disjoint_span sTot
        (S.slots.dataPtr 1 + PvRecOff.shares) (S.slots.dataPtr 1 + PvRecOff.pendingWithdrawShares) remSh
        (by omega) (by omega) (Or.inl (by
          have : PvRecOff.shares.toNat = 72 := rfl
          have : PvRecOff.pendingWithdrawShares.toNat = 88 := rfl
          have : (8 : UInt64).toNat = 8 := rfl
          omega))
      exact (hW6.trans hW7).trans (hP.sTotRec PvRecOff.pendingWithdrawShares (by decide) (by decide) (by decide))
    rw [hPendRd, ite_eq_left hPre.burnPos, ite_eq_left (UInt64.le_refl burn)]
    rfl
  have hMidEnc : Contract.Encodes c ⟨pid, wm, []⟩ (aPart.apply c.acctOrEmpty) mid := by
    have hDone : mid.mem =
        (Contract.writeWords (S.slots.dataPtr 1)
          (Contract.writeWords (S.slots.dataPtr 0) w0 (settleVaultWords v0 burn))
          (settlePartialRecWords r0 c.slot burn)).mem := by
      funext x
      have hW6 (u v : SvmState) (h : u.mem x = v.mem x) (off : UInt64) (ho : off.toNat + 8 ≤ PvRecOff.size.toNat)
          (val : UInt64) :
          (u.writeU64 (S.slots.dataPtr 1 + off) val).mem x =
            (v.writeU64 (S.slots.dataPtr 1 + off) val).mem x := by
        have hA : (S.slots.dataPtr 1 + off).toNat = (S.slots.dataPtr 1).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        by_cases hIn : inSpan (S.slots.dataPtr 1 + off) 8 x
        · rw [mem_writeU64_in_span _ _ _ x (by omega) hIn, mem_writeU64_in_span _ _ _ x (by omega) hIn]
        · rw [mem_writeU64_outside_span _ _ _ _ (by omega) hIn,
            mem_writeU64_outside_span _ _ _ _ (by omega) hIn, h]
      dsimp only [mid, settlePartialRecWords, settleVaultWords, Contract.writeWords]
      refine hW6 _ _ (hW6 _ _ (hW6 _ _ (hW6 _ _ (hW6 _ _ (hW6 _ _ (hP.sTotMem x)
        PvRecOff.shares (by decide) _) PvRecOff.minShares (by decide) _)
        PvRecOff.pendingWithdrawShares (by decide) _) PvRecOff.withdrawRequestSlot (by decide) _)
        PvRecOff.withdrawUnlockSlot (by decide) _) PvRecOff.exitCapPayout (by decide) _
    have h0Lt : 0 < wm.length := by omega
    have h1Lt : 1 < wm.length := by omega
    have hNd0 : S.slots.nonDup ⟨0, h0Lt⟩ = true := S.full ⟨0, h0Lt⟩ (show 0 < 11 + m by omega)
    have hNd1 : S.slots.nonDup ⟨1, h1Lt⟩ = true := S.full ⟨1, h1Lt⟩ (show 1 < 11 + m by omega)
    exact Query.Update2.encode_words2 (s := ⟨pid, wm, []⟩) (b := S.slots) (i := ⟨0, h0Lt⟩) (j := ⟨1, h1Lt⟩)
      hNd0 hNd1 hNeVR (hPre.vaultSize.symm ▸ settle_vault_words_fits v0 burn)
      (hPre.recSize.symm ▸ settle_partial_words_fits r0 c.slot burn) hP.memW0 hDone
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hMidFrame : MemStackOr st mid (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) := by
    intro x hx
    have hOutR (off : UInt64) (ho : off.toNat + 8 ≤ PvRecOff.size.toNat) (u : SvmState) (v : UInt64) :
        (u.writeU64 (S.slots.dataPtr 1 + off) v).mem x = u.mem x := by
      have hA : (S.slots.dataPtr 1 + off).toNat = (S.slots.dataPtr 1).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact mem_writeU64_outside_span _ _ _ _ (by omega) fun h =>
        hx (Or.inr (Or.inr ⟨by
          change (S.slots.dataPtr 1).toNat ≤ x.toNat
          have := h.1
          omega, by
          change x.toNat < (S.slots.dataPtr 1).toNat + PvRecOff.size.toNat
          have := h.2
          omega⟩))
    dsimp only [mid]
    rw [hOutR _ (by decide), hOutR _ (by decide), hOutR _ (by decide),
      hOutR _ (by decide), hOutR _ (by decide), hOutR _ (by decide)]
    exact hP.memStTot x hx
  have hRoomMid0 : StackRoom mid 1265 := by
    have hSpM : mid.stackSp = sTot.stackSp := rfl
    rw [StackRoom, hSpM, hP.sTotSp]
    exact hP.roomW
  have hCfgMid0 : CfgEq (swapCpi runtime linked (vEntry S STACK_MEM_HI)) mid := by
    have hVE : CfgEq (swapCpi runtime linked (vEntry S STACK_MEM_HI)) (swapCpi runtime linked S.slots.sPre) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact hVE.trans (hP.sTotCfg.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact ⟨mid, hApplyPart, hMidEnc, hRoomMid0, hP.sTotAlloc, hP.sTotSlot, hCfgMid0, hMidFrame⟩

/-- Patching vault `totalPendingShares` (296) and `totalShares` (152) preserves vault size and `pdaBump` (4). -/
theorem settleVaultWords_bump (db : AccountDb) (vault : Pubkey) (v0 : VaultView) (burn : UInt64)
    (hSz : (db vault).data.size = PvOff.size.toNat) :
    ((Contract.words vault (settleVaultWords v0 burn)).apply db vault).data.size = PvOff.size.toNat ∧
      byteArrayRead ((Contract.words vault (settleVaultWords v0 burn)).apply db vault).data PvOff.pdaBump.toNat =
        byteArrayRead (db vault).data PvOff.pdaBump.toNat := by
  dsimp only [settleVaultWords, Contract.words, Contract.apply]
  rw [ite_eq_left rfl, ite_eq_left rfl]
  refine ⟨by
    rw [patch_size, patch_size, hSz], ?_⟩
  have hLt : PvOff.pdaBump.toNat < (db vault).data.size := by
    rw [hSz]
    decide
  have hLt1 : PvOff.pdaBump.toNat < (patch (db vault).data PvOff.totalPendingShares.toNat
      (u64ToLeBytes (v0.totalPendingShares - burn))).size := by
    rw [patch_size]
    exact hLt
  have hB1 : byteArrayRead (patch (db vault).data PvOff.totalPendingShares.toNat
      (u64ToLeBytes (v0.totalPendingShares - burn))) PvOff.pdaBump.toNat =
      byteArrayRead (db vault).data PvOff.pdaBump.toNat := by
    rw [patch_byte hLt, ite_eq_right (by decide)]
    unfold byteArrayRead
    rw [dite_eq_left hLt]
  rw [patch_byte hLt1, ite_eq_right (by decide)]
  have hEq1 : (patch (db vault).data PvOff.totalPendingShares.toNat
      (u64ToLeBytes (v0.totalPendingShares - burn)))[PvOff.pdaBump.toNat]'hLt1 =
      byteArrayRead (patch (db vault).data PvOff.totalPendingShares.toNat
        (u64ToLeBytes (v0.totalPendingShares - burn))) PvOff.pdaBump.toNat := by
    unfold byteArrayRead
    rw [dite_eq_left hLt1]
  exact hEq1.trans hB1

/-- Reading `totalShares` and `totalPendingShares` after applying `settleVaultWords`. -/
theorem settleVaultWords_reads (db : AccountDb) (vault : Pubkey) (v0 : VaultView) (burn : UInt64)
    (hSz : (db vault).data.size = PvOff.size.toNat) :
    byteArrayReadU64 ((Contract.words vault (settleVaultWords v0 burn)).apply db vault).data
        PvOff.totalShares.toNat = v0.totalShares - burn ∧
      byteArrayReadU64 ((Contract.words vault (settleVaultWords v0 burn)).apply db vault).data
        PvOff.totalPendingShares.toNat = v0.totalPendingShares - burn := by
  dsimp only [settleVaultWords, Contract.words, Contract.apply]
  rw [ite_eq_left rfl, ite_eq_left rfl]
  have hFitV (off : UInt64) (ho : off.toNat + 8 ≤ PvOff.size.toNat) (ba : ByteArray)
      (hB : ba.size = PvOff.size.toNat) : off.toNat + 8 ≤ ba.size := hB ▸ ho
  refine ⟨Contract.byteArrayReadU64_patch_u64 (hFitV _ (by decide) _ ((patch_size ..).trans hSz)), ?_⟩
  rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
    (hFitV _ (by decide) _ ((patch_size ..).trans hSz)) (by decide)]
  exact Contract.byteArrayReadU64_patch_u64 (hFitV _ (by decide) _ hSz)

private theorem words_apply_other_pre (k k0 : Pubkey) (fs : Contract.Words) (db : AccountDb)
    (hNe : k ≠ k0) : (Contract.words k0 fs).apply db k = db k := by
  induction fs generalizing db with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [Contract.words, Contract.apply]
    rw [ih, ite_eq_right hNe]

private theorem words_apply_eq_at (k : Pubkey) (fs : Contract.Words) (db1 db2 : AccountDb)
    (hEq : db1 k = db2 k) : (Contract.words k fs).apply db1 k = (Contract.words k fs).apply db2 k := by
  induction fs generalizing db1 db2 with
  | nil => exact hEq
  | cons hd tl ih =>
    dsimp only [Contract.words, Contract.apply]
    apply ih
    rw [ite_eq_left rfl, ite_eq_left rfl, hEq]

/-- Word-level post-state effects of `settlePartialLocal` (vault shares/pending & receipt
    shares/queue clearing). -/
theorem settlePartialLocal_effects (c : Chain) (vault receipt : Pubkey)
    (v0 : VaultView) (r0 : ReceiptView) (slot burn : UInt64)
    (hNeVR : vault ≠ receipt)
    (hVSz : (c.acctOrEmpty vault).data.size = PvOff.size.toNat)
    (hRSz : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat) :
    let aPart := settlePartialLocal vault receipt v0 r0 slot burn
    (∀ k, k ≠ vault → k ≠ receipt → aPart.apply c.acctOrEmpty k = c.acctOrEmpty k) ∧
    (∀ k, (aPart.apply c.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports) ∧
    aPart.apply c.acctOrEmpty vault =
      (Contract.words vault (settleVaultWords v0 burn)).apply c.acctOrEmpty vault ∧
    byteArrayReadU64 (aPart.apply c.acctOrEmpty vault).data PvOff.totalShares.toNat =
      v0.totalShares - burn ∧
    byteArrayReadU64 (aPart.apply c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat =
      v0.totalPendingShares - burn ∧
    byteArrayReadU64 (aPart.apply c.acctOrEmpty receipt).data PvRecOff.shares.toNat =
      r0.shares - burn ∧
    byteArrayReadU64 (aPart.apply c.acctOrEmpty receipt).data
      PvRecOff.pendingWithdrawShares.toNat = 0 ∧
    byteArrayReadU64 (aPart.apply c.acctOrEmpty receipt).data
      PvRecOff.withdrawRequestSlot.toNat = 0 ∧
    byteArrayReadU64 (aPart.apply c.acctOrEmpty receipt).data
      PvRecOff.withdrawUnlockSlot.toNat = 0 ∧
    byteArrayReadU64 (aPart.apply c.acctOrEmpty receipt).data
      PvRecOff.exitCapPayout.toNat = 0 := by
  intro aPart
  have hOther (k : Pubkey) (hV : k ≠ vault) (hR : k ≠ receipt) :
      aPart.apply c.acctOrEmpty k = c.acctOrEmpty k := by
    dsimp only [aPart, settlePartialLocal, Contract.apply]
    rw [words_apply_other_pre k receipt _ _ hR, words_apply_other_pre k vault _ _ hV]
  have hLam (k : Pubkey) : (aPart.apply c.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports := by
    dsimp only [aPart, settlePartialLocal, Contract.apply]
    rw [Contract.words_lamports, Contract.words_lamports]
  have hAppV : aPart.apply c.acctOrEmpty vault =
      (Contract.words vault (settleVaultWords v0 burn)).apply c.acctOrEmpty vault := by
    dsimp only [aPart, settlePartialLocal, Contract.apply]
    exact words_apply_other_pre vault receipt _ _ hNeVR
  have hVReads := settleVaultWords_reads c.acctOrEmpty vault v0 burn hVSz
  have hSzP (ba : ByteArray) (off : Nat) (w : UInt64) : (patch ba off (u64ToLeBytes w)).size = ba.size :=
    patch_size ..
  have hRecEq : (aPart.apply c.acctOrEmpty receipt).data =
      ((Contract.words receipt (settlePartialRecWords r0 slot burn)).apply c.acctOrEmpty receipt).data :=
    congrArg ChainAcct.data (words_apply_eq_at receipt _ _ _
      (words_apply_other_pre receipt vault _ _ hNeVR.symm))
  have hFitR (off : UInt64) (ho : off.toNat + 8 ≤ PvRecOff.size.toNat) (ba : ByteArray)
      (hB : ba.size = PvRecOff.size.toNat) : off.toNat + 8 ≤ ba.size := hB ▸ ho
  refine ⟨hOther, hLam, hAppV, hAppV ▸ hVReads.1, hAppV ▸ hVReads.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRecEq]
    dsimp only [settlePartialRecWords, Contract.words, Contract.apply]
    iterate 8 rw [ite_eq_left rfl]
    iterate 5 rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
      (hFitR _ (by decide) _ (by simp only [hSzP, hRSz])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzP, hRSz]))
  · rw [hRecEq]
    dsimp only [settlePartialRecWords, Contract.words, Contract.apply]
    iterate 8 rw [ite_eq_left rfl]
    iterate 3 rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
      (hFitR _ (by decide) _ (by simp only [hSzP, hRSz])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzP, hRSz]))
  · rw [hRecEq]
    dsimp only [settlePartialRecWords, Contract.words, Contract.apply]
    iterate 8 rw [ite_eq_left rfl]
    iterate 2 rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
      (hFitR _ (by decide) _ (by simp only [hSzP, hRSz])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzP, hRSz]))
  · rw [hRecEq]
    dsimp only [settlePartialRecWords, Contract.words, Contract.apply]
    iterate 8 rw [ite_eq_left rfl]
    rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint
      (hFitR _ (by decide) _ (by simp only [hSzP, hRSz])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzP, hRSz]))
  · rw [hRecEq]
    dsimp only [settlePartialRecWords, Contract.words, Contract.apply]
    iterate 8 rw [ite_eq_left rfl]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzP, hRSz]))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SettlePre."

end Percolator.Vault.Proofs.SettlePre
