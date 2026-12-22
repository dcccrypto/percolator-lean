import Percolator.Verify.TypedShareLedgerVaultTrace
import Percolator.Verify.TypedWithdrawQueueNiAgave
import Percolator.Verify.AbstractOpenOwnerBase

/-! Other-LP receipt non-interference and share-ledger preservation across Vault, Core, and external steps. -/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpReceiptNi

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedShareLedgerVaultWithdrawFinal
open Percolator.Verify.TypedShareLedgerVaultTrace
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.AbstractOpenOwnerBase
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

/-- A live receipt account bound to `vaultKey` under `vaultProgId` and owned by `lpOwner`. -/
def ProtectedVaultReceipt (vaultProgId vaultKey otherRecKey lpOwner : Pubkey) (c : Chain) : Prop :=
  VaultRecBound vaultProgId vaultKey c otherRecKey ∧
  OwnedReceipt c otherRecKey lpOwner PvRecOff.owner

theorem ProtectedVaultReceipt.initReceipt {vaultProgId vaultKey otherRecKey lpOwner : Pubkey}
    {c : Chain} (h : ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c) :
    InitReceipt c otherRecKey PvRecOff.magic := by
  obtain ⟨⟨a, ha, _, hSz, hMag, _⟩, _⟩ := h
  refine ⟨a, ha, ?_, ?_⟩
  · change PvRecOff.magic.toNat + 4 ≤ a.data.size
    change a.data.size = PvRecOff.size.toNat at hSz
    rw [hSz]
    decide
  · change byteArrayReadU32 a.data 0 ≠ 0
    change byteArrayReadU32 a.data 0 = MAGIC_PVREC at hMag
    rw [hMag]
    decide
theorem ProtectedVaultReceipt.of_owner_data_eq {vaultProgId vaultKey otherRecKey lpOwner : Pubkey}
    {c c' : Chain} {a a' : ChainAcct}
    (h : ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c)
    (hPre : c.accts otherRecKey = some a) (hPost : c'.accts otherRecKey = some a')
    (hOwn : a'.owner = a.owner) (hData : a'.data = a.data) :
    ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c' ∧
    vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
    vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey := by
  obtain ⟨⟨b, hb, bOwn, bSz, bMag, bVlt⟩, ⟨b2, hb2, bFit, bOwner⟩⟩ := h
  cases Option.some.inj (hb.symm.trans hPre)
  cases Option.some.inj (hb2.symm.trans hPre)
  have hDEq : (c'.acctOrEmpty otherRecKey).data = (c.acctOrEmpty otherRecKey).data := by
    rw [acctOrEmpty_eq_of_lookup hPre, acctOrEmpty_eq_of_lookup hPost, hData]
  exact ⟨⟨⟨a', hPost, hOwn.trans bOwn, hData ▸ bSz, hData ▸ bMag, hData ▸ bVlt⟩,
    ⟨a', hPost, hData ▸ bFit, hData ▸ bOwner⟩⟩,
    congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat) hDEq,
    congrArg (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat) hDEq⟩
theorem ProtectedVaultReceipt.of_lamportCreditOnly {vaultProgId vaultKey otherRecKey lpOwner : Pubkey}
    {c c' : Chain} {a a' : ChainAcct}
    (h : ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c)
    (hPre : c.accts otherRecKey = some a) (hPost : c'.accts otherRecKey = some a')
    (hCred : LamportCreditOnly a a') :
    ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c' ∧
    vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
    vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey :=
  h.of_owner_data_eq hPre hPost hCred.2.1 hCred.1
theorem vault_slot0_not_receipt {vaultProgId vaultKey otherRecKey lpOwner k : Pubkey}
    {c : Chain} {a : ChainAcct}
    (hRec : ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c)
    (hk : c.accts k = some a)
    (hBad : a.data.size = PvOff.size.toNat ∨ byteArrayReadU32 a.data 0 = 0) :
    k ≠ otherRecKey := by
  intro eq
  subst eq
  obtain ⟨⟨r, hr, _, rSz, rMag, _⟩, _⟩ := hRec
  cases Option.some.inj (hk.symm.trans hr)
  rcases hBad with hSz | hZero
  · change a.data.size = PvRecOff.size.toNat at rSz
    exact (by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) (hSz.symm.trans rSz)
  · change byteArrayReadU32 a.data 0 = MAGIC_PVREC at rMag
    exact (by decide : (0 : UInt32) ≠ MAGIC_PVREC) (hZero.symm.trans rMag)

/-- Compiled signer-exclusion theorem: across ALL four receipt-mutating `PercolatorVault` handlers
(`DepositVault`, `WithdrawVault`, `RequestWithdrawVault`, `CancelWithdrawVault`), an unsigned LP's
initialized receipt CANNOT be passed as slot 1 (`metas[1]`). -/
theorem vault_slot1_receipt_requires_owner_signer
    {vaultProgId vaultKey otherRecKey lpOwner : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (hRec : ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c)
    (hNoSign : lpOwner ∉ sg)
    (hRun :
      handleDepositVault ACC_MEM_LO (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok () post ∨
      handleWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok () post ∨
      handleRequestWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas sg ix vaultProgId hCpi) = .ok () post ∨
      handleCancelWithdrawVault ACC_MEM_LO (serializeTx c metas sg ix vaultProgId) = .ok () post) :
    ¬ KeyAt metas 1 otherRecKey := by
  intro hSlot1
  rcases hRun with hDep | hWdr | hReq | hCan
  · exact hNoSign (pvDeposit_requires_owner_signer hCpi bounds hSlot1 hRec.2 hRec.initReceipt hDep)
  · exact hNoSign (pvWithdraw_requires_owner_signer hCpi bounds hSlot1 hRec.2 hWdr)
  · exact hNoSign (pvRequest_requires_owner_signer hCpi bounds hSlot1 hRec.2 hReq)
  · exact hNoSign (pvCancel_requires_owner_signer bounds hSlot1 hRec.2 hCan)

/-- Compiled `CancelWithdrawVault` (Op 6) preserves any unsigned LP's `ProtectedVaultReceipt`
verbatim — even if `otherRecKey` is marked writable in `metas`. -/
theorem pv_cancel_withdraw_preserves_other_receipt
    {vaultProgId vaultKey otherRecKey lpOwner : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix)
    (hRec : ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c)
    (hNoSign : lpOwner ∉ sg)
    (hRun : handleCancelWithdrawVault ACC_MEM_LO (serializeTx c metas sg ix vaultProgId) = .ok () post) :
    (commitTx c metas sg post).accts otherRecKey = c.accts otherRecKey ∧
    ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner (commitTx c metas sg post) ∧
    vaultSharesOf (commitTx c metas sg post) otherRecKey = vaultSharesOf c otherRecKey ∧
    vaultPendingOf (commitTx c metas sg post) otherRecKey = vaultPendingOf c otherRecKey := by
  have room : 41 ≤ (serializeTx c metas sg ix vaultProgId).stackSp.toNat := by
    change 41 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨vault, receipt, owner, slice, pid, parsed, _, vowned, vlen, vmagic,
    rowned, rlen, rmagic, _, effect⟩ := vault_cancel_effect room (Nat.le_refl _) hRun
  obtain ⟨_, b, nd, rfl, rfl, rfl, _, rfl⟩ := unpack3_bundle bounds parsed
  have own (i : Fin 3) (hO : accOwner b.sPre (b.slotPtr i.val) = readPubkey b.sPre b.progIdPtr) :
      accOwner b.sPre (b.slotPtr i.val) = vaultProgId := hO.trans b.lift_progId
  have vm : b.sPre.readU32 (b.dataPtr 0) = MAGIC_PVAULT := by
    simpa only [TxSlotBundle.sPre, TxSlotBundle.dataPtr, PvOff.magic, u64_add_0] using vmagic
  have rm : b.sPre.readU32 (b.dataPtr 1) = MAGIC_PVREC := by
    simpa only [TxSlotBundle.sPre, TxSlotBundle.dataPtr, PvRecOff.magic, u64_add_0] using rmagic
  obtain ⟨va, vold, _, vs, _, vspan⟩ := b.unpack_owned_magic_slot (nd 0) (by decide) (own 0 vowned) vlen vm
  obtain ⟨ra, rold, _, rs, _, rspan⟩ := b.unpack_owned_magic_slot (nd 1) (by decide) (own 1 rowned) rlen rm
  have vacct : b.acct 0 = va := acctOrEmpty_eq_of_lookup vold
  have racct : b.acct 1 = ra := acctOrEmpty_eq_of_lookup rold
  have disjoint : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data (by decide) (nd 0) (nd 1) (vacct ▸ vs ▸ Nat.le_refl _) (racct ▸ rs ▸ Nat.le_refl _)
  have header : STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat := by
    have info := b.slot_info (nd 0)
    simp only [Fin.val_zero] at info
    have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hFit : ABI.accIsWritableOffset.toNat ≤ 88 := by decide
    have hHi := info.2.1
    change (b.slotPtr 0).toNat + 88 + _ + _ < 2 ^ 64 at hHi
    have add := u64_add_toNat_noWrap (a := b.slotPtr 0) (b := ABI.accIsWritableOffset) (by omega)
    have hI0 := info.1
    omega
  obtain ⟨_, frame, _, _⟩ := effect vspan rspan disjoint header
  have hNoSlot1 := vault_slot1_receipt_requires_owner_signer (hCpi := defaultCpiHandler) bounds hRec hNoSign
    (Or.inr (Or.inr (Or.inr hRun)))
  have hNe1 : otherRecKey ≠ b.key 1 := fun eq => hNoSlot1 (by
    have h1 : 1 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
    simp only [KeyAt, List.getElem?_eq_getElem h1, Option.map_some]
    exact congrArg some eq.symm)
  have hNe0 : otherRecKey ≠ b.key 0 := (vault_slot0_not_receipt hRec vold (Or.inl vs)).symm
  obtain ⟨r, hr, _⟩ := hRec.1
  have hUnch : (commitTx c metas sg post).accts otherRecKey = some r := by
    apply commitTx_acct_unchanged_of_mem_agree c metas sg ix vaultProgId post otherRecKey r bounds hr
    intro j hj key ndj _ x hx
    have hNeJ0 : j ≠ 0 := by
      rintro rfl
      exact hNe0 key.symm
    have hNeJ1 : j ≠ 1 := by
      rintro rfl
      exact hNe1 key.symm
    have hInfo := serializeTx_slot_info c metas sg ix vaultProgId bounds hj ndj
    have hOrig : c.acctOrEmpty (metas[j]'hj).key = r := acctOrEmpty_eq_of_lookup (key ▸ hr)
    have hBnd := hInfo.2.1
    rw [hOrig] at hBnd
    have hOff : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 := u64_add_toNat_noWrap (by
      change (b.slotPtr j).toNat + 40 < 2 ^ 64
      change (b.slotPtr j).toNat + 88 + r.data.size + _ < 2 ^ 64 at hBnd
      omega)
    have hFull : inSlotFull (b.slotPtr j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      change inSpanNat (b.slotPtr j + 40) (48 + r.data.size) x at hx
      unfold inSpanNat at hx
      rw [hOff] at hx
      rw [hOrig]
      exact ⟨by omega, by omega⟩
    have hDisjSlot (i : Fin 3) (hNeI : j ≠ i.val) (off w' sz : UInt64)
        (hSpanI : SpanValid (b.dataPtr i.val) sz) (hFit : off.toNat + w'.toNat ≤ sz.toNat)
        (hSzI : (b.acct i).data.size = sz.toNat)
        (hHit : inSpan (AccountView.dataPtr (b.slotPtr i.val) + off) w' x) : False :=
      inSlotFull_disjoint_of_ne c metas sg ix vaultProgId bounds
        (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hNeI.symm (b.hNonDup i (nd i)) ndj (x := x) hFull (by
          have hDi := (b.slot_info (nd i)).2.1
          have hDpi : (b.dataPtr i.val).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
          have hOi : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat :=
            (hSpanI.field_noWrap hFit).1
          change inSpan (b.dataPtr i.val + off) w' x at hHit
          unfold inSpan at hHit
          rw [hOi, hDpi] at hHit
          have hSz : (c.acctOrEmpty (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data.size = sz.toNat := hSzI
          unfold inSlotFull
          rw [hSz]
          exact ⟨by omega, by omega⟩)
    exact frame x (by
      rintro (hStk | h0 | h1)
      · have hLo : ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat := hInfo.1
        have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hF1 : (b.slotPtr j).toNat ≤ x.toNat := hFull.1
        omega
      · exact hDisjSlot 0 hNeJ0 PvOff.totalPendingShares 8 PvOff.size vspan (by decide) (vacct.symm ▸ vs) h0
      · exact hDisjSlot 1 hNeJ1 PvRecOff.pendingWithdrawShares 64 PvRecOff.size rspan (by decide)
          (racct.symm ▸ rs) h1)
  exact ⟨hUnch.trans hr.symm, hRec.of_owner_data_eq hr hUnch rfl rfl⟩

/-- Any `AgaveExternalIxStep` by a program `extProgId ≠ vaultProgId` (covering `InsuranceModule`,
`RewardModule`, and external non-Vault programs) preserves BOTH `VaultShareLedgerInv` AND every
`ProtectedVaultReceipt` (`LamportCreditOnly`, exact `shares`, exact `pendingWithdrawShares`). -/
theorem external_step_preserves_vault_and_receipt
    {vaultProgId vaultKey otherRecKey lpOwner extProgId : Pubkey}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {c c' : Chain} {keys : List Pubkey} {dead : Nat} {a : ChainAcct}
    (hNe : extProgId ≠ vaultProgId)
    (hExt : AgaveExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c')
    (hInv : VaultShareLedgerInv vaultProgId vaultKey keys dead c)
    (hRec : ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c)
    (hLk : c.accts otherRecKey = some a) :
    VaultShareLedgerInv vaultProgId vaultKey keys dead c' ∧
    (∃ a', c'.accts otherRecKey = some a' ∧ LamportCreditOnly a a' ∧
      ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c' ∧
      vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
      vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey) := by
  have hInv' := vault_external_preserves hNe hExt hInv
  obtain ⟨r, hr, rOwn, _⟩ := hRec.1
  cases Option.some.inj (hr.symm.trans hLk)
  obtain ⟨lam', hLamLe, hPost⟩ := hExt.ownerRule otherRecKey a hLk (rOwn.symm ▸ hNe.symm)
  obtain ⟨hRec', hSh, hPend⟩ := hRec.of_lamportCreditOnly hLk hPost ⟨rfl, rfl, hLamLe⟩
  exact ⟨hInv', { a with lamports := lam' }, hPost, ⟨rfl, rfl, hLamLe⟩, hRec', hSh, hPend⟩
/-- Live initialized `PercolatorVault` state account with strictly positive committed `totalShares`. -/
def VaultLiveAt (vaultProgId vaultKey : Pubkey) (c : Chain) : Prop :=
  isLiveVault vaultProgId c vaultKey ∧ 0 < vaultTotalShares c vaultKey

theorem vaultTotalShares_eq_of_data_eq {vaultKey : Pubkey} {c c' : Chain} {va va' : ChainAcct}
    (hPre : c.accts vaultKey = some va) (hPost : c'.accts vaultKey = some va')
    (hData : va'.data = va.data) :
    vaultTotalShares c' vaultKey = vaultTotalShares c vaultKey := by
  have hD : (c'.acctOrEmpty vaultKey).data = (c.acctOrEmpty vaultKey).data := by
    rw [acctOrEmpty_eq_of_lookup hPre, acctOrEmpty_eq_of_lookup hPost, hData]
  exact congrArg (fun d => (byteArrayReadU64 d PvOff.totalShares.toNat).toNat) hD

theorem VaultLiveAt.of_owner_data_eq {vaultProgId vaultKey : Pubkey} {c c' : Chain}
    {va va' : ChainAcct} (h : VaultLiveAt vaultProgId vaultKey c)
    (hPre : c.accts vaultKey = some va) (hPost : c'.accts vaultKey = some va')
    (hOwn : va'.owner = va.owner) (hData : va'.data = va.data) :
    VaultLiveAt vaultProgId vaultKey c' ∧
    vaultTotalShares c' vaultKey = vaultTotalShares c vaultKey := by
  obtain ⟨⟨v, hv, vOwn, vSz, vMag⟩, hPos⟩ := h
  cases Option.some.inj (hv.symm.trans hPre)
  have hTot := vaultTotalShares_eq_of_data_eq hPre hPost hData
  exact ⟨⟨⟨va', hPost, hOwn.trans vOwn, hData ▸ vSz, hData ▸ vMag⟩, hTot.symm ▸ hPos⟩, hTot⟩
theorem vault_compiled_step_preserves_ledger_and_readonly_receipt
    {vaultProgId vaultKey otherRecKey lpOwner : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {a : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix)
    (env : CpiAgaveTxStrict vaultProgId (txSlotLayout c metas sg ix vaultProgId hCpi bounds) hCpi)
    (hInv : VaultShareLedgerInv vaultProgId vaultKey keys dead c)
    (hRec : ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c)
    (hLk : c.accts otherRecKey = some a)
    (hRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ otherRecKey)
    (noSettle : byteArrayRead ix 0 ≠ 9) :
    let c' := executeChainTxnWithCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi
    (∃ keys' dead', VaultShareLedgerInv vaultProgId vaultKey keys' dead' c' ∧
      vaultPendingSum c' keys' = vaultTotalPendingShares c' vaultKey ∧
      VaultDeadEvolution vaultKey c dead dead') ∧
    c'.accts otherRecKey = some a ∧
    ProtectedVaultReceipt vaultProgId vaultKey otherRecKey lpOwner c' ∧
    vaultSharesOf c' otherRecKey = vaultSharesOf c otherRecKey ∧
    vaultPendingOf c' otherRecKey = vaultPendingOf c otherRecKey := by
  have hLed := vault_compiled_step_preserves (.execute c metas sg ix hCpi bounds env noSettle) hInv
  have hUnch : (executeChainTxnWithCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi).accts
      otherRecKey = some a := by
    unfold executeChainTxnWithCpi
    dsimp only
    cases PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix vaultProgId hCpi) with
    | err _ _ => exact hLk
    | ok _ post => exact (receipt_readOnly_frame c metas sg post hRO).trans hLk
  obtain ⟨hRec', hSh, hPend⟩ := hRec.of_owner_data_eq hLk hUnch rfl rfl
  exact ⟨hLed, hUnch, hRec', hSh, hPend⟩

#print axioms ProtectedVaultReceipt.initReceipt
#print axioms vault_slot0_not_receipt
#print axioms vault_slot1_receipt_requires_owner_signer
#print axioms pv_cancel_withdraw_preserves_other_receipt
#print axioms external_step_preserves_vault_and_receipt
#print axioms vaultTotalShares_eq_of_data_eq
#print axioms VaultLiveAt.of_owner_data_eq
#print axioms vault_compiled_step_preserves_ledger_and_readonly_receipt

end Percolator.Verify.TypedVaultLpReceiptNi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpReceiptNi."
