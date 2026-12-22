import Percolator.Governance.Proofs.GovernanceHelpers
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.TxCpiWallAuto

/-!
# Percolator.Governance.Proofs.GovernanceUnlockRev

Kernel-checked reverse / soundness specification (`UnlockStepFacts`, `unlock_step_facts`) for Op 2
(`UnlockVoteCoins`) over REAL `Percolator.GovernanceModule.dispatch`, composing symbolic `unlockPrefix`
with `SplTokenSpecs.tokenTransferCheckedSigned_general_ok_spec` (including off-curve PDA extraction).
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.TxCpiWallAuto
open LeanSVM.Verify.TxCpiFrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

/-! ### 1. Symbolic Spec of `unlockPrefix` -/

/-- Symbolic post-state facts of a succeeding `unlockPrefix` on a canonical `GovTxBounds` transaction. -/
structure UnlockPrefixFacts {c : Chain} {pid : Pubkey}
    {realm escrow owner ownerTok mint vault escAuth tok : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix)
    (mid : SvmState) : Prop where
  ixLen : 9 ≤ ix.size
  ownerSig : owner.key ∈ sg
  escWr : metaIsWritable (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest)
    escrow.key = true
  tokKey : tok.key = splTokenProgId
  realmOwn : (c.acctOrEmpty realm.key).owner = pid
  realmSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat
  realmMagic : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC
  realmMint : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).mint = mint.key
  realmVault : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escrowVault = vault.key
  escOwn : (c.acctOrEmpty escrow.key).owner = pid
  escSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat
  escMagic : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC
  escRealm : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).realm = realm.key
  escOwner : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = owner.key
  otSz : (c.acctOrEmpty ownerTok.key).data.size = 165
  amtPos : 0 < byteArrayReadU64 ix 1
  escLe : (byteArrayReadU64 ix 1).toNat ≤ (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount.toNat
  escUnlock : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).unlockSlot ≤ c.slot
  cpiHandler : mid.cpiHandler = defaultCpiHandler
  callerProg : mid.callerProgramId = pubkeyToBytes pid
  callerPriv : mid.callerSlotPrivileges =
    (canonical hB.1 pid).sPre.callerSlotPrivileges
  spLo : 449 ≤ mid.stackSp.toNat
  spHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat
  memOutside : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ inSpan (AccountView.dataPtr ((canonical hB.1 pid).slotPtr 1) + 72) 8 x →
    mid.mem x = (canonical hB.1 pid).sPre.mem x
  midAmt : mid.readU64 (AccountView.dataPtr ((canonical hB.1 pid).slotPtr 1) + 72) =
    (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount - byteArrayReadU64 ix 1

private theorem getClockSlot_meta {slotOut : UInt64} {s s' : SvmState}
    (h : getClockSlot s = .ok slotOut s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.stackSp = s.stackSp - 40 := by
  unfold getClockSlot at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff] at h
  rcases h with ⟨buf, s1, ⟨hbuf, rfl⟩, rc, s2, hclk, _, s3, ⟨_, rfl⟩, _, rfl⟩
  have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign] at hbuf
  subst hbuf
  unfold getClock sysGetClock at hclk
  split at hclk
  · cases hclk
    exact ⟨rfl, rfl, rfl, rfl⟩
  · split at hclk
    · cases hclk
    · cases hclk
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem unlockPrefix_sym (input : Ptr) (s mid : SvmState)
    (ret : AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8 × Ptr × UInt8)
    (hSpLo : 41 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : unlockPrefix input s = .ok ret mid) :
    ∃ (n : UInt64) (realm : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (escrow owner ownerTok mint vault escAuth tokProg : AccountView),
      Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      n ≥ 8 ∧ ix.len ≥ 9 ∧
      AccountView.nextCursor realm s = .ok escrow s ∧
      AccountView.nextCursor escrow s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok ownerTok s ∧
      AccountView.nextCursor ownerTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vault s ∧
      AccountView.nextCursor vault s = .ok escAuth s ∧
      AccountView.nextCursor escAuth s = .ok tokProg s ∧
      readPubkey s (AccountView.ownerPtr realm) = readPubkey s progId ∧
      s.readU64 (realm + ABI.accDataLenOffset) = GovRealm.size ∧
      s.readU32 (AccountView.dataPtr realm) = GOV_REALM_MAGIC ∧
      readPubkey s (AccountView.ownerPtr escrow) = readPubkey s progId ∧
      s.readU64 (escrow + ABI.accDataLenOffset) = VoteEscrow.size ∧
      s.readU32 (AccountView.dataPtr escrow) = GOV_ESCROW_MAGIC ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (escrow + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.dataPtr escrow + VoteEscrow.realmOff) = readPubkey s (AccountView.keyPtr realm) ∧
      readPubkey s (AccountView.dataPtr escrow + VoteEscrow.ownerOff) = readPubkey s (AccountView.keyPtr owner) ∧
      readPubkey s (AccountView.dataPtr realm + GovRealm.mintOff) = readPubkey s (AccountView.keyPtr mint) ∧
      readPubkey s (AccountView.dataPtr realm + GovRealm.escrowVaultOff) = readPubkey s (AccountView.keyPtr vault) ∧
      s.readU64 (ownerTok + ABI.accDataLenOffset) = 165 ∧
      0 < s.readU64 (ix.ptr + 1) ∧
      s.slot ≥ s.readU64 (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) ∧
      (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr escrow + VoteEscrow.amountOff)).toNat ∧
      ret = (tokProg, vault, mint, ownerTok, escAuth, s.readU64 (ix.ptr + 1),
        s.readU8 (AccountView.dataPtr mint + 44), AccountView.keyPtr realm,
        s.readU8 (AccountView.dataPtr realm + GovRealm.escAuthBumpOff)) ∧
      mid.cpiHandler = s.cpiHandler ∧
      mid.callerProgramId = s.callerProgramId ∧
      mid.callerSlotPrivileges = s.callerSlotPrivileges ∧
      mid.stackSp = s.stackSp - 40 ∧
      (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ SymExec.WSpan (AccountView.dataPtr escrow + VoteEscrow.amountOff) 8 x → mid.mem x = s.mem x) ∧
      ((AccountView.dataPtr escrow + VoteEscrow.amountOff).toNat + 8 < 2 ^ 64 →
        mid.readU64 (AccountView.dataPtr escrow + VoteEscrow.amountOff) =
          s.readU64 (AccountView.dataPtr escrow + VoteEscrow.amountOff) - s.readU64 (ix.ptr + 1)) := by
  unfold unlockPrefix checkRec checkUserSplAccount at h
  svm_symexec h
  subst hret
  have hClk := getClockSlot_meta hgetClockSlot
  have hMidMeta : mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      mid.callerSlotPrivileges = s.callerSlotPrivileges ∧ mid.stackSp = s.stackSp - 40 := by
    rw [hs₂]
    exact hClk
  have hRMag : s.readU32 (AccountView.dataPtr realm) = GOV_REALM_MAGIC := by
    simpa [UInt64.add_zero] using hreq_3
  have hEMag : s.readU32 (AccountView.dataPtr escrow) = GOV_ESCROW_MAGIC := by
    simpa [UInt64.add_zero] using hreq_6
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, hparse, hreq.1, hreq.2,
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6,
    hreq_1, hreq_2, hRMag, hreq_4, hreq_5, hEMag, hreq_7, hreq_8, htokProg,
    hkey, hkey_1, hkey_2, hkey_3, hreq_11, hreq_14, hreq_15, hsub, rfl,
    hMidMeta.1, hMidMeta.2.1, hMidMeta.2.2.1, hMidMeta.2.2.2,
    fun x hx hNW => hframe.mem x (by
      intro hOr
      rcases hOr with hLt | hW
      · have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega
      · exact hNW hW),
    fun hFit => by
      rw [hs₂]
      exact readU64_writeU64_same' _ _ _⟩

theorem unlockPrefix_facts {c : Chain} {pid : Pubkey}
    {realm escrow owner ownerTok mint vault escAuth tok : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {mid : SvmState}
    {ret : AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8 × Ptr × UInt8}
    (hB : GovTxBounds c (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix)
    (hOk : unlockPrefix ACC_MEM_LO (canonical hB.1 pid).sPre = .ok ret mid) :
    let b := canonical hB.1 pid
    (∃ dec : UInt8, ret = (b.slotPtr 7, b.slotPtr 5, b.slotPtr 4, b.slotPtr 3, b.slotPtr 6,
      byteArrayReadU64 ix 1, dec,
      AccountView.keyPtr (b.slotPtr 0), (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escAuthBump)) ∧
    UnlockPrefixFacts (pid := pid) hB mid := by
  let ms := realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest
  change GovTxBounds c ms sg ix at hB
  let b := canonical hB.1 pid
  obtain ⟨n, rPtr, ixS, pId, ePtr, oPtr, otPtr, mPtr, vPtr, eaPtr, tPtr,
    hParse, _, hIxGe9, hN1, hN2, hN3, hN4, hN5, hN6, hN7,
    hROwn, hRSz, hRMag, hEOwn, hESz, hEMag, hOSig, hEWr, hTokKey,
    hERealm, hEOwner, hRMint, hRVault, hOtSz, hAmtPos, hSlotGe, hAmtLe, hRet,
    hMidCpi, hMidProg, hMidPriv, hMidSp, hMidMem, hMidAmt⟩ :=
    unlockPrefix_sym ACC_MEM_LO b.sPre mid ret (show 41 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hOk
  cases hParse.symm.trans (TxForward.fwd_parseIxOnly b).run
  cases hN1.symm.trans (TxForward.fwd_nextCursor b (i := 0) (by simp [ms])).run
  cases hN2.symm.trans (TxForward.fwd_nextCursor b (i := 1) (by simp [ms])).run
  cases hN3.symm.trans (TxForward.fwd_nextCursor b (i := 2) (by simp [ms])).run
  cases hN4.symm.trans (TxForward.fwd_nextCursor b (i := 3) (by simp [ms])).run
  cases hN5.symm.trans (TxForward.fwd_nextCursor b (i := 4) (by simp [ms])).run
  cases hN6.symm.trans (TxForward.fwd_nextCursor b (i := 5) (by simp [ms])).run
  cases hN7.symm.trans (TxForward.fwd_nextCursor b (i := 6) (by simp [ms])).run
  have hNd := slot_nonDup_all (pid := pid) hB
  have hF0 : SlotFacts b 0 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨0, by simp [ms]⟩)
  have hF1 : SlotFacts b 1 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨1, by simp [ms]⟩)
  have hF2 : SlotFacts b 2 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨2, by simp [ms]⟩)
  have hF3 : SlotFacts b 3 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨3, by simp [ms]⟩)
  have hF4 : SlotFacts b 4 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨4, by simp [ms]⟩)
  have hF5 : SlotFacts b 5 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨5, by simp [ms]⟩)
  have hF7 : SlotFacts b 7 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨7, by simp [ms]⟩)
  have hIxLen : 9 ≤ ix.size := by
    have hL : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := b.ixSlice_len_toNat
    have : (9 : UInt64).toNat = 9 := rfl
    have hGe : (9 : UInt64).toNat ≤ (TxBuilderAuto.ixSlice b).len.toNat := hIxGe9
    omega
  have hAmtEq : b.sPre.readU64 ((TxBuilderAuto.ixSlice b).ptr + 1) = byteArrayReadU64 ix 1 :=
    TxBuilderAuto.readIxWord b 1 (by
      have : (1 : UInt64).toNat = 1 := rfl
      omega)
  have hRSzNat : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat := by
    have hU : UInt64.ofNat (c.acctOrEmpty realm.key).data.size = GovRealm.size := hF0.dataLen.symm.trans hRSz
    have hLt := acct_size_lt_pow64 hB.1 (m := realm) (by simp [ms])
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
  have hESzNat : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat := by
    have hU : UInt64.ofNat (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size := hF1.dataLen.symm.trans hESz
    have hLt := acct_size_lt_pow64 hB.1 (m := escrow) (by simp [ms])
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
  have hOtSzNat : (c.acctOrEmpty ownerTok.key).data.size = 165 := by
    have hU : UInt64.ofNat (c.acctOrEmpty ownerTok.key).data.size = 165 := hF3.dataLen.symm.trans hOtSz
    have hLt := acct_size_lt_pow64 hB.1 (m := ownerTok) (by simp [ms])
    simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
  have hRMagEq : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC := by
    have hR0 := hF0.readU32 0 (by
      change 4 ≤ (c.acctOrEmpty realm.key).data.size
      rw [hRSzNat]
      decide)
    simp only [UInt64.add_zero] at hR0
    exact hR0.symm.trans hRMag
  have hEMagEq : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC := by
    have hR0 := hF1.readU32 0 (by
      change 4 ≤ (c.acctOrEmpty escrow.key).data.size
      rw [hESzNat]
      decide)
    simp only [UInt64.add_zero] at hR0
    exact hR0.symm.trans hEMag
  have hERealmEq : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).realm = realm.key := by
    have h1 := hF1.readPubkey 8 (by
      change 40 ≤ (c.acctOrEmpty escrow.key).data.size
      rw [hESzNat]
      decide)
    exact h1.symm.trans (hERealm.trans hF0.key)
  have hEOwnerEq : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = owner.key := by
    have h1 := hF1.readPubkey 40 (by
      change 72 ≤ (c.acctOrEmpty escrow.key).data.size
      rw [hESzNat]
      decide)
    exact h1.symm.trans (hEOwner.trans hF2.key)
  have hRMintEq : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).mint = mint.key := by
    have h1 := hF0.readPubkey 8 (by
      change 40 ≤ (c.acctOrEmpty realm.key).data.size
      rw [hRSzNat]
      decide)
    exact h1.symm.trans (hRMint.trans hF4.key)
  have hRVaultEq : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escrowVault = vault.key := by
    have h1 := hF0.readPubkey 56 (by
      change 88 ≤ (c.acctOrEmpty realm.key).data.size
      rw [hRSzNat]
      decide)
    exact h1.symm.trans (hRVault.trans hF5.key)
  have hEUnlEq : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + VoteEscrow.unlockSlotOff) =
      (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).unlockSlot :=
    hF1.readU64 80 (by
      change 88 ≤ (c.acctOrEmpty escrow.key).data.size
      rw [hESzNat]
      decide)
  have hEAmtEq : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + VoteEscrow.amountOff) =
      (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount :=
    hF1.readU64 72 (by
      change 80 ≤ (c.acctOrEmpty escrow.key).data.size
      rw [hESzNat]
      decide)
  have hBumpEq : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 0) + GovRealm.escAuthBumpOff) =
      (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escAuthBump := by
    have hD5 := hF0.data 5 (by
      change 5 < (c.acctOrEmpty realm.key).data.size
      rw [hRSzNat]
      decide)
    change b.sPre.mem (AccountView.dataPtr (b.slotPtr 0) + GovRealm.escAuthBumpOff) =
      byteArrayRead (c.acctOrEmpty realm.key).data 5
    rw [show GovRealm.escAuthBumpOff = UInt64.ofNat 5 from rfl]
    exact hD5
  have hOSigMem : owner.key ∈ sg := hF2.signer.mp hOSig
  have hEWrMeta : metaIsWritable ms escrow.key = true := hF1.writable.mp hEWr
  have hTokEq : tok.key = splTokenProgId := hF7.key.symm.trans hTokKey
  have hROwnEq : (c.acctOrEmpty realm.key).owner = pid :=
    hF0.owner.symm.trans (hROwn.trans b.lift_progId)
  have hEOwnEq : (c.acctOrEmpty escrow.key).owner = pid :=
    hF1.owner.symm.trans (hEOwn.trans b.lift_progId)
  have hSlotEq : b.sPre.slot = c.slot := rfl
  have hEscPtrFit : (AccountView.dataPtr (b.slotPtr 1) + 72).toNat + 8 < 2 ^ 64 := by
    have hSv := (hF1.spanValid (w := 88) (Nat.le_of_eq hESzNat.symm)).2
    have h72 : (72 : UInt64).toNat = 72 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [UInt64.toNat_add, h72, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_⟩
  · exact ⟨_, by rw [hRet, hAmtEq, hBumpEq]⟩
  · refine ⟨hIxLen, hOSigMem, hEWrMeta, hTokEq, hROwnEq, hRSzNat, hRMagEq, hRMintEq, hRVaultEq,
      hEOwnEq, hESzNat, hEMagEq, hERealmEq, hEOwnerEq, hOtSzNat,
      hAmtEq ▸ hAmtPos,
      by rwa [hAmtEq, hEAmtEq] at hAmtLe,
      by rwa [hSlotEq, hEUnlEq] at hSlotGe,
      hMidCpi, hMidProg, hMidPriv,
      by
        rw [hMidSp]
        change 449 ≤ (STACK_MEM_HI - 40).toNat
        decide,
      by
        rw [hMidSp]
        change (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat
        decide,
      ?_, ?_⟩
    · intro x hxLo hNotIn
      refine hMidMem x hxLo ?_
      intro hW
      apply hNotIn
      change inSpan (AccountView.dataPtr (b.slotPtr (0 + 1)) + VoteEscrow.amountOff) 8 x
      unfold inSpan
      unfold SymExec.WSpan at hW
      have hxLt := x.toNat_lt
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hFit : (AccountView.dataPtr (b.slotPtr (0 + 1)) + VoteEscrow.amountOff).toNat + 8 < 2 ^ 64 := hEscPtrFit
      omega
    · have hR := hMidAmt hEscPtrFit
      rwa [hEAmtEq, hAmtEq] at hR

/-! ### 2. Reusable Op 2 (`UnlockVoteCoins`) Post-Commit Step Facts -/

/-- Complete post-commit facts of any passing Op 2 (`UnlockVoteCoins`) transaction. -/
structure UnlockStepFacts (c : Chain) (pid : Pubkey)
    (realm escrow owner ownerTok mint vault escAuth tok : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  ixLen : 9 ≤ ix.size
  ownerSig : owner.key ∈ sg
  amtPos : 0 < byteArrayReadU64 ix 1
  realmOwn : (c.acctOrEmpty realm.key).owner = pid
  realmSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat
  realmMagic : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC
  realmVault : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escrowVault = vault.key
  escOwn : (c.acctOrEmpty escrow.key).owner = pid
  escSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat
  escMagic : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC
  escRealm : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).realm = realm.key
  escOwner : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = owner.key
  escLe : (byteArrayReadU64 ix 1).toNat ≤ (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount.toNat
  escUnlock : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).unlockSlot ≤ c.slot
  vaultSz : (c.acctOrEmpty vault.key).data.size = 165
  otSz : (c.acctOrEmpty ownerTok.key).data.size = 165
  vaultAuth : (c.acctOrEmpty vault.key).splOwner = escAuth.key ∨
    (c.acctOrEmpty vault.key).splDelegateOpt = 1
  pdaCheck : escAuth.key ∉ sg →
    pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm.key
      (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escAuthBump)
      (pubkeyToBytes pid) = pubkeyToBytes escAuth.key
  escPostLive : (c.acctOrEmpty escrow.key).lamports ≠ 0 →
    let ms := realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest
    let e0 := VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data
    ∃ e', (runGov c pid ms sg ix).accts escrow.key = some e' ∧ e'.owner = pid ∧
      e'.data.size = VoteEscrow.size.toNat ∧ e'.lamports ≠ 0 ∧
      (VoteEscrow.readBytes e'.data).magic = GOV_ESCROW_MAGIC ∧
      (VoteEscrow.readBytes e'.data).realm = realm.key ∧
      (VoteEscrow.readBytes e'.data).owner = owner.key ∧
      (VoteEscrow.readBytes e'.data).unlockSlot = e0.unlockSlot ∧
      (VoteEscrow.readBytes e'.data).amount = e0.amount - byteArrayReadU64 ix 1
  escPostReaped : (c.acctOrEmpty escrow.key).lamports = 0 →
    let ms := realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest
    (runGov c pid ms sg ix).accts escrow.key = none
  vaultDebit : (byteArrayReadU64 ix 1).toNat ≤ (c.acctOrEmpty vault.key).splAmount.toNat
  otNoOverflow : (c.acctOrEmpty ownerTok.key).splAmount.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64
  vaultPostSz : ∀ v',
    (runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix).accts
      vault.key = some v' → v'.data.size = 165
  otPostSz : ∀ t',
    (runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix).accts
      ownerTok.key = some t' → t'.data.size = 165
  vaultPostLive : (c.acctOrEmpty vault.key).splIsNative = 0 →
    (c.acctOrEmpty vault.key).lamports ≠ 0 →
    let ms := realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest
    let vA := c.acctOrEmpty vault.key
    ∃ v', (runGov c pid ms sg ix).accts vault.key = some v' ∧
      v'.owner = splTokenProgId ∧ v'.data.size = 165 ∧
      v'.splAmount = vA.splAmount - byteArrayReadU64 ix 1 ∧
      v'.splOwner = vA.splOwner ∧
      (vA.splDelegateOpt = 0 → v'.splDelegateOpt = 0) ∧
      v'.splIsNative = 0 ∧ v'.splState = 1 ∧ v'.lamports ≠ 0
  otPostLive : (c.acctOrEmpty ownerTok.key).lamports ≠ 0 →
    let ms := realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest
    let tA := c.acctOrEmpty ownerTok.key
    ∃ t', (runGov c pid ms sg ix).accts ownerTok.key = some t' ∧
      t'.owner = splTokenProgId ∧ t'.data.size = 165 ∧
      t'.splAmount = tA.splAmount + byteArrayReadU64 ix 1 ∧
      t'.splOwner = tA.splOwner ∧ t'.splDelegateOpt = tA.splDelegateOpt ∧
      t'.splIsNative = tA.splIsNative ∧ t'.splState = 1 ∧ t'.lamports ≠ 0
  frame : ∀ k, k ≠ escrow.key → k ≠ vault.key → k ≠ ownerTok.key →
    let ms := realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest
    (runGov c pid ms sg ix).accts k = c.accts k ∨
      ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)
  vCloseLive : (c.acctOrEmpty vault.key).splIsNative = 0 → (c.acctOrEmpty vault.key).lamports ≠ 0 → ∀ v',
    (runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix).accts vault.key = some v' →
    v'.splCloseAuthOpt = (c.acctOrEmpty vault.key).splCloseAuthOpt
  otCloseLive : (c.acctOrEmpty ownerTok.key).lamports ≠ 0 → ∀ v',
    (runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix).accts ownerTok.key = some v' →
    v'.splCloseAuthOpt = (c.acctOrEmpty ownerTok.key).splCloseAuthOpt

theorem unlock_step_facts {c : Chain} {pid : Pubkey}
    {realm escrow owner ownerTok mint vault escAuth tok : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hOk : govOk c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix = true) :
    UnlockStepFacts c pid realm escrow owner ownerTok mint vault escAuth tok rest sg ix := by
  let ms := realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest
  change GovTxBounds c ms sg ix at hB
  change govOk c pid ms sg ix = true at hOk
  let b := canonical hB.1 pid
  have hS : b.sPre = serializeTx c ms sg ix pid := rfl
  cases hDisp : GovernanceModule.dispatch ACC_MEM_LO b.sPre with
  | err _ _ =>
    unfold govOk at hOk
    rw [← hS, hDisp] at hOk
    exact Bool.noConfusion hOk
  | ok u sPost =>
    cases u
    have hCommit :
        runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix =
          commitTx c ms sg sPost := by
      unfold runGov executeChainTxn
      dsimp only
      rw [← hS, hDisp]
    have hUnlRun : handleUnlockVoteCoins ACC_MEM_LO b.sPre = .ok () sPost := by
      rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hDisp
      exact hDisp
    unfold handleUnlockVoteCoins at hUnlRun
    obtain ⟨args, mid, hPre, hCpi⟩ := (bind_ok_iff ..).mp hUnlRun
    obtain ⟨⟨dec, hRet⟩, F⟩ := unlockPrefix_facts hB hPre
    rw [hRet] at hCpi
    dsimp only at hCpi
    have hNd := slot_nonDup_all (pid := pid) hB
    have hF0 : SlotFacts b 0 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨0, by simp [ms]⟩)
    have hF1 : SlotFacts b 1 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨1, by simp [ms]⟩)
    have hF3 : SlotFacts b 3 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨3, by simp [ms]⟩)
    have hF4 : SlotFacts b 4 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨4, by simp [ms]⟩)
    have hF5 : SlotFacts b 5 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨5, by simp [ms]⟩)
    have hF6 : SlotFacts b 6 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨6, by simp [ms]⟩)
    have hF7 : SlotFacts b 7 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨7, by simp [ms]⟩)
    have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave pid
    have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
    have hAccKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
    have hAccOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
    have hAccLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
    have hAccLenOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hIsDup : ∀ (j : Nat) (hj : j < ms.length),
        ((txAccSpecs c ms sg)[j]'(txAcc_len hj)).isDup = false :=
      fun _ hj => slot_isDup_false (pid := pid) hB hj
    have hSlotLo : ∀ (j : Nat) (hj : j < ms.length), ACC_MEM_LO.toNat ≤ (b.slotPtr j).toNat :=
      fun j hj => (b.slot_info (hNd ⟨j, hj⟩)).1
    have hSlotDisj : ∀ (j k : Nat) (hj : j < ms.length) (hk : k < ms.length), j ≠ k →
        ∀ x : Ptr, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size + 10240 →
          (b.slotPtr k).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr k).toNat + 88 + (b.acct ⟨k, hk⟩).data.size + 10240 → False := by
      intro j k hj hk hne x hJ1 hJ2 hK1 hK2
      have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1 hj hk hne
        (hIsDup j hj) (hIsDup k hk)
      change ((b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr k).toNat ∨
        (b.slotPtr k).toNat + 88 + (b.acct ⟨k, hk⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr j).toNat) at hDj
      rcases hDj with h1 | h2
      · omega
      · omega
    have hMidSlot : ∀ (j : Nat) (hj : j < ms.length), j ≠ 1 →
        ∀ x, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
          mid.mem x = b.sPre.mem x := by
      intro j hj hne x hxLo hxHi
      refine F.memOutside x (Nat.le_trans (hSlotLo j hj) hxLo) ?_
      change ¬ inSpan (AccountView.dataPtr (b.slotPtr 1) + 72) 8 x
      intro hIn1
      unfold inSpan at hIn1
      have hDp1 : (AccountView.dataPtr (b.slotPtr 1) + 72).toNat = (b.slotPtr 1).toNat + 160 := by
        unfold AccountView.dataPtr
        have := hF1.fits
        have h72 : (72 : UInt64).toNat = 72 := rfl
        have hA : (b.slotPtr 1 + ABI.accDataOffset).toNat = (b.slotPtr 1).toNat + 88 := by
          rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.toNat_add, hA, h72, Nat.mod_eq_of_lt (by omega)]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hEscS : (b.acct ⟨1, by simp [ms]⟩).data.size = 88 := F.escSz
      exact hSlotDisj j 1 hj (by simp [ms]) hne x hxLo (by omega) (by omega) (by omega)
    have hTokId : accKey mid (b.slotPtr 7) = splTokenProgId :=
      (slot_pubkey_eq (off := ABI.accKeyOffset) (by
        have := hF7.fits
        omega) (by omega) (hMidSlot 7 (by simp [ms]) (by decide))).trans (hF7.key.trans F.tokKey)
    have hKey0Mid : readPubkey mid (AccountView.keyPtr (b.slotPtr 0)) = realm.key :=
      (slot_pubkey_eq (off := ABI.accKeyOffset) (by
        have := hF0.fits
        omega) (by omega) (hMidSlot 0 (by simp [ms]) (by decide))).trans hF0.key
    have hKey3Mid : accKey mid (b.slotPtr 3) = ownerTok.key :=
      (slot_pubkey_eq (off := ABI.accKeyOffset) (by
        have := hF3.fits
        omega) (by omega) (hMidSlot 3 (by simp [ms]) (by decide))).trans hF3.key
    have hKey4Mid : accKey mid (b.slotPtr 4) = mint.key :=
      (slot_pubkey_eq (off := ABI.accKeyOffset) (by
        have := hF4.fits
        omega) (by omega) (hMidSlot 4 (by simp [ms]) (by decide))).trans hF4.key
    have hKey5Mid : accKey mid (b.slotPtr 5) = vault.key :=
      (slot_pubkey_eq (off := ABI.accKeyOffset) (by
        have := hF5.fits
        omega) (by omega) (hMidSlot 5 (by simp [ms]) (by decide))).trans hF5.key
    have hKey6Mid : accKey mid (b.slotPtr 6) = escAuth.key :=
      (slot_pubkey_eq (off := ABI.accKeyOffset) (by
        have := hF6.fits
        omega) (by omega) (hMidSlot 6 (by simp [ms]) (by decide))).trans hF6.key
    have hDistinct : accKey mid (b.slotPtr 5) ≠ accKey mid (b.slotPtr 3) := by
      rw [hKey5Mid, hKey3Mid]
      have hNdMs := hB.2
      simp only [ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNdMs
      exact Ne.symm hNdMs.2.2.2.1.2.1
    have hLen3Mid : mid.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) :=
      slot_u64_eq (off := ABI.accDataLenOffset) (by
        have := hF3.fits
        omega) (by omega) (hMidSlot 3 (by simp [ms]) (by decide))
    have hLen5Mid : mid.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr 5 + ABI.accDataLenOffset) :=
      slot_u64_eq (off := ABI.accDataLenOffset) (by
        have := hF5.fits
        omega) (by omega) (hMidSlot 5 (by simp [ms]) (by decide))
    have hDisj53 : spansDisjoint (b.slotPtr 5) 253 (b.slotPtr 3) 253 := by
      unfold spansDisjoint
      have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1
        (by simp [ms] : 5 < ms.length) (by simp [ms] : 3 < ms.length) (by decide)
        (hIsDup 5 (by simp [ms])) (hIsDup 3 (by simp [ms]))
      change ((b.slotPtr 5).toNat + 88 + (b.acct ⟨5, by simp [ms]⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 3).toNat ∨
        (b.slotPtr 3).toNat + 88 + (b.acct ⟨3, by simp [ms]⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 5).toNat) at hDj
      have : (253 : UInt64).toNat = 253 := rfl
      rcases hDj with h1 | h2
      · exact .inl (by omega)
      · exact .inr (by omega)
    have hMintNW : (b.slotPtr 4).toNat + 170 < 2 ^ 64 := by
      have := hF4.fits
      omega
    have hSeedLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 0)).toNat := by
      unfold AccountView.keyPtr
      have := hF0.fits
      have h0 := hSlotLo 0 (by simp [ms])
      rw [UInt64.toNat_add, hAccKeyOff, Nat.mod_eq_of_lt (by omega)]
      omega
    have hSeedNW : (AccountView.keyPtr (b.slotPtr 0)).toNat + 32 < 2 ^ 64 := by
      unfold AccountView.keyPtr
      have := hF0.fits
      rw [UInt64.toNat_add, hAccKeyOff, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨_, _, _, _, hDebit, hCredit, hSrcAmt, hDstAmt, hSrcOwnPost, hDstOwnPost,
      hSrcLenPost, hDstLenPost, _, _, hSrcAuthMid, hSrcSplOwnPost, hDstSplOwnPost,
      hSrcStPost, hDstStPost, hSrcNatPost, hDstNatPost, _, hDstDelPost, hSrcDelPost,
      hSrcWr, hDstWr, hPdaRaw, hCpiFrame, _, _, _, hSrcLenMid, _, _, _, hLamSpec⟩ :=
      SplTokenSpecs.tokenTransferCheckedSigned_general_ok_spec hPol F.cpiHandler F.spLo F.spHi
        (hSlotLo 7 (by simp [ms])) (by
          have := hF7.fits
          omega) hTokId
        (hSlotLo 5 (by simp [ms])) (by
          change (b.slotPtr 5).toNat + 88 +
            (mid.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
          rw [hLen5Mid, hF5.dataLen]
          have hF5Fits : (b.slotPtr 5).toNat + 88 + (c.acctOrEmpty vault.key).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hF5.fits
          have hLt := acct_size_lt_pow64 hB.1 (m := vault) (by simp [ms])
          change (b.slotPtr 5).toNat + 88 +
            (UInt64.ofNat (c.acctOrEmpty vault.key).data.size).toNat + 10240 < 2 ^ 64
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
          omega)
        (hSlotLo 3 (by simp [ms])) (by
          change (b.slotPtr 3).toNat + 88 +
            (mid.readU64 (b.slotPtr 3 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
          rw [hLen3Mid, hF3.dataLen]
          have hF3Fits : (b.slotPtr 3).toNat + 88 + (c.acctOrEmpty ownerTok.key).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hF3.fits
          have hLt := acct_size_lt_pow64 hB.1 (m := ownerTok) (by simp [ms])
          change (b.slotPtr 3).toNat + 88 +
            (UInt64.ofNat (c.acctOrEmpty ownerTok.key).data.size).toNat + 10240 < 2 ^ 64
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
          omega)
        (hSlotLo 4 (by simp [ms])) hMintNW
        (hSlotLo 6 (by simp [ms])) (by
          have := hF6.fits
          omega)
        hSeedLo hSeedNW hDistinct hDisj53 hCpi
    have hVaultSz : (c.acctOrEmpty vault.key).data.size = 165 := by
      have hU : UInt64.ofNat (c.acctOrEmpty vault.key).data.size = 165 :=
        hF5.dataLen.symm.trans (hLen5Mid.symm.trans hSrcLenMid)
      have hLt := acct_size_lt_pow64 hB.1 (m := vault) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hSrcBalMid : splBalance mid (b.slotPtr 5) = (c.acctOrEmpty vault.key).splAmount := by
      have hAdd : AccountView.dataPtr (b.slotPtr 5) + 64 = b.slotPtr 5 + 152 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hEq : splBalance mid (b.slotPtr 5) = splBalance b.sPre (b.slotPtr 5) := by
        unfold splBalance
        rw [hAdd]
        exact slot_u64_eq (off := 152) (by
          have := hF5.fits
          omega) (by
          have : (152 : UInt64).toNat = 152 := rfl
          change (152 : UInt64).toNat + 8 ≤ 88 + (c.acctOrEmpty vault.key).data.size
          omega) (hMidSlot 5 (by simp [ms]) (by decide))
      exact hEq.trans (hF5.splAmount (by
        change 72 ≤ (c.acctOrEmpty vault.key).data.size
        omega))
    have hDstBalMid : splBalance mid (b.slotPtr 3) = (c.acctOrEmpty ownerTok.key).splAmount := by
      have hAdd : AccountView.dataPtr (b.slotPtr 3) + 64 = b.slotPtr 3 + 152 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hOt165 : (c.acctOrEmpty ownerTok.key).data.size = 165 := F.otSz
      have hEq : splBalance mid (b.slotPtr 3) = splBalance b.sPre (b.slotPtr 3) := by
        unfold splBalance
        rw [hAdd]
        exact slot_u64_eq (off := 152) (by
          have := hF3.fits
          omega) (by
          have : (152 : UInt64).toNat = 152 := rfl
          change (152 : UInt64).toNat + 8 ≤ 88 + (c.acctOrEmpty ownerTok.key).data.size
          omega) (hMidSlot 3 (by simp [ms]) (by decide))
      exact hEq.trans (hF3.splAmount (by
        change 72 ≤ (c.acctOrEmpty ownerTok.key).data.size
        omega))
    have hSrcOwnMid : splOwner mid (b.slotPtr 5) = (c.acctOrEmpty vault.key).splOwner := by
      have hA : AccountView.dataPtr (b.slotPtr 5) + SPL_TOKEN_OWNER_OFF = b.slotPtr 5 + 120 := by
        unfold AccountView.dataPtr ABI.accDataOffset SPL_TOKEN_OWNER_OFF
        rw [UInt64.add_assoc]
        rfl
      have hEq : splOwner mid (b.slotPtr 5) = splOwner b.sPre (b.slotPtr 5) := by
        unfold splOwner
        rw [hA]
        exact slot_pubkey_eq (off := 120) (by
          have := hF5.fits
          omega) (by
          have : (120 : UInt64).toNat = 120 := rfl
          change (120 : UInt64).toNat + 32 ≤ 88 + (c.acctOrEmpty vault.key).data.size
          omega) (hMidSlot 5 (by simp [ms]) (by decide))
      exact hEq.trans (hF5.readPubkey 32 (by
        change 64 ≤ (c.acctOrEmpty vault.key).data.size
        omega))
    have hDstOwnMid : splOwner mid (b.slotPtr 3) = (c.acctOrEmpty ownerTok.key).splOwner := by
      have hA : AccountView.dataPtr (b.slotPtr 3) + SPL_TOKEN_OWNER_OFF = b.slotPtr 3 + 120 := by
        unfold AccountView.dataPtr ABI.accDataOffset SPL_TOKEN_OWNER_OFF
        rw [UInt64.add_assoc]
        rfl
      have hOt165 : (c.acctOrEmpty ownerTok.key).data.size = 165 := F.otSz
      have hEq : splOwner mid (b.slotPtr 3) = splOwner b.sPre (b.slotPtr 3) := by
        unfold splOwner
        rw [hA]
        exact slot_pubkey_eq (off := 120) (by
          have := hF3.fits
          omega) (by
          have : (120 : UInt64).toNat = 120 := rfl
          change (120 : UInt64).toNat + 32 ≤ 88 + (c.acctOrEmpty ownerTok.key).data.size
          omega) (hMidSlot 3 (by simp [ms]) (by decide))
      exact hEq.trans (hF3.readPubkey 32 (by
        change 64 ≤ (c.acctOrEmpty ownerTok.key).data.size
        omega))
    have hSrcDelMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 5) + 72) =
        (c.acctOrEmpty vault.key).splDelegateOpt := by
      have hA : AccountView.dataPtr (b.slotPtr 5) + 72 = b.slotPtr 5 + 160 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hEq : mid.readU32 (AccountView.dataPtr (b.slotPtr 5) + 72) =
          b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 5) + 72) := by
        rw [hA]
        exact slot_u32_eq (off := 160) (by
          have := hF5.fits
          omega) (by
          have : (160 : UInt64).toNat = 160 := rfl
          change (160 : UInt64).toNat + 4 ≤ 88 + (c.acctOrEmpty vault.key).data.size
          omega) (hMidSlot 5 (by simp [ms]) (by decide))
      exact hEq.trans (hF5.readU32 72 (by
        change 76 ≤ (c.acctOrEmpty vault.key).data.size
        omega))
    have hDstDelMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 72) =
        (c.acctOrEmpty ownerTok.key).splDelegateOpt := by
      have hA : AccountView.dataPtr (b.slotPtr 3) + 72 = b.slotPtr 3 + 160 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hOt165 : (c.acctOrEmpty ownerTok.key).data.size = 165 := F.otSz
      have hEq : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 72) =
          b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 72) := by
        rw [hA]
        exact slot_u32_eq (off := 160) (by
          have := hF3.fits
          omega) (by
          have : (160 : UInt64).toNat = 160 := rfl
          change (160 : UInt64).toNat + 4 ≤ 88 + (c.acctOrEmpty ownerTok.key).data.size
          omega) (hMidSlot 3 (by simp [ms]) (by decide))
      exact hEq.trans (hF3.readU32 72 (by
        change 76 ≤ (c.acctOrEmpty ownerTok.key).data.size
        omega))
    have hSrcNatMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 5) + 109) =
        (c.acctOrEmpty vault.key).splIsNative := by
      have hA : AccountView.dataPtr (b.slotPtr 5) + 109 = b.slotPtr 5 + 197 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hEq : mid.readU32 (AccountView.dataPtr (b.slotPtr 5) + 109) =
          b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 5) + 109) := by
        rw [hA]
        exact slot_u32_eq (off := 197) (by
          have := hF5.fits
          omega) (by
          have : (197 : UInt64).toNat = 197 := rfl
          change (197 : UInt64).toNat + 4 ≤ 88 + (c.acctOrEmpty vault.key).data.size
          omega) (hMidSlot 5 (by simp [ms]) (by decide))
      exact hEq.trans (hF5.readU32 109 (by
        change 113 ≤ (c.acctOrEmpty vault.key).data.size
        omega))
    have hDstNatMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) =
        (c.acctOrEmpty ownerTok.key).splIsNative := by
      have hA : AccountView.dataPtr (b.slotPtr 3) + 109 = b.slotPtr 3 + 197 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hOt165 : (c.acctOrEmpty ownerTok.key).data.size = 165 := F.otSz
      have hEq : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) =
          b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) := by
        rw [hA]
        exact slot_u32_eq (off := 197) (by
          have := hF3.fits
          omega) (by
          have : (197 : UInt64).toNat = 197 := rfl
          change (197 : UInt64).toNat + 4 ≤ 88 + (c.acctOrEmpty ownerTok.key).data.size
          omega) (hMidSlot 3 (by simp [ms]) (by decide))
      exact hEq.trans (hF3.readU32 109 (by
        change 113 ≤ (c.acctOrEmpty ownerTok.key).data.size
        omega))
    have hPostOut53 : ∀ (j : Nat) (hj : j < ms.length), j ≠ 5 → j ≠ 3 →
        ∀ x, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
          sPost.mem x = mid.mem x := by
      intro j hj hne5 hne3 x hxLo hxHi
      refine hCpiFrame x (Nat.le_trans (hSlotLo j hj) hxLo) ?_
      intro hFp
      unfold SplTransferFootprintGen at hFp
      have hDp5 : (AccountView.dataPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 88 := by
        unfold AccountView.dataPtr
        have := hF5.fits
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hDp3 : (AccountView.dataPtr (b.slotPtr 3)).toNat = (b.slotPtr 3).toNat + 88 := by
        unfold AccountView.dataPtr
        have := hF3.fits
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hS5 : (b.acct ⟨5, by simp [ms]⟩).data.size = 165 := hVaultSz
      have hS3 : (b.acct ⟨3, by simp [ms]⟩).data.size = 165 := F.otSz
      rcases hFp with h1 | h2 | h3 | h4
      · unfold inSpan at h1
        have := hF5.fits
        have hP5 : (AccountView.dataPtr (b.slotPtr 5) + 64).toNat = (b.slotPtr 5).toNat + 152 := by
          have h64 : (64 : UInt64).toNat = 64 := rfl
          rw [UInt64.toNat_add, hDp5, h64, Nat.mod_eq_of_lt (by omega)]
        have : (65 : UInt64).toNat = 65 := rfl
        exact hSlotDisj j 5 hj (by simp [ms]) hne5 x hxLo (by omega) (by omega) (by omega)
      · unfold inSpan at h2
        have := hF3.fits
        have hP3 : (AccountView.dataPtr (b.slotPtr 3) + 64).toNat = (b.slotPtr 3).toNat + 152 := by
          have h64 : (64 : UInt64).toNat = 64 := rfl
          rw [UInt64.toNat_add, hDp3, h64, Nat.mod_eq_of_lt (by omega)]
        have : (8 : UInt64).toNat = 8 := rfl
        exact hSlotDisj j 3 hj (by simp [ms]) hne3 x hxLo (by omega) (by omega) (by omega)
      · unfold inSpan at h3
        have := hF5.fits
        have hL5 : (b.slotPtr 5 + ABI.accLamportsOffset).toNat = (b.slotPtr 5).toNat + 72 := by
          rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
        have : (8 : UInt64).toNat = 8 := rfl
        exact hSlotDisj j 5 hj (by simp [ms]) hne5 x hxLo (by omega) (by omega) (by omega)
      · unfold inSpan at h4
        have := hF3.fits
        have hL3 : (b.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.slotPtr 3).toNat + 72 := by
          rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
        have : (8 : UInt64).toNat = 8 := rfl
        exact hSlotDisj j 3 hj (by simp [ms]) hne3 x hxLo (by omega) (by omega) (by omega)
    have hEscS : (b.acct ⟨1, by simp [ms]⟩).data.size = 88 := F.escSz
    have hEscPost : ∀ x, (b.slotPtr 1).toNat ≤ x.toNat →
        x.toNat < (b.slotPtr 1).toNat + 88 + 88 → sPost.mem x = mid.mem x :=
      fun x h1 h2 => hPostOut53 1 (by simp [ms]) (by decide) (by decide) x h1 (by omega)
    have hEscNotAmt : ∀ x, (b.slotPtr 1).toNat ≤ x.toNat →
        x.toNat < (b.slotPtr 1).toNat + 88 + 88 →
        (x.toNat < (b.slotPtr 1).toNat + 160 ∨ (b.slotPtr 1).toNat + 168 ≤ x.toNat) →
        sPost.mem x = b.sPre.mem x := by
      intro x h1 h2 hOut
      have hStep1 := hEscPost x h1 h2
      have hStep2 := F.memOutside x (Nat.le_trans (hSlotLo 1 (by simp [ms])) h1) (by
        change ¬ inSpan (AccountView.dataPtr (b.slotPtr 1) + 72) 8 x
        intro hIn
        unfold inSpan at hIn
        have hDp1 : (AccountView.dataPtr (b.slotPtr 1) + 72).toNat = (b.slotPtr 1).toNat + 160 := by
          unfold AccountView.dataPtr
          have := hF1.fits
          have h72 : (72 : UInt64).toNat = 72 := rfl
          have hA : (b.slotPtr 1 + ABI.accDataOffset).toNat = (b.slotPtr 1).toNat + 88 := by
            rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
          rw [UInt64.toNat_add, hA, h72, Nat.mod_eq_of_lt (by omega)]
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega)
      exact hStep1.trans hStep2
    have hLam1 : sPost.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty escrow.key).lamports :=
      (slot_u64_eq (sz := 0) (off := ABI.accLamportsOffset) (by
        have := hF1.fits
        omega) (by omega)
        (fun x h1 h2 => hEscNotAmt x h1 (by omega) (.inl (by omega)))).trans hF1.lamports
    have hWr5 : metaIsWritable ms vault.key = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid hB.1 F.callerPriv
        (by simp [ms] : 5 < ms.length) (hIsDup 5 (by simp [ms]))).mp hSrcWr
    have hWr3 : metaIsWritable ms ownerTok.key = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid hB.1 F.callerPriv
        (by simp [ms] : 3 < ms.length) (hIsDup 3 (by simp [ms]))).mp hDstWr
    refine ⟨F.ixLen, F.ownerSig, F.amtPos, F.realmOwn, F.realmSz, F.realmMagic, F.realmVault,
      F.escOwn, F.escSz, F.escMagic, F.escRealm, F.escOwner, F.escLe, F.escUnlock,
      hVaultSz, F.otSz, ?_, ?_, ?_, ?_,
      hSrcBalMid ▸ hDebit, hDstBalMid ▸ hCredit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hSrcAuthMid with hOwn | hDel
      · exact .inl (hSrcOwnMid.symm.trans (hOwn.trans hKey6Mid))
      · exact .inr (hSrcDelMid.symm.trans hDel)
    · -- Off-curve PDA derivation when escAuth ∉ sg
      intro hNotSig
      have hNdMs := hB.2
      simp only [ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNdMs
      have hAllFalse : ∀ a ∈ [b.slotPtr 5, b.slotPtr 4, b.slotPtr 3, b.slotPtr 6],
          accKey mid a = accKey mid (b.slotPtr 6) → accCallerSigner mid a = false := by
        intro a ha hKeyEq
        rw [hKey6Mid] at hKeyEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact absurd (hKey5Mid.symm.trans hKeyEq) hNdMs.2.2.2.2.2.1.1
        · exact absurd (hKey4Mid.symm.trans hKeyEq) hNdMs.2.2.2.2.1.2.1
        · exact absurd (hKey3Mid.symm.trans hKeyEq) hNdMs.2.2.2.1.2.2.1
        · cases hSig6 : accCallerSigner mid (b.slotPtr 6) with
          | false => rfl
          | true =>
            have hIn := (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid hB.1 F.callerPriv
              (by simp [ms] : 6 < ms.length) (hIsDup 6 (by simp [ms]))).mp hSig6
            exact absurd hIn hNotSig
      have hRes := (hPdaRaw hAllFalse).1
      rwa [hKey0Mid, F.callerProg, hKey6Mid] at hRes
    · -- Escrow post-state when live (slot 1)
      intro hEscLam
      dsimp only
      rw [hCommit]
      have hLen1 : sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = VoteEscrow.size := by
        have hEq := slot_u64_eq (sz := 0) (off := ABI.accDataLenOffset) (by
          have := hF1.fits
          omega) (by omega)
          (fun x h1 h2 => hEscNotAmt x h1 (by omega) (.inl (by omega)))
        rw [hEq, hF1.dataLen]
        change UInt64.ofNat (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size
        rw [F.escSz]
        rfl
      have hOwn1 : readPubkey sPost (AccountView.ownerPtr (b.slotPtr 1)) = pid :=
        (slot_pubkey_eq (sz := 0) (off := ABI.accOwnerOffset) (by
          have := hF1.fits
          omega) (by omega)
          (fun x h1 h2 => hEscNotAmt x h1 (by omega) (.inl (by omega)))).trans (hF1.owner.trans F.escOwn)
      have hC1 : WritableSlotCommit c ms sg sPost 1 (by simp [ms]) := by
        refine commit_writable_slot (by simp [ms]) (hIsDup 1 (by simp [ms])) F.escWr ?_
        change sPost.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) ≠ 0
        rw [hLam1]
        exact hEscLam
      have hSv1 := hF1.spanValid (w := 88) (Nat.le_of_eq F.escSz.symm)
      have hL1Nat : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accDataLenOffset)).toNat = 88 := by
        change (sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset)).toNat = 88
        rw [hLen1]
        rfl
      have hNW1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1)).toNat +
          (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
        rw [hL1Nat]
        exact hSv1.2
      have hEscPostFits : (b.slotPtr 1).toNat + 88 + 88 < 2 ^ 64 := by
        have := hF1.fits
        omega
      refine ⟨_, hC1.lookup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hO := hC1.owner
        rw [hC1.acct] at hO
        exact hO.trans hOwn1
      · have hSz := hC1.size
        rw [hC1.acct] at hSz
        exact hSz.trans hL1Nat
      · have hL := hC1.lamports
        rw [hC1.acct] at hL
        exact hL.symm ▸ (hLam1.symm ▸ hEscLam)
      · have hR := hC1.readU32 0 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadU32 _ 0 = GOV_ESCROW_MAGIC
        rw [hR]
        rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, UInt64.add_zero]
        change sPost.readU32 (AccountView.dataPtr (b.slotPtr 1)) = GOV_ESCROW_MAGIC
        have hEq : sPost.readU32 (AccountView.dataPtr (b.slotPtr 1)) =
            b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 1)) := by
          have hDp1 : (AccountView.dataPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 88 := by
            unfold AccountView.dataPtr
            rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
          have hStep : ∀ k : Nat, k < 4 →
              sPost.mem (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat k) =
                b.sPre.mem (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat k) := by
            intro k hk
            have hP : (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat k).toNat = (b.slotPtr 1).toNat + 88 + k := by
              rw [UInt64.toNat_add, hDp1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            exact hEscNotAmt _ (by omega) (by omega) (.inl (by omega))
          exact mem_eq_u32 (hEscNotAmt _ (by omega) (by omega) (.inl (by omega)))
            (hStep 1 (by decide)) (hStep 2 (by decide)) (hStep 3 (by decide))
        have hR0 := hF1.readU32 0 (by
          change 4 ≤ (c.acctOrEmpty escrow.key).data.size
          rw [F.escSz]
          decide)
        simp only [UInt64.add_zero] at hR0
        exact hEq.trans (hR0.trans F.escMagic)
      · have hR := hC1.readPubkey 8 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadPubkey _ 8 = realm.key
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 8 = b.slotPtr 1 + 96 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : readPubkey sPost (AccountView.dataPtr (b.slotPtr 1) + 8) =
            readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + 8) := by
          rw [hA]
          exact mem_eq_pubkey_span (by
            have : (96 : UInt64).toNat = 96 := rfl
            rw [UInt64.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
            omega) (fun x hx => by
              unfold inSpan at hx
              have h96 : (96 : UInt64).toNat = 96 := rfl
              have h32 : (32 : UInt64).toNat = 32 := rfl
              have hA1 : (b.slotPtr 1 + 96).toNat = (b.slotPtr 1).toNat + 96 := by
                rw [UInt64.toNat_add, h96, Nat.mod_eq_of_lt (by omega)]
              exact hEscNotAmt x (by omega) (by omega) (.inl (by omega)))
        exact hEq.trans ((hF1.readPubkey 8 (by
          change 40 ≤ (c.acctOrEmpty escrow.key).data.size
          rw [F.escSz]
          decide)).trans F.escRealm)
      · have hR := hC1.readPubkey 40 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadPubkey _ 40 = owner.key
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 40 = b.slotPtr 1 + 128 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : readPubkey sPost (AccountView.dataPtr (b.slotPtr 1) + 40) =
            readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + 40) := by
          rw [hA]
          exact mem_eq_pubkey_span (by
            have : (128 : UInt64).toNat = 128 := rfl
            rw [UInt64.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
            omega) (fun x hx => by
              unfold inSpan at hx
              have h128 : (128 : UInt64).toNat = 128 := rfl
              have h32 : (32 : UInt64).toNat = 32 := rfl
              have hA1 : (b.slotPtr 1 + 128).toNat = (b.slotPtr 1).toNat + 128 := by
                rw [UInt64.toNat_add, h128, Nat.mod_eq_of_lt (by omega)]
              exact hEscNotAmt x (by omega) (by omega) (.inl (by omega)))
        exact hEq.trans ((hF1.readPubkey 40 (by
          change 72 ≤ (c.acctOrEmpty escrow.key).data.size
          rw [F.escSz]
          decide)).trans F.escOwner)
      · have hR := hC1.readU64 80 (by omega) (by
          have := hSv1.2
          have : (88 : UInt64).toNat = 88 := rfl
          change (AccountView.dataPtr (b.slotPtr 1)).toNat + 80 + 8 ≤ 2 ^ 64
          omega)
        rw [hC1.acct] at hR
        change byteArrayReadU64 _ 80 = _
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 80 = b.slotPtr 1 + 168 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : sPost.readU64 (AccountView.dataPtr (b.slotPtr 1) + 80) =
            b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + 80) := by
          rw [hA]
          exact mem_eq_u64_span (by
            have : (168 : UInt64).toNat = 168 := rfl
            rw [UInt64.toNat_add, this, Nat.mod_eq_of_lt (by omega)]
            omega) (fun x hx => by
              unfold inSpan at hx
              have h168 : (168 : UInt64).toNat = 168 := rfl
              have h8 : (8 : UInt64).toNat = 8 := rfl
              have hA1 : (b.slotPtr 1 + 168).toNat = (b.slotPtr 1).toNat + 168 := by
                rw [UInt64.toNat_add, h168, Nat.mod_eq_of_lt (by omega)]
              exact hEscNotAmt x (by omega) (by omega) (.inr (by omega)))
        exact hEq.trans (hF1.readU64 80 (by
          change 88 ≤ (c.acctOrEmpty escrow.key).data.size
          rw [F.escSz]
          decide))
      · have hR := hC1.readU64 72 (by omega) (by
          have := hSv1.2
          have : (88 : UInt64).toNat = 88 := rfl
          change (AccountView.dataPtr (b.slotPtr 1)).toNat + 72 + 8 ≤ 2 ^ 64
          omega)
        rw [hC1.acct] at hR
        change byteArrayReadU64 _ 72 = _
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 72 = b.slotPtr 1 + 160 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : sPost.readU64 (AccountView.dataPtr (b.slotPtr 1) + 72) =
            mid.readU64 (AccountView.dataPtr (b.slotPtr 1) + 72) := by
          rw [hA]
          exact slot_u64_eq (sz := 88) (off := 160) hEscPostFits (by decide) hEscPost
        exact hEq.trans F.midAmt
    · -- Escrow reaped if 0 lamports
      intro hLamZ
      dsimp only
      rw [hCommit]
      exact commitTx_slot_reaped c ms sg sPost F.escWr (by simp [ms] : 1 < ms.length)
        rfl (hIsDup 1 (by simp [ms])) (hLam1.trans hLamZ)
    · intro v' hAt
      rw [hCommit] at hAt
      exact commit_spl_post_size (j := 5) hB (by simp [ms]) hWr5 hSrcLenPost hAt
    · intro t' hAt
      rw [hCommit] at hAt
      exact commit_spl_post_size (j := 3) hB (by simp [ms]) hWr3 hDstLenPost hAt
    · -- Non-native live vault survives with exact debit and all SPL fields preserved
      intro hNonNat hVLam
      dsimp only
      rw [hCommit]
      have hLam5Mid : mid.readU64 (b.slotPtr 5 + ABI.accLamportsOffset) =
          (c.acctOrEmpty vault.key).lamports :=
        (slot_u64_eq (off := ABI.accLamportsOffset) (by
          have := hF5.fits
          omega) (by omega) (hMidSlot 5 (by simp [ms]) (by decide))).trans hF5.lamports
      have hLam5Post : sPost.readU64 (b.slotPtr 5 + ABI.accLamportsOffset) ≠ 0 := by
        unfold SplTransferLamports TransferLamports at hLamSpec
        rw [hSrcNatMid, hNonNat] at hLamSpec
        simp only [↓reduceIte, Nat.add_zero] at hLamSpec
        intro hZ
        have h0 : (sPost.readU64 (b.slotPtr 5 + ABI.accLamportsOffset)).toNat = 0 :=
          congrArg UInt64.toNat hZ
        have hM : (mid.readU64 (b.slotPtr 5 + ABI.accLamportsOffset)).toNat =
            (c.acctOrEmpty vault.key).lamports.toNat := congrArg UInt64.toNat hLam5Mid
        have hNat : (c.acctOrEmpty vault.key).lamports.toNat = 0 := by omega
        exact hVLam (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat))
      have hC5 : WritableSlotCommit c ms sg sPost 5 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 5 (by simp [ms])) hWr5 hLam5Post
      obtain ⟨v', hLk, hO', hSz', hAmt', hSplO', hDel', hNat', hSt', hLam'⟩ :=
        commit_spl_slot_facts hB (by simp [ms]) hF5 hVaultSz hC5 hLam5Post hSrcOwnPost hSrcLenPost
      exact ⟨v', hLk, hO', hSz',
        hAmt'.trans (hSrcAmt.trans (congrArg (· - byteArrayReadU64 ix 1) hSrcBalMid)),
        hSplO'.trans (hSrcSplOwnPost.trans hSrcOwnMid),
        fun hD0 => hDel'.trans (hSrcDelPost (hSrcDelMid.trans hD0)),
        hNat'.trans (hSrcNatPost.trans (hSrcNatMid.trans hNonNat)),
        hSt'.trans hSrcStPost, hLam'⟩
    · -- Live ownerTok survives with exact credit and all SPL fields preserved
      intro hOtLam
      dsimp only
      rw [hCommit]
      have hLam3Mid : mid.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) =
          (c.acctOrEmpty ownerTok.key).lamports :=
        (slot_u64_eq (off := ABI.accLamportsOffset) (by
          have := hF3.fits
          omega) (by omega) (hMidSlot 3 (by simp [ms]) (by decide))).trans hF3.lamports
      have hLam3Post : sPost.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 := by
        unfold SplTransferLamports TransferLamports at hLamSpec
        intro hZ
        have h0 : (sPost.readU64 (b.slotPtr 3 + ABI.accLamportsOffset)).toNat = 0 :=
          congrArg UInt64.toNat hZ
        have hM : (mid.readU64 (b.slotPtr 3 + ABI.accLamportsOffset)).toNat =
            (c.acctOrEmpty ownerTok.key).lamports.toNat := congrArg UInt64.toNat hLam3Mid
        have hNat : (c.acctOrEmpty ownerTok.key).lamports.toNat = 0 := by omega
        exact hOtLam (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat))
      have hC3 : WritableSlotCommit c ms sg sPost 3 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 3 (by simp [ms])) hWr3 hLam3Post
      obtain ⟨t', hLk, hO', hSz', hAmt', hSplO', hDel', hNat', hSt', hLam'⟩ :=
        commit_spl_slot_facts hB (by simp [ms]) hF3 F.otSz hC3 hLam3Post hDstOwnPost hDstLenPost
      exact ⟨t', hLk, hO', hSz',
        hAmt'.trans (hDstAmt.trans (congrArg (· + byteArrayReadU64 ix 1) hDstBalMid)),
        hSplO'.trans (hDstSplOwnPost.trans hDstOwnMid),
        hDel'.trans (hDstDelPost.trans hDstDelMid),
        hNat'.trans (hDstNatPost.trans hDstNatMid),
        hSt'.trans hDstStPost, hLam'⟩
    · -- All other accounts unchanged or reaped (only if lamports = 0)
      intro k hNeE hNeV hNeOT
      dsimp only
      rw [hCommit]
      refine commit_slot_frame (pid := pid) (sPost := sPost) hB (fun j hj hk y hy1 hy2 => ?_)
      have hj1 : j ≠ 1 := fun hEq => by
        subst hEq
        exact hNeE hk.symm
      have hj3 : j ≠ 3 := fun hEq => by
        subst hEq
        exact hNeOT hk.symm
      have hj5 : j ≠ 5 := fun hEq => by
        subst hEq
        exact hNeV hk.symm
      change (b.slotPtr j).toNat + 40 ≤ y.toNat at hy1
      have hSzEq : (c.acctOrEmpty k).data.size = (b.acct ⟨j, hj⟩).data.size := by
        change (c.acctOrEmpty k).data.size = (c.acctOrEmpty (ms[j]'hj).key).data.size
        rw [hk]
      change y.toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size at hy2
      exact (hPostOut53 j hj hj5 hj3 y (by omega) (by omega)).trans
        (hMidSlot j hj hj1 y (by omega) (by omega))
    · -- The vault keeps its close-authority option
      intro hNonNat hVLam v' hAt
      rw [hCommit] at hAt
      have hF5Fit := hF5.fits
      have h165 : (c.acctOrEmpty vault.key).data.size = 165 := hVaultSz
      have hS5 : (b.acct ⟨5, by simp [ms]⟩).data.size = 165 := hVaultSz
      have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
      have hAccLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
      have hDp3 : (AccountView.dataPtr (b.slotPtr 3)).toNat = (b.slotPtr 3).toNat + 88 := by
        unfold AccountView.dataPtr
        have := hF3.fits
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hDp5 : (AccountView.dataPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 88 := by
        unfold AccountView.dataPtr
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have h129 : (129 : UInt64).toNat = 129 := rfl
      have h64 : (64 : UInt64).toNat = 64 := rfl
      have hP129 : (AccountView.dataPtr (b.slotPtr 5) + 129).toNat = (b.slotPtr 5).toNat + 217 := by
        rw [UInt64.toNat_add, hDp5, h129, Nat.mod_eq_of_lt (by omega)]
      have hP3 : (AccountView.dataPtr (b.slotPtr 3) + 64).toNat = (b.slotPtr 3).toNat + 152 := by
        have := hF3.fits
        rw [UInt64.toNat_add, hDp3, h64, Nat.mod_eq_of_lt (by omega)]
      have hP5 : (AccountView.dataPtr (b.slotPtr 5) + 64).toNat = (b.slotPtr 5).toNat + 152 := by
        rw [UInt64.toNat_add, hDp5, h64, Nat.mod_eq_of_lt (by omega)]
      have hL3 : (b.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.slotPtr 3).toNat + 72 := by
        have := hF3.fits
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hL5 : (b.slotPtr 5 + ABI.accLamportsOffset).toNat = (b.slotPtr 5).toNat + 72 := by
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hCpi : sPost.readU32 (AccountView.dataPtr (b.slotPtr 5) + 129) =
          mid.readU32 (AccountView.dataPtr (b.slotPtr 5) + 129) := by
        refine u32_eq_of_mem4 (by omega) (fun x h1 h2 => ?_)
        refine hCpiFrame x (Nat.le_trans (hSlotLo 5 (by simp [ms])) (by omega)) ?_
        intro hFp
        unfold SplTransferFootprintGen at hFp
        rcases hFp with h1 | h2 | h3 | h4
        · unfold inSpan at h1
          have h65 : (65 : UInt64).toNat = 65 := rfl
          omega
        · unfold inSpan at h2
          have h8 : (8 : UInt64).toNat = 8 := rfl
          exact hSlotDisj 5 3 (by simp [ms]) (by simp [ms]) (by decide) x (by omega) (by omega) (by omega) (by omega)
        · unfold inSpan at h3
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega
        · unfold inSpan at h4
          have h8 : (8 : UInt64).toNat = 8 := rfl
          exact hSlotDisj 5 3 (by simp [ms]) (by simp [ms]) (by decide) x (by omega) (by omega) (by omega) (by omega)
      have hMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 5) + 129) =
          (c.acctOrEmpty vault.key).splCloseAuthOpt := by
        have hA : AccountView.dataPtr (b.slotPtr 5) + 129 = b.slotPtr 5 + 217 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : mid.readU32 (AccountView.dataPtr (b.slotPtr 5) + 129) =
            b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 5) + 129) := by
          rw [hA]
          exact slot_u32_eq (off := 217) (by omega) (by
            have : (217 : UInt64).toNat = 217 := rfl
            change (217 : UInt64).toNat + 4 ≤ 88 + (c.acctOrEmpty vault.key).data.size
            omega) (hMidSlot 5 (by simp [ms]) (by decide))
        exact hEq.trans (hF5.readU32 129 (by
          change 133 ≤ (c.acctOrEmpty vault.key).data.size
          omega))
      have hLam5Mid : mid.readU64 (b.slotPtr 5 + ABI.accLamportsOffset) =
          (c.acctOrEmpty vault.key).lamports :=
        (slot_u64_eq (off := ABI.accLamportsOffset) (by omega) (by omega)
          (hMidSlot 5 (by simp [ms]) (by decide))).trans hF5.lamports
      have hLam5Post : sPost.readU64 (b.slotPtr 5 + ABI.accLamportsOffset) ≠ 0 := by
        unfold SplTransferLamports TransferLamports at hLamSpec
        rw [hSrcNatMid, hNonNat] at hLamSpec
        simp only [↓reduceIte, Nat.add_zero] at hLamSpec
        intro hZ
        have h0 : (sPost.readU64 (b.slotPtr 5 + ABI.accLamportsOffset)).toNat = 0 :=
          congrArg UInt64.toNat hZ
        have hM : (mid.readU64 (b.slotPtr 5 + ABI.accLamportsOffset)).toNat =
            (c.acctOrEmpty vault.key).lamports.toNat := congrArg UInt64.toNat hLam5Mid
        have hNat : (c.acctOrEmpty vault.key).lamports.toNat = 0 := by omega
        exact hVLam (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat))
      have hC5 : WritableSlotCommit c ms sg sPost 5 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 5 (by simp [ms])) hWr5 hLam5Post
      obtain ⟨a', hLk, hCls⟩ :=
        commit_spl_slot_closeAuth hB (by simp [ms]) hF5 hVaultSz hC5 hSrcLenPost
      change (commitTx c ms sg sPost).accts vault.key = some a' at hLk
      rw [hLk] at hAt
      cases Option.some.inj hAt
      exact hCls.trans (hCpi.trans hMid)
    · -- The destination keeps its close-authority option
      intro hOtLam v' hAt
      rw [hCommit] at hAt
      have hF3Fit := hF3.fits
      have h165 : (c.acctOrEmpty ownerTok.key).data.size = 165 := F.otSz
      have hS5 : (b.acct ⟨3, by simp [ms]⟩).data.size = 165 := F.otSz
      have hAccDataOff : ABI.accDataOffset.toNat = 88 := rfl
      have hAccLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
      have hDp5 : (AccountView.dataPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 88 := by
        unfold AccountView.dataPtr
        have := hF5.fits
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hDp3 : (AccountView.dataPtr (b.slotPtr 3)).toNat = (b.slotPtr 3).toNat + 88 := by
        unfold AccountView.dataPtr
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have h129 : (129 : UInt64).toNat = 129 := rfl
      have h64 : (64 : UInt64).toNat = 64 := rfl
      have hP129 : (AccountView.dataPtr (b.slotPtr 3) + 129).toNat = (b.slotPtr 3).toNat + 217 := by
        rw [UInt64.toNat_add, hDp3, h129, Nat.mod_eq_of_lt (by omega)]
      have hP5 : (AccountView.dataPtr (b.slotPtr 5) + 64).toNat = (b.slotPtr 5).toNat + 152 := by
        have := hF5.fits
        rw [UInt64.toNat_add, hDp5, h64, Nat.mod_eq_of_lt (by omega)]
      have hP3 : (AccountView.dataPtr (b.slotPtr 3) + 64).toNat = (b.slotPtr 3).toNat + 152 := by
        rw [UInt64.toNat_add, hDp3, h64, Nat.mod_eq_of_lt (by omega)]
      have hL5 : (b.slotPtr 5 + ABI.accLamportsOffset).toNat = (b.slotPtr 5).toNat + 72 := by
        have := hF5.fits
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hL3 : (b.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.slotPtr 3).toNat + 72 := by
        rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
      have hCpi : sPost.readU32 (AccountView.dataPtr (b.slotPtr 3) + 129) =
          mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 129) := by
        refine u32_eq_of_mem4 (by omega) (fun x h1 h2 => ?_)
        refine hCpiFrame x (Nat.le_trans (hSlotLo 3 (by simp [ms])) (by omega)) ?_
        intro hFp
        unfold SplTransferFootprintGen at hFp
        rcases hFp with h1 | h2 | h3 | h4
        · unfold inSpan at h1
          have h65 : (65 : UInt64).toNat = 65 := rfl
          exact hSlotDisj 3 5 (by simp [ms]) (by simp [ms]) (by decide) x (by omega) (by omega) (by omega) (by omega)
        · unfold inSpan at h2
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega
        · unfold inSpan at h3
          have h8 : (8 : UInt64).toNat = 8 := rfl
          exact hSlotDisj 3 5 (by simp [ms]) (by simp [ms]) (by decide) x (by omega) (by omega) (by omega) (by omega)
        · unfold inSpan at h4
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega
      have hMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 129) =
          (c.acctOrEmpty ownerTok.key).splCloseAuthOpt := by
        have hA : AccountView.dataPtr (b.slotPtr 3) + 129 = b.slotPtr 3 + 217 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 129) =
            b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 129) := by
          rw [hA]
          exact slot_u32_eq (off := 217) (by omega) (by
            have : (217 : UInt64).toNat = 217 := rfl
            change (217 : UInt64).toNat + 4 ≤ 88 + (c.acctOrEmpty ownerTok.key).data.size
            omega) (hMidSlot 3 (by simp [ms]) (by decide))
        exact hEq.trans (hF3.readU32 129 (by
          change 133 ≤ (c.acctOrEmpty ownerTok.key).data.size
          omega))
      have hLam3Mid : mid.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) =
          (c.acctOrEmpty ownerTok.key).lamports :=
        (slot_u64_eq (off := ABI.accLamportsOffset) (by omega) (by omega)
          (hMidSlot 3 (by simp [ms]) (by decide))).trans hF3.lamports
      have hLam3Post : sPost.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 := by
        unfold SplTransferLamports TransferLamports at hLamSpec
        intro hZ
        have h0 : (sPost.readU64 (b.slotPtr 3 + ABI.accLamportsOffset)).toNat = 0 :=
          congrArg UInt64.toNat hZ
        have hM : (mid.readU64 (b.slotPtr 3 + ABI.accLamportsOffset)).toNat =
            (c.acctOrEmpty ownerTok.key).lamports.toNat := congrArg UInt64.toNat hLam3Mid
        have hNat : (c.acctOrEmpty ownerTok.key).lamports.toNat = 0 := by omega
        exact hOtLam (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat))
      have hC3 : WritableSlotCommit c ms sg sPost 3 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 3 (by simp [ms])) hWr3 hLam3Post
      obtain ⟨a', hLk, hCls⟩ :=
        commit_spl_slot_closeAuth hB (by simp [ms]) hF3 F.otSz hC3 hDstLenPost
      change (commitTx c ms sg sPost).accts ownerTok.key = some a' at hLk
      rw [hLk] at hAt
      cases Option.some.inj hAt
      exact hCls.trans (hCpi.trans hMid)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
