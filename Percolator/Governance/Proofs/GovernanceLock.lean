import Percolator.Governance.Proofs.GovernanceLockPrefix
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.TxCpiWallAuto

/-!
# Percolator.Governance.Proofs.GovernanceLock

Kernel-checked universal proof of `LockVoteCoinsExactCredit` (Op 1 exact escrow credit and exact
SPL `TransferChecked` `voterTok → vault` over REAL `Percolator.GovernanceModule.dispatch`), plus
reusable `LockStepFacts` for multi-op escrow ledger solvency and byte-mutation exclusivity.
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

/-! ### 1. Reusable Op 1 (`LockVoteCoins`) Post-Commit Step Facts -/

/-- Complete post-commit facts of any passing Op 1 (`LockVoteCoins`) transaction. -/
structure LockStepFacts (c : Chain) (pid : Pubkey)
    (realm escrow voter voterTok mint vault tok : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  ixLen : 9 ≤ ix.size
  voterSig : voter.key ∈ sg
  amtPos : 0 < byteArrayReadU64 ix 1
  realmMint : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).mint = mint.key
  realmVault : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escrowVault = vault.key
  escOwn : (c.acctOrEmpty escrow.key).owner = pid
  escSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat
  vtSz : (c.acctOrEmpty voterTok.key).data.size = 165
  vaultSz : (c.acctOrEmpty vault.key).data.size = 165
  freshSig : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = 0 → escrow.key ∈ sg
  existCheck : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic ≠ 0 →
    (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).realm = realm.key ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = voter.key
  vtAuth : (c.acctOrEmpty voterTok.key).splOwner = voter.key ∨
    (c.acctOrEmpty voterTok.key).splDelegateOpt = 1
  escPostLive : (c.acctOrEmpty escrow.key).lamports ≠ 0 →
    let ms := realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest
    let e0 := VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data
    ∃ e', (runGov c pid ms sg ix).accts escrow.key = some e' ∧ e'.owner = pid ∧
      e'.data.size = VoteEscrow.size.toNat ∧ e'.lamports ≠ 0 ∧
      (VoteEscrow.readBytes e'.data).magic = GOV_ESCROW_MAGIC ∧
      (VoteEscrow.readBytes e'.data).realm = realm.key ∧
      (VoteEscrow.readBytes e'.data).owner = voter.key ∧
      (VoteEscrow.readBytes e'.data).unlockSlot = (if e0.magic = 0 then 0 else e0.unlockSlot) ∧
      (VoteEscrow.readBytes e'.data).amount.toNat =
        (if e0.magic = 0 then 0 else e0.amount.toNat) + (byteArrayReadU64 ix 1).toNat
  escPostReaped : (c.acctOrEmpty escrow.key).lamports = 0 →
    let ms := realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest
    (runGov c pid ms sg ix).accts escrow.key = none
  vtDebit : (byteArrayReadU64 ix 1).toNat ≤ (c.acctOrEmpty voterTok.key).splAmount.toNat
  vNoOverflow : (c.acctOrEmpty vault.key).splAmount.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64
  vtPostSome : ∀ vt',
    (runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix).accts
      voterTok.key = some vt' →
    vt'.splAmount = (c.acctOrEmpty voterTok.key).splAmount - byteArrayReadU64 ix 1 ∧ vt'.data.size = 165
  vPostSz : ∀ v',
    (runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix).accts
      vault.key = some v' → v'.data.size = 165
  vtPostLive : (c.acctOrEmpty voterTok.key).splIsNative = 0 →
    (c.acctOrEmpty voterTok.key).lamports ≠ 0 →
    let ms := realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest
    let vtA := c.acctOrEmpty voterTok.key
    ∃ vt', (runGov c pid ms sg ix).accts voterTok.key = some vt' ∧
      vt'.owner = splTokenProgId ∧ vt'.data.size = 165 ∧
      vt'.splAmount = vtA.splAmount - byteArrayReadU64 ix 1 ∧
      vt'.splOwner = vtA.splOwner ∧
      (vtA.splDelegateOpt = 0 → vt'.splDelegateOpt = 0) ∧
      vt'.splIsNative = 0 ∧ vt'.splState = 1 ∧ vt'.lamports ≠ 0
  vPostLive : (c.acctOrEmpty vault.key).lamports ≠ 0 →
    let ms := realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest
    let vA := c.acctOrEmpty vault.key
    ∃ v', (runGov c pid ms sg ix).accts vault.key = some v' ∧
      v'.owner = splTokenProgId ∧ v'.data.size = 165 ∧
      v'.splAmount = vA.splAmount + byteArrayReadU64 ix 1 ∧
      v'.splOwner = vA.splOwner ∧ v'.splDelegateOpt = vA.splDelegateOpt ∧
      v'.splIsNative = vA.splIsNative ∧ v'.splState = 1 ∧ v'.lamports ≠ 0
  frame : ∀ k, k ≠ escrow.key → k ≠ voterTok.key → k ≠ vault.key →
    let ms := realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest
    (runGov c pid ms sg ix).accts k = c.accts k ∨
      ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)
  vCloseLive : (c.acctOrEmpty vault.key).lamports ≠ 0 → ∀ v',
    (runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix).accts vault.key = some v' →
    v'.splCloseAuthOpt = (c.acctOrEmpty vault.key).splCloseAuthOpt

theorem lock_step_facts {c : Chain} {pid : Pubkey}
    {realm escrow voter voterTok mint vault tok : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hOk : govOk c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix = true) :
    LockStepFacts c pid realm escrow voter voterTok mint vault tok rest sg ix := by
  let ms := realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest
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
        runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix =
          commitTx c ms sg sPost := by
      unfold runGov executeChainTxn
      dsimp only
      rw [← hS, hDisp]
    have hLockRun : handleLockVoteCoins ACC_MEM_LO b.sPre = .ok () sPost := by
      rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hDisp
      exact hDisp
    unfold handleLockVoteCoins at hLockRun
    obtain ⟨args, mid, hPre, hCpi⟩ := (bind_ok_iff ..).mp hLockRun
    obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, F⟩ := lockPrefix_facts hB hPre
    rcases args with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    dsimp only at hA1 hA2 hA3 hA4 hA5 hA6 hCpi
    rw [hA1, hA2, hA3, hA4, hA5, hA6] at hCpi
    have hNd := slot_nonDup_all (pid := pid) hB
    have hF1 : SlotFacts b 1 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨1, by simp [ms]⟩)
    have hF2 : SlotFacts b 2 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨2, by simp [ms]⟩)
    have hF3 : SlotFacts b 3 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨3, by simp [ms]⟩)
    have hF4 : SlotFacts b 4 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨4, by simp [ms]⟩)
    have hF5 : SlotFacts b 5 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨5, by simp [ms]⟩)
    have hF6 : SlotFacts b 6 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨6, by simp [ms]⟩)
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
      have hXLo : ACC_MEM_LO.toNat ≤ x.toNat := Nat.le_trans (hSlotLo j hj) hxLo
      refine F.memOutside x hXLo ?_
      change ¬ inSpan (AccountView.dataPtr (b.slotPtr 1)) VoteEscrow.size x
      intro hIn1
      unfold inSpan at hIn1
      have hDp1 : (AccountView.dataPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 88 := by
        unfold AccountView.dataPtr
        have := hF1.fits
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hEscW : VoteEscrow.size.toNat = 88 := rfl
      have hEscS : (b.acct ⟨1, by simp [ms]⟩).data.size = 88 := F.escSz
      exact hSlotDisj j 1 hj (by simp [ms]) hne x hxLo (by omega) (by omega) (by omega)
    have hTokId : accKey mid (b.slotPtr 6) = splTokenProgId :=
      (slot_pubkey_eq (off := ABI.accKeyOffset) (by
        have := hF6.fits
        omega) (by omega) (hMidSlot 6 (by simp [ms]) (by decide))).trans (hF6.key.trans F.tokKey)
    have hKey2Mid : accKey mid (b.slotPtr 2) = voter.key :=
      (slot_pubkey_eq (off := ABI.accKeyOffset) (by
        have := hF2.fits
        omega) (by omega) (hMidSlot 2 (by simp [ms]) (by decide))).trans hF2.key
    have hDistinct : accKey mid (b.slotPtr 3) ≠ accKey mid (b.slotPtr 5) := by
      have hK3 : accKey mid (b.slotPtr 3) = voterTok.key :=
        (slot_pubkey_eq (off := ABI.accKeyOffset) (by
          have := hF3.fits
          omega) (by omega) (hMidSlot 3 (by simp [ms]) (by decide))).trans hF3.key
      have hK5 : accKey mid (b.slotPtr 5) = vault.key :=
        (slot_pubkey_eq (off := ABI.accKeyOffset) (by
          have := hF5.fits
          omega) (by omega) (hMidSlot 5 (by simp [ms]) (by decide))).trans hF5.key
      rw [hK3, hK5]
      have hNdMs := hB.2
      simp only [ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNdMs
      exact hNdMs.2.2.2.1.2.1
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
    have hDisj35 : spansDisjoint (b.slotPtr 3) 253 (b.slotPtr 5) 253 := by
      unfold spansDisjoint
      have hDj := serializeTx_nonDup_disj_slots c ms sg ix pid hB.1
        (by simp [ms] : 3 < ms.length) (by simp [ms] : 5 < ms.length) (by decide)
        (hIsDup 3 (by simp [ms])) (hIsDup 5 (by simp [ms]))
      change ((b.slotPtr 3).toNat + 88 + (b.acct ⟨3, by simp [ms]⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 5).toNat ∨
        (b.slotPtr 5).toNat + 88 + (b.acct ⟨5, by simp [ms]⟩).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 3).toNat) at hDj
      have : (253 : UInt64).toNat = 253 := rfl
      rcases hDj with h1 | h2
      · exact .inl (by omega)
      · exact .inr (by omega)
    obtain ⟨_, _, _, _, hDebit, hCredit, hSrcAmt, hDstAmt, hSrcOwnPost, hDstOwnPost,
      hSrcLenPost, hDstLenPost, _, _, hSrcAuthMid, hSrcSplOwnPost, hDstSplOwnPost,
      hSrcStPost, hDstStPost, hSrcNatPost, hDstNatPost, _, hDstDelPost, hSrcDelPost,
      hSrcWr, hDstWr, _, hCpiFrame, _, _, _, hSrcLenMid, _, _, _, hLamSpec⟩ :=
      SplTokenSpecs.tokenTransferChecked_general_ok hPol F.cpiHandler F.spLo F.spHi
        (hSlotLo 6 (by simp [ms])) (by
          have := hF6.fits
          omega) hTokId
        (hSlotLo 3 (by simp [ms])) (by
          change (b.slotPtr 3).toNat + 88 +
            (mid.readU64 (b.slotPtr 3 + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
          rw [hLen3Mid, hF3.dataLen]
          have hF3Fits : (b.slotPtr 3).toNat + 88 + (c.acctOrEmpty voterTok.key).data.size +
              ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hF3.fits
          have hLt := acct_size_lt_pow64 hB.1 (m := voterTok) (by simp [ms])
          change (b.slotPtr 3).toNat + 88 +
            (UInt64.ofNat (c.acctOrEmpty voterTok.key).data.size).toNat + 10240 < 2 ^ 64
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
          omega)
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
        (hSlotLo 4 (by simp [ms])) (by
          have := hF4.fits
          have := F.mintSz
          omega)
        (hSlotLo 2 (by simp [ms])) (by
          have := hF2.fits
          omega)
        hDistinct hDisj35 hCpi
    have hSrcSz : (c.acctOrEmpty voterTok.key).data.size = 165 := by
      have hU : UInt64.ofNat (c.acctOrEmpty voterTok.key).data.size = 165 :=
        hF3.dataLen.symm.trans (hLen3Mid.symm.trans hSrcLenMid)
      have hLt := acct_size_lt_pow64 hB.1 (m := voterTok) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    have hSrcBalMid : splBalance mid (b.slotPtr 3) = (c.acctOrEmpty voterTok.key).splAmount := by
      have hAdd : AccountView.dataPtr (b.slotPtr 3) + 64 = b.slotPtr 3 + 152 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hEq : splBalance mid (b.slotPtr 3) = splBalance b.sPre (b.slotPtr 3) := by
        unfold splBalance
        rw [hAdd]
        exact slot_u64_eq (off := 152) (by
          have := hF3.fits
          omega) (by
          have : (152 : UInt64).toNat = 152 := rfl
          change (152 : UInt64).toNat + 8 ≤ 88 + (c.acctOrEmpty voterTok.key).data.size
          omega) (hMidSlot 3 (by simp [ms]) (by decide))
      exact hEq.trans (hF3.splAmount (by
        change 72 ≤ (c.acctOrEmpty voterTok.key).data.size
        omega))
    have hDstBalMid : splBalance mid (b.slotPtr 5) = (c.acctOrEmpty vault.key).splAmount := by
      have hAdd : AccountView.dataPtr (b.slotPtr 5) + 64 = b.slotPtr 5 + 152 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hVSz165 : (c.acctOrEmpty vault.key).data.size = 165 := F.vaultSz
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
    have hSrcOwnMid : splOwner mid (b.slotPtr 3) = (c.acctOrEmpty voterTok.key).splOwner := by
      have hA : AccountView.dataPtr (b.slotPtr 3) + SPL_TOKEN_OWNER_OFF = b.slotPtr 3 + 120 := by
        unfold AccountView.dataPtr ABI.accDataOffset SPL_TOKEN_OWNER_OFF
        rw [UInt64.add_assoc]
        rfl
      have hEq : splOwner mid (b.slotPtr 3) = splOwner b.sPre (b.slotPtr 3) := by
        unfold splOwner
        rw [hA]
        exact slot_pubkey_eq (off := 120) (by
          have := hF3.fits
          omega) (by
          have : (120 : UInt64).toNat = 120 := rfl
          change (120 : UInt64).toNat + 32 ≤ 88 + (c.acctOrEmpty voterTok.key).data.size
          omega) (hMidSlot 3 (by simp [ms]) (by decide))
      exact hEq.trans (hF3.readPubkey 32 (by
        change 64 ≤ (c.acctOrEmpty voterTok.key).data.size
        omega))
    have hDstOwnMid : splOwner mid (b.slotPtr 5) = (c.acctOrEmpty vault.key).splOwner := by
      have hA : AccountView.dataPtr (b.slotPtr 5) + SPL_TOKEN_OWNER_OFF = b.slotPtr 5 + 120 := by
        unfold AccountView.dataPtr ABI.accDataOffset SPL_TOKEN_OWNER_OFF
        rw [UInt64.add_assoc]
        rfl
      have hVSz165 : (c.acctOrEmpty vault.key).data.size = 165 := F.vaultSz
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
    have hSrcDelMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 72) =
        (c.acctOrEmpty voterTok.key).splDelegateOpt := by
      have hA : AccountView.dataPtr (b.slotPtr 3) + 72 = b.slotPtr 3 + 160 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hEq : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 72) =
          b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 72) := by
        rw [hA]
        exact slot_u32_eq (off := 160) (by
          have := hF3.fits
          omega) (by
          have : (160 : UInt64).toNat = 160 := rfl
          change (160 : UInt64).toNat + 4 ≤ 88 + (c.acctOrEmpty voterTok.key).data.size
          omega) (hMidSlot 3 (by simp [ms]) (by decide))
      exact hEq.trans (hF3.readU32 72 (by
        change 76 ≤ (c.acctOrEmpty voterTok.key).data.size
        omega))
    have hDstDelMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 5) + 72) =
        (c.acctOrEmpty vault.key).splDelegateOpt := by
      have hA : AccountView.dataPtr (b.slotPtr 5) + 72 = b.slotPtr 5 + 160 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hVSz165 : (c.acctOrEmpty vault.key).data.size = 165 := F.vaultSz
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
    have hSrcNatMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) =
        (c.acctOrEmpty voterTok.key).splIsNative := by
      have hA : AccountView.dataPtr (b.slotPtr 3) + 109 = b.slotPtr 3 + 197 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hEq : mid.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) =
          b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) := by
        rw [hA]
        exact slot_u32_eq (off := 197) (by
          have := hF3.fits
          omega) (by
          have : (197 : UInt64).toNat = 197 := rfl
          change (197 : UInt64).toNat + 4 ≤ 88 + (c.acctOrEmpty voterTok.key).data.size
          omega) (hMidSlot 3 (by simp [ms]) (by decide))
      exact hEq.trans (hF3.readU32 109 (by
        change 113 ≤ (c.acctOrEmpty voterTok.key).data.size
        omega))
    have hDstNatMid : mid.readU32 (AccountView.dataPtr (b.slotPtr 5) + 109) =
        (c.acctOrEmpty vault.key).splIsNative := by
      have hA : AccountView.dataPtr (b.slotPtr 5) + 109 = b.slotPtr 5 + 197 := by
        unfold AccountView.dataPtr ABI.accDataOffset
        rw [UInt64.add_assoc]
        rfl
      have hVSz165 : (c.acctOrEmpty vault.key).data.size = 165 := F.vaultSz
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
    have hPostOut35 : ∀ (j : Nat) (hj : j < ms.length), j ≠ 3 → j ≠ 5 →
        ∀ x, (b.slotPtr j).toNat ≤ x.toNat →
          x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
          sPost.mem x = mid.mem x := by
      intro j hj hne3 hne5 x hxLo hxHi
      refine hCpiFrame x (Nat.le_trans (hSlotLo j hj) hxLo) ?_
      intro hFp
      unfold SplTransferFootprintGen at hFp
      have hDp3 : (AccountView.dataPtr (b.slotPtr 3)).toNat = (b.slotPtr 3).toNat + 88 := by
        unfold AccountView.dataPtr
        have := hF3.fits
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hDp5 : (AccountView.dataPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 88 := by
        unfold AccountView.dataPtr
        have := hF5.fits
        rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
      have hS3 : (b.acct ⟨3, by simp [ms]⟩).data.size = 165 := hSrcSz
      have hS5 : (b.acct ⟨5, by simp [ms]⟩).data.size = 165 := F.vaultSz
      rcases hFp with h1 | h2 | h3 | h4
      · unfold inSpan at h1
        have := hF3.fits
        have hP3 : (AccountView.dataPtr (b.slotPtr 3) + 64).toNat = (b.slotPtr 3).toNat + 152 := by
          have h64 : (64 : UInt64).toNat = 64 := rfl
          rw [UInt64.toNat_add, hDp3, h64, Nat.mod_eq_of_lt (by omega)]
        have : (65 : UInt64).toNat = 65 := rfl
        exact hSlotDisj j 3 hj (by simp [ms]) hne3 x hxLo (by omega) (by omega) (by omega)
      · unfold inSpan at h2
        have := hF5.fits
        have hP5 : (AccountView.dataPtr (b.slotPtr 5) + 64).toNat = (b.slotPtr 5).toNat + 152 := by
          have h64 : (64 : UInt64).toNat = 64 := rfl
          rw [UInt64.toNat_add, hDp5, h64, Nat.mod_eq_of_lt (by omega)]
        have : (8 : UInt64).toNat = 8 := rfl
        exact hSlotDisj j 5 hj (by simp [ms]) hne5 x hxLo (by omega) (by omega) (by omega)
      · unfold inSpan at h3
        have := hF3.fits
        have hL3 : (b.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.slotPtr 3).toNat + 72 := by
          rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
        have : (8 : UInt64).toNat = 8 := rfl
        exact hSlotDisj j 3 hj (by simp [ms]) hne3 x hxLo (by omega) (by omega) (by omega)
      · unfold inSpan at h4
        have := hF5.fits
        have hL5 : (b.slotPtr 5 + ABI.accLamportsOffset).toNat = (b.slotPtr 5).toNat + 72 := by
          rw [UInt64.toNat_add, hAccLamOff, Nat.mod_eq_of_lt (by omega)]
        have : (8 : UInt64).toNat = 8 := rfl
        exact hSlotDisj j 5 hj (by simp [ms]) hne5 x hxLo (by omega) (by omega) (by omega)
    have hEscS : (b.acct ⟨1, by simp [ms]⟩).data.size = 88 := F.escSz
    have hEscPost : ∀ x, (b.slotPtr 1).toNat ≤ x.toNat →
        x.toNat < (b.slotPtr 1).toNat + 88 + 88 → sPost.mem x = mid.mem x :=
      fun x h1 h2 => hPostOut35 1 (by simp [ms]) (by decide) (by decide) x h1 (by omega)
    have hEscHdr : ∀ x, (b.slotPtr 1).toNat ≤ x.toNat →
        x.toNat < (b.slotPtr 1).toNat + 88 → sPost.mem x = b.sPre.mem x := by
      intro x h1 h2
      have hStep1 := hEscPost x h1 (by omega)
      have hStep2 := F.memOutside x (Nat.le_trans (hSlotLo 1 (by simp [ms])) h1) (by
        change ¬ inSpan (AccountView.dataPtr (b.slotPtr 1)) VoteEscrow.size x
        unfold inSpan
        have hDp1 : (AccountView.dataPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 88 := by
          unfold AccountView.dataPtr
          have := hF1.fits
          rw [UInt64.toNat_add, hAccDataOff, Nat.mod_eq_of_lt (by omega)]
        omega)
      exact hStep1.trans hStep2
    have hLam1 : sPost.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty escrow.key).lamports :=
      (slot_u64_eq (sz := 0) (off := ABI.accLamportsOffset) (by
        have := hF1.fits
        omega) (by omega)
        (fun x h1 h2 => hEscHdr x h1 (by omega))).trans hF1.lamports
    have hWr3 : metaIsWritable ms voterTok.key = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid hB.1 F.callerPriv
        (by simp [ms] : 3 < ms.length) (hIsDup 3 (by simp [ms]))).mp hSrcWr
    have hWr5 : metaIsWritable ms vault.key = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid hB.1 F.callerPriv
        (by simp [ms] : 5 < ms.length) (hIsDup 5 (by simp [ms]))).mp hDstWr
    refine ⟨F.ixLen, F.voterSig, F.amtPos, F.realmMint, F.realmVault, F.escOwn, F.escSz, hSrcSz, F.vaultSz,
      F.freshSig, F.existCheck, ?_, ?_, ?_,
      hSrcBalMid ▸ hDebit, hDstBalMid ▸ hCredit, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hSrcAuthMid with hOwn | hDel
      · exact .inl (hSrcOwnMid.symm.trans (hOwn.trans hKey2Mid))
      · exact .inr (hSrcDelMid.symm.trans hDel)
    · -- Escrow post-state when live (slot 1)
      intro hEscLam
      dsimp only
      rw [hCommit]
      have hLen1 : sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = VoteEscrow.size := by
        have hEq := slot_u64_eq (sz := 0) (off := ABI.accDataLenOffset) (by
          have := hF1.fits
          omega) (by omega) (fun x h1 h2 => hEscHdr x h1 (by omega))
        rw [hEq, hF1.dataLen]
        change UInt64.ofNat (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size
        rw [F.escSz]
        rfl
      have hOwn1 : readPubkey sPost (AccountView.ownerPtr (b.slotPtr 1)) = pid :=
        (slot_pubkey_eq (sz := 0) (off := ABI.accOwnerOffset) (by
          have := hF1.fits
          omega) (by omega)
          (fun x h1 h2 => hEscHdr x h1 (by omega))).trans (hF1.owner.trans F.escOwn)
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
        have hEq : sPost.readU32 (AccountView.dataPtr (b.slotPtr 1) + 0) =
            mid.readU32 (AccountView.dataPtr (b.slotPtr 1) + 0) := by
          simp only [UInt64.add_zero]
          exact slot_u32_eq (sz := 88) (off := ABI.accDataOffset) hEscPostFits (by omega) hEscPost
        exact hEq.trans F.midMagic
      · have hR := hC1.readPubkey 8 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadPubkey _ 8 = realm.key
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 8 = b.slotPtr 1 + 96 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : readPubkey sPost (AccountView.dataPtr (b.slotPtr 1) + 8) =
            readPubkey mid (AccountView.dataPtr (b.slotPtr 1) + 8) := by
          rw [hA]
          exact slot_pubkey_eq (sz := 88) (off := 96) hEscPostFits (by decide) hEscPost
        exact hEq.trans F.midRealm
      · have hR := hC1.readPubkey 40 (by omega) hNW1
        rw [hC1.acct] at hR
        change byteArrayReadPubkey _ 40 = voter.key
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 40 = b.slotPtr 1 + 128 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : readPubkey sPost (AccountView.dataPtr (b.slotPtr 1) + 40) =
            readPubkey mid (AccountView.dataPtr (b.slotPtr 1) + 40) := by
          rw [hA]
          exact slot_pubkey_eq (sz := 88) (off := 128) hEscPostFits (by decide) hEscPost
        exact hEq.trans F.midOwner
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
            mid.readU64 (AccountView.dataPtr (b.slotPtr 1) + 80) := by
          rw [hA]
          exact slot_u64_eq (sz := 88) (off := 168) hEscPostFits (by decide) hEscPost
        exact hEq.trans F.midUnlock
      · have hR := hC1.readU64 72 (by omega) (by
          have := hSv1.2
          have : (88 : UInt64).toNat = 88 := rfl
          change (AccountView.dataPtr (b.slotPtr 1)).toNat + 72 + 8 ≤ 2 ^ 64
          omega)
        rw [hC1.acct] at hR
        change (byteArrayReadU64 _ 72).toNat = _
        rw [hR]
        have hA : AccountView.dataPtr (b.slotPtr 1) + 72 = b.slotPtr 1 + 160 := by
          unfold AccountView.dataPtr ABI.accDataOffset
          rw [UInt64.add_assoc]
          rfl
        have hEq : sPost.readU64 (AccountView.dataPtr (b.slotPtr 1) + 72) =
            mid.readU64 (AccountView.dataPtr (b.slotPtr 1) + 72) := by
          rw [hA]
          exact slot_u64_eq (sz := 88) (off := 160) hEscPostFits (by decide) hEscPost
        change (sPost.readU64 (AccountView.dataPtr (b.slotPtr 1) + 72)).toNat = _
        rw [hEq]
        exact F.midAmt
    · -- Escrow reaped if 0 lamports
      intro hLamZ
      dsimp only
      rw [hCommit]
      exact commitTx_slot_reaped c ms sg sPost F.escWr (by simp [ms] : 1 < ms.length)
        rfl (hIsDup 1 (by simp [ms])) (hLam1.trans hLamZ)
    · -- Any surviving voterTok has exact debited splAmount
      intro vt' hAt
      rw [hCommit] at hAt
      have hLam3Nz : sPost.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 := by
        intro hZ
        have hNone := commitTx_slot_reaped c ms sg sPost hWr3 (by simp [ms] : 3 < ms.length)
          rfl (hIsDup 3 (by simp [ms])) hZ
        rw [hNone] at hAt
        cases hAt
      have hC3 : WritableSlotCommit c ms sg sPost 3 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 3 (by simp [ms])) hWr3 hLam3Nz
      obtain ⟨a', hLk, _, hSz', hAmt', _, _, _, _, _⟩ :=
        commit_spl_slot_facts hB (by simp [ms]) hF3 hSrcSz hC3 hLam3Nz hSrcOwnPost hSrcLenPost
      change (commitTx c ms sg sPost).accts voterTok.key = some a' at hLk
      rw [hLk] at hAt
      cases Option.some.inj hAt
      exact ⟨hAmt'.trans (hSrcAmt.trans (congrArg (· - byteArrayReadU64 ix 1) hSrcBalMid)), hSz'⟩
    · intro v' hAt
      rw [hCommit] at hAt
      exact commit_spl_post_size (j := 5) hB (by simp [ms]) hWr5 hDstLenPost hAt
    · -- Non-native live voterTok survives with all SPL fields preserved
      intro hNonNat hVtLam
      dsimp only
      rw [hCommit]
      have hLam3Mid : mid.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) =
          (c.acctOrEmpty voterTok.key).lamports :=
        (slot_u64_eq (off := ABI.accLamportsOffset) (by
          have := hF3.fits
          omega) (by omega) (hMidSlot 3 (by simp [ms]) (by decide))).trans hF3.lamports
      have hLam3Post : sPost.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 := by
        unfold SplTransferLamports TransferLamports at hLamSpec
        rw [hSrcNatMid, hNonNat] at hLamSpec
        simp only [↓reduceIte, Nat.add_zero] at hLamSpec
        intro hZ
        have h0 : (sPost.readU64 (b.slotPtr 3 + ABI.accLamportsOffset)).toNat = 0 :=
          congrArg UInt64.toNat hZ
        have hM : (mid.readU64 (b.slotPtr 3 + ABI.accLamportsOffset)).toNat =
            (c.acctOrEmpty voterTok.key).lamports.toNat := congrArg UInt64.toNat hLam3Mid
        have hNat : (c.acctOrEmpty voterTok.key).lamports.toNat = 0 := by omega
        exact hVtLam (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat))
      have hC3 : WritableSlotCommit c ms sg sPost 3 (by simp [ms]) :=
        commit_writable_slot (by simp [ms]) (hIsDup 3 (by simp [ms])) hWr3 hLam3Post
      obtain ⟨vt', hLk, hO', hSz', hAmt', hSplO', hDel', hNat', hSt', hLam'⟩ :=
        commit_spl_slot_facts hB (by simp [ms]) hF3 hSrcSz hC3 hLam3Post hSrcOwnPost hSrcLenPost
      exact ⟨vt', hLk, hO', hSz',
        hAmt'.trans (hSrcAmt.trans (congrArg (· - byteArrayReadU64 ix 1) hSrcBalMid)),
        hSplO'.trans (hSrcSplOwnPost.trans hSrcOwnMid),
        fun hD0 => hDel'.trans (hSrcDelPost (hSrcDelMid.trans hD0)),
        hNat'.trans (hSrcNatPost.trans (hSrcNatMid.trans hNonNat)),
        hSt'.trans hSrcStPost, hLam'⟩
    · -- Live vault survives with exact credit and all SPL fields preserved
      intro hVLam
      dsimp only
      rw [hCommit]
      have hLam5Mid : mid.readU64 (b.slotPtr 5 + ABI.accLamportsOffset) =
          (c.acctOrEmpty vault.key).lamports :=
        (slot_u64_eq (off := ABI.accLamportsOffset) (by
          have := hF5.fits
          omega) (by omega) (hMidSlot 5 (by simp [ms]) (by decide))).trans hF5.lamports
      have hLam5Post : sPost.readU64 (b.slotPtr 5 + ABI.accLamportsOffset) ≠ 0 := by
        unfold SplTransferLamports TransferLamports at hLamSpec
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
        commit_spl_slot_facts hB (by simp [ms]) hF5 F.vaultSz hC5 hLam5Post hDstOwnPost hDstLenPost
      exact ⟨v', hLk, hO', hSz',
        hAmt'.trans (hDstAmt.trans (congrArg (· + byteArrayReadU64 ix 1) hDstBalMid)),
        hSplO'.trans (hDstSplOwnPost.trans hDstOwnMid),
        hDel'.trans (hDstDelPost.trans hDstDelMid),
        hNat'.trans (hDstNatPost.trans hDstNatMid),
        hSt'.trans hDstStPost, hLam'⟩
    · -- All other accounts unchanged or reaped (only if lamports = 0)
      intro k hNeE hNeVT hNeV
      dsimp only
      rw [hCommit]
      refine commit_slot_frame (pid := pid) (sPost := sPost) hB (fun j hj hk y hy1 hy2 => ?_)
      have hj1 : j ≠ 1 := fun hEq => by
        subst hEq
        exact hNeE hk.symm
      have hj3 : j ≠ 3 := fun hEq => by
        subst hEq
        exact hNeVT hk.symm
      have hj5 : j ≠ 5 := fun hEq => by
        subst hEq
        exact hNeV hk.symm
      change (b.slotPtr j).toNat + 40 ≤ y.toNat at hy1
      have hSzEq : (c.acctOrEmpty k).data.size = (b.acct ⟨j, hj⟩).data.size := by
        change (c.acctOrEmpty k).data.size = (c.acctOrEmpty (ms[j]'hj).key).data.size
        rw [hk]
      change y.toNat < (b.slotPtr j).toNat + 88 + (c.acctOrEmpty k).data.size at hy2
      exact (hPostOut35 j hj hj3 hj5 y (by omega) (by omega)).trans
        (hMidSlot j hj hj1 y (by omega) (by omega))
    · -- The vault keeps its close-authority option
      intro hVLam v' hAt
      rw [hCommit] at hAt
      have hF5Fit := hF5.fits
      have h165 : (c.acctOrEmpty vault.key).data.size = 165 := F.vaultSz
      have hS5 : (b.acct ⟨5, by simp [ms]⟩).data.size = 165 := F.vaultSz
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
          exact hSlotDisj 5 3 (by simp [ms]) (by simp [ms]) (by decide) x (by omega) (by omega) (by omega) (by omega)
        · unfold inSpan at h2
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega
        · unfold inSpan at h3
          have h8 : (8 : UInt64).toNat = 8 := rfl
          exact hSlotDisj 5 3 (by simp [ms]) (by simp [ms]) (by decide) x (by omega) (by omega) (by omega) (by omega)
        · unfold inSpan at h4
          have h8 : (8 : UInt64).toNat = 8 := rfl
          omega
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
        commit_spl_slot_closeAuth hB (by simp [ms]) hF5 F.vaultSz hC5 hDstLenPost
      change (commitTx c ms sg sPost).accts vault.key = some a' at hLk
      rw [hLk] at hAt
      cases Option.some.inj hAt
      exact hCls.trans (hCpi.trans hMid)

/-! ### 2. Main Theorem (`LockVoteCoinsExactCredit`) -/

theorem lockVoteCoinsExactCredit_proved : LockVoteCoinsExactCredit := by
  intro c pid realm escrow voter voterTok mint vault tok rest sg ix ms hB _ hPos hOp hOk
  have F := lock_step_facts hB hPos hOp hOk
  refine ⟨F.ixLen, F.voterSig, F.amtPos, F.realmMint, F.realmVault,
    F.freshSig, F.existCheck, ?_, F.vtDebit, F.vNoOverflow, fun vt' h => (F.vtPostSome vt' h).1, ?_, ?_,
    fun k a h1 h2 h3 hOld hLam => acct_eq_of_frame (F.frame k h1 h2 h3) hOld hLam⟩
  · intro hLam
    obtain ⟨e', hLk, hO, hSz, _, hM, hR, hOw, hU, hA⟩ := F.escPostLive hLam
    exact ⟨e', hLk, hO, hSz, hM, hR, hOw, hU, hA⟩
  · intro hNat hLam
    obtain ⟨vt', hLk, _, _, hAmt, _, _, _, _, _⟩ := F.vtPostLive hNat hLam
    change ((runGov c pid ms sg ix).acctOrEmpty voterTok.key).splAmount = _
    unfold Chain.acctOrEmpty
    rw [hLk]
    exact hAmt
  · intro hLam
    obtain ⟨v', hLk, _, _, hAmt, _, _, _, _, _⟩ := F.vPostLive hLam
    change ((runGov c pid ms sg ix).acctOrEmpty vault.key).splAmount = _
    unfold Chain.acctOrEmpty
    rw [hLk]
    exact hAmt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
