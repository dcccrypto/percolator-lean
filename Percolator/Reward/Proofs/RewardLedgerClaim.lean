import Percolator.Reward.Audit.RewardLiveness
import Percolator.Reward.Proofs.RewardLedgerClaimPre

/-!
# Percolator.Reward.Proofs.RewardLedgerClaim

Ledger step extractor for Op 4 (`ClaimQuote`) directly over REAL compiled
`Percolator.RewardModule.dispatch`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem slot_readU32_of_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU32 (b.dataPtr i.val + off) := by
  rw [rb.data_eq]
  have hEnd := rb.span_valid.2
  have h := byteArrayReadU32_readByteArray sPost (b.dataPtr i.val) (b.acct i).data.size off.toNat hFit (by omega)
  simpa [UInt64.ofNat_toNat] using h

private theorem slot_readPubkey_of_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      readPubkey sPost (b.dataPtr i.val + off) := by
  have hEnd := rb.span_valid.2
  have hO := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := off) (by omega)
  have hW (k : Nat) (hk : k + 8 ≤ 32) :
      byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data (off.toNat + k) =
        sPost.readU64 (b.dataPtr i.val + off + UInt64.ofNat k) := by
    have h1 := slot_readU64_of_readback rb (off := off + UInt64.ofNat k) (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1
    rw [← UInt64.add_assoc] at h1
    exact h1
  unfold byteArrayReadPubkey readPubkey
  have h0 := hW 0 (by decide)
  have h8 := hW 8 (by decide)
  have h16 := hW 16 (by decide)
  have h24 := hW 24 (by decide)
  simp only [Nat.add_zero, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] at h0
  rw [h0, h8, h16, h24]
  rfl

/-- Passing Op 4 (`ClaimQuote`) closes `recKey`, pays `pay` from `qVault` (updating `qVault`
    unconditionally under `defaultCpiHandler` whenever `0 < pay`), preserves all unmodified
    `cfg`/`ep`/`bidder` fields, updates `claimedBids`/`claimedQuote`/`pendingClaims`/`rolloverQuote`,
    and strictly frames all accounts outside `{cfgKey, epKey, recKey, bidderKey}` (plus
    `{qVault, dstTok}` with size `165` when `0 < pay`). -/
theorem claimQuote_ledger_step {c : Chain} {pid cfgKey : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cfg0 : ChainAcct}
    (S : LocalTxSetup c ms sg ix pid) (hLive : RewardSplLive c ms) (hNe2022 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 4)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hOk : rewardOk c pid ms sg ix = true)
    (hCfg0 : c.accts cfgKey = some cfg0)
    (hCfgOwn : cfg0.owner = pid) (hCfgSz : cfg0.data.size = RewOff.size.toNat) :
    ∃ epKey recKey bidderKey dstKey cfg' ep' bid',
      let e0 := (c.acctOrEmpty epKey).data
      let r0 := (c.acctOrEmpty recKey).data
      let qv := rewQuoteVault cfg0.data
      let pay : UInt64 := UInt64.ofNat
        (batchPayoutNat (epQuotePot e0).toNat (bidAmount r0).toNat
          (epTotalBids e0).toNat (epVirtBids e0).toNat)
      cfgKey ≠ epKey ∧ cfgKey ≠ recKey ∧ epKey ≠ recKey ∧ recKey ≠ bidderKey ∧
      ms[6]?.map TxAccMeta.key = some dstKey ∧
      qv ≠ cfgKey ∧ qv ≠ epKey ∧ qv ≠ recKey ∧ qv ≠ dstKey ∧
      epSettled e0 = 1 ∧
      (c.acctOrEmpty recKey).owner = pid ∧ (c.acctOrEmpty recKey).data.size = BidOff.size.toNat ∧
      bidMagic r0 = MAGIC_BID ∧ bidCfg r0 = cfgKey ∧
      bidEpochAcc r0 = epKey ∧ bidEpochId r0 = epEpochId e0 ∧
      (runReward c pid ms sg ix).accts recKey = none ∧
      (runReward c pid ms sg ix).accts bidderKey = some bid' ∧
      bid'.owner = (c.acctOrEmpty bidderKey).owner ∧
      bid'.data = (c.acctOrEmpty bidderKey).data ∧
      (runReward c pid ms sg ix).accts cfgKey = some cfg' ∧
      (runReward c pid ms sg ix).accts epKey = some ep' ∧
      cfg'.owner = pid ∧ cfg'.data.size = RewOff.size.toNat ∧
      rewMagic cfg'.data = rewMagic cfg0.data ∧
      rewBurnMode cfg'.data = rewBurnMode cfg0.data ∧
      rewMinBatch cfg'.data = rewMinBatch cfg0.data ∧
      rewReserveRate cfg'.data = rewReserveRate cfg0.data ∧
      rewQuoteVault cfg'.data = rewQuoteVault cfg0.data ∧
      rewTargetEscrow cfg'.data = rewTargetEscrow cfg0.data ∧
      rewActiveEpochAcc cfg'.data = rewActiveEpochAcc cfg0.data ∧
      rewActiveQuote cfg'.data = rewActiveQuote cfg0.data ∧
      ep'.owner = (c.acctOrEmpty epKey).owner ∧ ep'.data.size = EpochOff.size.toNat ∧
      epMagic ep'.data = epMagic e0 ∧ epCfg ep'.data = epCfg e0 ∧
      epSettled ep'.data = 1 ∧ epEpochId ep'.data = epEpochId e0 ∧
      epQuotePot ep'.data = epQuotePot e0 ∧ epVirtBids ep'.data = epVirtBids e0 ∧
      epTotalBids ep'.data = epTotalBids e0 ∧ epQuotePaid ep'.data = epQuotePaid e0 ∧
      epClaimedBids ep'.data = epClaimedBids e0 + bidAmount r0 ∧
      (epClaimedBids e0).toNat + (bidAmount r0).toNat < 2 ^ 64 ∧
      epClaimedBids ep'.data ≤ epTotalBids e0 ∧
      (epClaimedQuote e0).toNat + pay.toNat ≤ (epClaimedQuote ep'.data).toNat ∧
      (rewRolloverQuote cfg'.data).toNat =
        (rewRolloverQuote cfg0.data).toNat +
          ((epClaimedQuote ep'.data).toNat - ((epClaimedQuote e0).toNat + pay.toNat)) ∧
      (0 < epTotalBids e0 ∧ epClaimedBids ep'.data = epTotalBids e0 →
        epClaimedQuote ep'.data = epQuotePaid e0 ∧
        (epClaimedQuote e0).toNat + pay.toNat ≤ (epQuotePaid e0).toNat ∧
        (rewRolloverQuote cfg'.data).toNat =
          (rewRolloverQuote cfg0.data).toNat +
            ((epQuotePaid e0).toNat - ((epClaimedQuote e0).toNat + pay.toNat))) ∧
      (epTotalBids e0 = 0 ∨ epClaimedBids ep'.data ≠ epTotalBids e0 →
        epClaimedQuote ep'.data = epClaimedQuote e0 + pay ∧
        rewRolloverQuote cfg'.data = rewRolloverQuote cfg0.data) ∧
      (rewPendingClaims cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat + pay.toNat =
        (rewPendingClaims cfg0.data).toNat + (rewRolloverQuote cfg0.data).toNat ∧
      (0 < pay →
        (∃ v', (runReward c pid ms sg ix).accts qv = some v' ∧
          v'.data.size = 165 ∧
          pay.toNat ≤ (c.acctOrEmpty qv).splAmount.toNat ∧
          v'.splAmount = (c.acctOrEmpty qv).splAmount - pay) ∧
        (c.acctOrEmpty dstKey).data.size = 165 ∧
        (∀ d', (runReward c pid ms sg ix).accts dstKey = some d' → d'.data.size = 165) ∧
        (∀ k, k ≠ cfgKey → k ≠ epKey → k ≠ recKey → k ≠ bidderKey → k ≠ qv → k ≠ dstKey →
          (runReward c pid ms sg ix).accts k = c.accts k)) ∧
      (pay = 0 →
        (runReward c pid ms sg ix).accts qv = c.accts qv ∧
        (∀ k, k ≠ cfgKey → k ≠ epKey → k ≠ recKey → k ≠ bidderKey →
          (runReward c pid ms sg ix).accts k = c.accts k)) := by
  obtain ⟨sPost, hDisp⟩ := rewardOk_iff_ok.mp hOk
  have hCommitEq := runReward_of_ok hDisp
  have hRun : handleClaimQuote ACC_MEM_LO S.slots.sPre = .ok () sPost := by
    have hD := dispatch_eq_handler S hPos
    rw [hOp] at hD
    simp only [show ((4 : UInt8) == 0) = false from rfl,
      show ((4 : UInt8) == 1) = false from rfl,
      show ((4 : UInt8) == 2) = false from rfl,
      show ((4 : UInt8) == 3) = false from rfl,
      show ((4 : UInt8) == 4) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hD
    rw [← hD]
    exact hDisp
  obtain ⟨mCfg, mEp, mRec, mBid, mAuth, mQV, mDst, mQMint, mQTok, rest, cfg', ep', bid', hMs,
    _, hSet1, hRecMag, hRecCfg, hRecEp, _, hRecId, hQVKey, _, hRecNone, hBidLk, _, _, hCfgLk, hEpLk,
    hCBEq, hCBNW, hCBLe, hCQLe, hRollEq, hFinal, hNonFinal, hCons, hSplPay, _⟩ :=
    claimQuotePayoutAndReceiptClose_proved c pid ms sg ix S hLive hNe2022 hPos hOp hOk
  have hCfgEq : mCfg.key = cfgKey := by
    simp only [hMs, List.head?_cons, Option.map_some, Option.some.injEq] at hHead
    exact hHead
  subst hCfgEq
  have hOrEmpty0 : c.acctOrEmpty mCfg.key = cfg0 := by simp [Chain.acctOrEmpty, hCfg0]
  rw [hOrEmpty0] at hQVKey hRollEq hFinal hNonFinal hCons
  have hLen9 : 9 ≤ ms.length := by simp [hMs]
  have hK0 : S.slots.key ⟨0, by omega⟩ = mCfg.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK1 : S.slots.key ⟨1, by omega⟩ = mEp.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK2 : S.slots.key ⟨2, by omega⟩ = mRec.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK3 : S.slots.key ⟨3, by omega⟩ = mBid.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK5 : S.slots.key ⟨5, by omega⟩ = mQV.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK6 : S.slots.key ⟨6, by omega⟩ = mDst.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK8 : S.slots.key ⟨8, by omega⟩ = mQTok.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by simp [TxSlotBundle.acct, hK0, hOrEmpty0]
  have hA1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty mEp.key := by simp [TxSlotBundle.acct, hK1]
  have hA2 : S.slots.acct ⟨2, by omega⟩ = c.acctOrEmpty mRec.key := by simp [TxSlotBundle.acct, hK2]
  have hA3 : S.slots.acct ⟨3, by omega⟩ = c.acctOrEmpty mBid.key := by simp [TxSlotBundle.acct, hK3]
  have hA5 : S.slots.acct ⟨5, by omega⟩ = c.acctOrEmpty mQV.key := by simp [TxSlotBundle.acct, hK5]
  have hA6 : S.slots.acct ⟨6, by omega⟩ = c.acctOrEmpty mDst.key := by simp [TxSlotBundle.acct, hK6]
  obtain ⟨_, _, hW0A, hW1A, _, hW3A, _, hDL0, hDL1, hDL2, _, _, _, _, _, _, _, _, hNe56, _⟩ :=
    claimQuote_prefix_extract S hRun
  have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408 := by
    rw [hA0, hCfgSz]
    rfl
  have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112 := by
    have hLt : (S.slots.acct ⟨1, by omega⟩).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hN := congrArg UInt64.toNat ((S.facts 1 (by omega)).dataLen.symm.trans hDL1)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hN
    exact hN
  have hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120 := by
    have hLt : (S.slots.acct ⟨2, by omega⟩).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hN := congrArg UInt64.toNat ((S.facts 2 (by omega)).dataLen.symm.trans hDL2)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hN
    exact hN
  obtain ⟨hRecOwn, sEff, hSpEff, hHEff, hPrivEff, hFrPreEff, hCfgKeepEff, hEpKeepEff, hTail⟩ :=
    claimQuote_effects_keep_fields S hLen9 hSz0 hSz1 hSz2 hRun
  obtain ⟨hPostOut06, hPostSlot03, hTailSpl⟩ := claimQuote_tail_spec S hLive hLen9 hSpEff hHEff hPrivEff
    hSz0 hSz1 hSz2 hNe56 hFrPreEff hTail
  have hWr0 : metaIsWritable ms (S.slots.key ⟨0, by omega⟩) = true := (S.facts 0 (by omega)).writable.mp hW0A
  have hWr1 : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true := (S.facts 1 (by omega)).writable.mp hW1A
  have hWr3 : metaIsWritable ms (S.slots.key ⟨3, by omega⟩) = true := (S.facts 3 (by omega)).writable.mp hW3A
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  have hI4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  have hI5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
  have hI6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
  have hI7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
  have hI8 := S.slots.slot_info (S.nonDup ⟨8, by omega⟩)
  dsimp only at hI0 hI1 hI3 hI4 hI5 hI6 hI7 hI8
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  dsimp only at hI2
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHdr0 := claimQuote_hdr_unchanged S hLen9 hSz0 hSz1 hSz2 hFrPreEff hPostSlot03 ⟨0, by decide⟩
  have hHdr1 := claimQuote_hdr_unchanged S hLen9 hSz0 hSz1 hSz2 hFrPreEff hPostSlot03 ⟨1, by decide⟩
  have rb0 := (readback_of_header (b := S.slots) (i := ⟨0, by omega⟩) ⟨S.nonDup ⟨0, by omega⟩, hWr0⟩
    (live_of_size_ne_zero hLive.1 hWr0 (by
      show (S.slots.acct ⟨0, by omega⟩).data.size ≠ 0
      rw [hSz0]
      decide)) hHdr0).1
  have rb1 := (readback_of_header (b := S.slots) (i := ⟨1, by omega⟩) ⟨S.nonDup ⟨1, by omega⟩, hWr1⟩
    (live_of_size_ne_zero hLive.1 hWr1 (by
      show (S.slots.acct ⟨1, by omega⟩).data.size ≠ 0
      rw [hSz1]
      decide)) hHdr1).1
  have hCfgEq' : cfg' = (commitTx c ms sg sPost).acctOrEmpty mCfg.key := by
    rw [hCommitEq] at hCfgLk
    have hL := rb0.lookup
    rw [hK0] at hL
    exact Option.some.inj (hCfgLk.symm.trans hL)
  have hEpEq' : ep' = (commitTx c ms sg sPost).acctOrEmpty mEp.key := by
    rw [hCommitEq] at hEpLk
    have hL := rb1.lookup
    rw [hK1] at hL
    exact Option.some.inj (hEpLk.symm.trans hL)
  -- `bidder` preserves owner and entire data array (only lamports at offset 72..80 changes!)
  have hBidKeep : bid'.owner = (c.acctOrEmpty mBid.key).owner ∧ bid'.data = (c.acctOrEmpty mBid.key).data := by
    have hPost3 : ∀ x, inSlotFull (S.slots.slotPtr 3) (S.slots.acct ⟨3, by omega⟩).data.size x →
        ¬ inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x →
        sPost.mem x = S.slots.sPre.mem x := by
      intro x hx hNotL
      rw [hPostSlot03 ⟨3, by decide⟩ x hx]
      exact hFrPreEff x (by
        rintro (hLt | h0 | h1 | h2 | h2L | h3L)
        · unfold inSlotFull inSpanNat at hx
          omega
        · exact slot_inSlotFull_disjoint S (by omega : 3 < ms.length) (by omega : 0 < ms.length) (by decide) hx (by
            unfold inSpan at h0
            unfold inSlotFull inSpanNat
            rw [hSz0]
            have : (408 : UInt64).toNat = 408 := rfl
            omega)
        · exact slot_inSlotFull_disjoint S (by omega : 3 < ms.length) (by omega : 1 < ms.length) (by decide) hx (by
            unfold inSpan at h1
            unfold inSlotFull inSpanNat
            rw [hSz1]
            have : (112 : UInt64).toNat = 112 := rfl
            omega)
        · exact slot_inSlotFull_disjoint S (by omega : 3 < ms.length) (by omega : 2 < ms.length) (by decide) hx (by
            have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
              u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
            unfold inSpan at h2
            unfold inSlotFull inSpanNat
            rw [hSz2]
            have : (120 : UInt64).toNat = 120 := rfl
            omega)
        · exact slot_inSlotFull_disjoint S (by omega : 3 < ms.length) (by omega : 2 < ms.length) (by decide) hx (by
            have hL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
              u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
            unfold inSpan at h2L
            unfold inSlotFull inSpanNat
            have : (8 : UInt64).toNat = 8 := rfl
            omega)
        · exact hNotL h3L)
    have hL3 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hO3 : (ownerPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    have h80_3 : (S.slots.slotPtr 3 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 3).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hOwn3 : accOwner sPost (S.slots.slotPtr 3) = (S.slots.acct ⟨3, by omega⟩).owner := by
      unfold accOwner
      have hEq : readPubkey sPost (ownerPtr (S.slots.slotPtr 3)) =
          readPubkey S.slots.sPre (ownerPtr (S.slots.slotPtr 3)) :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx => hPost3 x (by
          unfold inSpan at hx
          unfold inSlotFull inSpanNat
          have : (32 : UInt64).toNat = 32 := rfl
          omega) (fun hl => by
          unfold inSpan at hx hl
          have : (32 : UInt64).toNat = 32 := rfl
          omega)
      exact hEq.trans (S.facts 3 (by omega)).owner
    have hDL3 : (sPost.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset)).toNat =
        (S.slots.acct ⟨3, by omega⟩).data.size := by
      have hEq : sPost.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => hPost3 x (by
          unfold inSpan at hx
          unfold inSlotFull inSpanNat
          omega) (fun hl => by
          unfold inSpan at hx hl
          omega)
      rw [hEq, (S.facts 3 (by omega)).dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hLam3Nz : sPost.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) ≠ 0 := by
      intro h0
      have hNone := commitTx_slot_reaped c ms sg sPost hWr3 (by omega : 3 < ms.length) rfl
        (S.slots.hNonDup ⟨3, by omega⟩ (S.nonDup ⟨3, by omega⟩)) h0
      rw [hCommitEq, ← hK3, hNone] at hBidLk
      cases hBidLk
    have rb3 := readback_of_fields (b := S.slots) (i := ⟨3, by omega⟩)
      ⟨S.nonDup ⟨3, by omega⟩, hWr3⟩ hLam3Nz hOwn3 hDL3
    have hBidEq' : bid' = (commitTx c ms sg sPost).acctOrEmpty mBid.key := by
      rw [hCommitEq] at hBidLk
      have hL := rb3.lookup
      rw [hK3] at hL
      exact Option.some.inj (hBidLk.symm.trans hL)
    have hBidOwnOut : bid'.owner = (c.acctOrEmpty mBid.key).owner := by
      calc bid'.owner = ((commitTx c ms sg sPost).acctOrEmpty (S.slots.key ⟨3, by omega⟩)).owner := by
            rw [hBidEq', hK3]
        _ = (S.slots.acct ⟨3, by omega⟩).owner := rb3.owner_eq
        _ = (c.acctOrEmpty mBid.key).owner := by rw [hA3]
    refine ⟨hBidOwnOut, ?_⟩
    have hBidDataOut : bid'.data = readByteArray sPost (dataPtr (S.slots.slotPtr 3))
        (S.slots.acct ⟨3, by omega⟩).data.size := by
      calc bid'.data = ((commitTx c ms sg sPost).acctOrEmpty (S.slots.key ⟨3, by omega⟩)).data := by
            rw [hBidEq', hK3]
        _ = readByteArray sPost (dataPtr (S.slots.slotPtr 3)) (S.slots.acct ⟨3, by omega⟩).data.size := rb3.data_eq
    rw [hBidDataOut, ← hA3]
    apply ByteArray.ext
    apply Array.ext
    · change (readByteArray sPost (dataPtr (S.slots.slotPtr 3))
        (S.slots.acct ⟨3, by omega⟩).data.size).size = (S.slots.acct ⟨3, by omega⟩).data.size
      rw [readByteArray_size]
    · intro idx hIdx1 hIdx2
      have hIdx1' : idx < (S.slots.acct ⟨3, by omega⟩).data.size := hIdx2
      have hB := byteArrayRead_readByteArray sPost (dataPtr (S.slots.slotPtr 3))
        (S.slots.acct ⟨3, by omega⟩).data.size idx hIdx1'
      have hO := u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 3)) (k := idx) (by omega)
      have hM : sPost.mem (dataPtr (S.slots.slotPtr 3) + UInt64.ofNat idx) =
          S.slots.sPre.mem (dataPtr (S.slots.slotPtr 3) + UInt64.ofNat idx) :=
        hPost3 _ (by
          unfold inSlotFull inSpanNat
          omega) (fun hl => by
          unfold inSpan at hl
          omega)
      have hPre := hI3.2.2.2.2.2.2.2.2.2 idx hIdx1'
      have hEq : byteArrayRead (readByteArray sPost (dataPtr (S.slots.slotPtr 3))
          (S.slots.acct ⟨3, by omega⟩).data.size) idx = byteArrayRead (S.slots.acct ⟨3, by omega⟩).data idx :=
        (hB.trans hM).trans hPre
      have hRdSize : (readByteArray sPost (dataPtr (S.slots.slotPtr 3))
          (S.slots.acct ⟨3, by omega⟩).data.size).size = (S.slots.acct ⟨3, by omega⟩).data.size :=
        readByteArray_size ..
      simp only [byteArrayRead, hRdSize, hIdx1', ↓reduceDIte] at hEq
      exact hEq
  -- Unmodified bytes of `cfg` and `ep` from `sPre` to `sPost`
  have hCfgKeepByte (off : Nat) (hLt : off < 408) (hNotRo : off < 368 ∨ 384 ≤ off) :
      sPost.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat off) := by
    have hO := u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (k := off) (by omega)
    have hC368 : (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote).toNat =
        (dataPtr (S.slots.slotPtr 0)).toNat + 368 :=
      u64_add_toNat_noWrap (by
        have : RewOff.rolloverQuote.toNat = 368 := rfl
        omega)
    rw [hPostSlot03 ⟨0, by decide⟩ _ (by
      unfold inSlotFull inSpanNat
      dsimp only
      rw [hSz0]
      omega)]
    exact hCfgKeepEff _ (by
      unfold inSpan
      have : (408 : UInt64).toNat = 408 := rfl
      omega) (fun hi => by
      unfold inSpan at hi
      have : (16 : UInt64).toNat = 16 := rfl
      omega)
  have hEpKeepByte (off : Nat) (hLt : off < 96) :
      sPost.mem (dataPtr (S.slots.slotPtr 1) + UInt64.ofNat off) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 1) + UInt64.ofNat off) := by
    have hO := u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (k := off) (by omega)
    have hE96 : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat =
        (dataPtr (S.slots.slotPtr 1)).toNat + 96 :=
      u64_add_toNat_noWrap (by
        have : EpochOff.claimedQuote.toNat = 96 := rfl
        omega)
    rw [hPostSlot03 ⟨1, by decide⟩ _ (by
      unfold inSlotFull inSpanNat
      dsimp only
      rw [hSz1]
      omega)]
    exact hEpKeepEff _ (by
      unfold inSpan
      have : (112 : UInt64).toNat = 112 := rfl
      omega) (fun hi => by
      unfold inSpan at hi
      have : (16 : UInt64).toNat = 16 := rfl
      omega)
  have hCfgKeepU64 (o : UInt64) (ho : o.toNat + 8 ≤ 368) :
      byteArrayReadU64 cfg'.data o.toNat = byteArrayReadU64 cfg0.data o.toNat := by
    have hRb : byteArrayReadU64 cfg'.data o.toNat = sPost.readU64 (dataPtr (S.slots.slotPtr 0) + o) := by
      rw [hCfgEq', ← hK0]
      exact slot_readU64_of_readback rb0 (by
        rw [hSz0]
        omega)
    have hPre := (S.facts 0 (by omega)).readU64 o (by
      rw [hSz0]
      omega)
    rw [hA0] at hPre
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hEq : sPost.readU64 (dataPtr (S.slots.slotPtr 0) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + o) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hCfgKeepByte _ (by omega) (Or.inl (by omega))
    exact hRb.trans (hEq.trans hPre)
  have hCfgKeepPk (o : UInt64) (ho : o.toNat + 32 ≤ 368) :
      byteArrayReadPubkey cfg'.data o.toNat = byteArrayReadPubkey cfg0.data o.toNat := by
    have hRb : byteArrayReadPubkey cfg'.data o.toNat = readPubkey sPost (dataPtr (S.slots.slotPtr 0) + o) := by
      rw [hCfgEq', ← hK0]
      exact slot_readPubkey_of_readback rb0 (by
        rw [hSz0]
        omega)
    have hPre := (S.facts 0 (by omega)).readPubkey o (by
      rw [hSz0]
      omega)
    rw [hA0] at hPre
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hEq : readPubkey sPost (dataPtr (S.slots.slotPtr 0) + o) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + o) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hCfgKeepByte _ (by omega) (Or.inl (by omega))
    exact hRb.trans (hEq.trans hPre)
  have hEpKeepU64 (o : UInt64) (ho : o.toNat + 8 ≤ 96) :
      byteArrayReadU64 ep'.data o.toNat = byteArrayReadU64 (c.acctOrEmpty mEp.key).data o.toNat := by
    have hRb : byteArrayReadU64 ep'.data o.toNat = sPost.readU64 (dataPtr (S.slots.slotPtr 1) + o) := by
      rw [hEpEq', ← hK1]
      exact slot_readU64_of_readback rb1 (by
        rw [hSz1]
        omega)
    have hPre := (S.facts 1 (by omega)).readU64 o (by
      rw [hSz1]
      omega)
    rw [hA1] at hPre
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := o) (by omega)
    have hEq : sPost.readU64 (dataPtr (S.slots.slotPtr 1) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + o) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 1) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 1)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hEpKeepByte _ (by omega)
    exact hRb.trans (hEq.trans hPre)
  -- Helper: match `pay` between `sPre` reads and `c.acctOrEmpty` reads
  let payC : UInt64 := UInt64.ofNat
    (batchPayoutNat (epQuotePot (c.acctOrEmpty mEp.key).data).toNat
      (bidAmount (c.acctOrEmpty mRec.key).data).toNat
      (epTotalBids (c.acctOrEmpty mEp.key).data).toNat
      (epVirtBids (c.acctOrEmpty mEp.key).data).toNat)
  have hPayEq : UInt64.ofNat (batchPayoutNat
      (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot)).toNat
      (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount)).toNat
      (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)).toNat
      (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)).toNat) = payC := by
    dsimp only [payC]
    rw [(S.facts 1 (by omega)).readU64 EpochOff.quotePot (by
        rw [hSz1]
        decide),
      (S.facts 2 (by omega)).readU64 BidOff.amount (by
        rw [hSz2]
        decide),
      (S.facts 1 (by omega)).readU64 EpochOff.totalBids (by
        rw [hSz1]
        decide),
      (S.facts 1 (by omega)).readU64 EpochOff.virtBids (by
        rw [hSz1]
        decide), hA1, hA2]
  -- Clean SPL / frame discharge for `0 < payC` and `payC = 0`
  have hEffEqSlot48 (j : Nat) (hj4 : 4 ≤ j) (hjLt : j < ms.length) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hjLt⟩).data.size x →
        sEff.mem x = S.slots.sPre.mem x := by
    intro x hx
    have hIJ := S.slots.slot_info (S.nonDup ⟨j, hjLt⟩)
    dsimp only at hIJ
    exact hFrPreEff x (by
      rintro (hLt | h0 | h1 | h2 | h2L | h3L)
      · unfold inSlotFull inSpanNat at hx
        omega
      · exact slot_inSlotFull_disjoint S hjLt (by omega : 0 < ms.length) (by omega) hx (by
          unfold inSpan at h0
          unfold inSlotFull inSpanNat
          rw [hSz0]
          have : (408 : UInt64).toNat = 408 := rfl
          omega)
      · exact slot_inSlotFull_disjoint S hjLt (by omega : 1 < ms.length) (by omega) hx (by
          unfold inSpan at h1
          unfold inSlotFull inSpanNat
          rw [hSz1]
          have : (112 : UInt64).toNat = 112 := rfl
          omega)
      · exact slot_inSlotFull_disjoint S hjLt (by omega : 2 < ms.length) (by omega) hx (by
          have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
            u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
          unfold inSpan at h2
          unfold inSlotFull inSpanNat
          rw [hSz2]
          have : (120 : UInt64).toNat = 120 := rfl
          omega)
      · exact slot_inSlotFull_disjoint S hjLt (by omega : 2 < ms.length) (by omega) hx (by
          have hL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
            u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
          unfold inSpan at h2L
          unfold inSlotFull inSpanNat
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
      · exact slot_inSlotFull_disjoint S hjLt (by omega : 3 < ms.length) (by omega) hx (by
          have hL3 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
            u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
          unfold inSpan at h3L
          unfold inSlotFull inSpanNat
          have : (8 : UInt64).toNat = 8 := rfl
          omega))
  have hPayPosCase : 0 < payC →
      (∃ v', (runReward c pid ms sg ix).accts (rewQuoteVault cfg0.data) = some v' ∧
        v'.data.size = 165 ∧
        payC.toNat ≤ (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount.toNat ∧
        v'.splAmount = (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount - payC) ∧
      (c.acctOrEmpty mDst.key).data.size = 165 ∧
      (∀ d', (runReward c pid ms sg ix).accts mDst.key = some d' → d'.data.size = 165) ∧
      (∀ k, k ≠ mCfg.key → k ≠ mEp.key → k ≠ mRec.key → k ≠ mBid.key →
        k ≠ rewQuoteVault cfg0.data → k ≠ mDst.key →
        (runReward c pid ms sg ix).accts k = c.accts k) := by
    intro hPosP
    rw [hPayEq, ite_eq_left hPosP] at hTail
    rcases (bind_ok_iff ..).mp hTail with ⟨_, _, h1, hTail⟩
    cases h1
    rcases (bind_ok_iff ..).mp hTail with ⟨_, _, h1, hTail⟩
    cases h1
    rcases (bind_ok_iff ..).mp hTail with ⟨_, sCpi, hTcs, hTail⟩
    rcases (bind_ok_iff ..).mp hTail with ⟨_, _, h1, hLog⟩
    cases h1
    have hLogMem : sPost.mem = sCpi.mem := by
      unfold log64 at hLog
      cases hLog
      rfl
    have hTokSplEff : readPubkey sEff (keyPtr (S.slots.slotPtr 8)) = splTokenProgId :=
      tokenTransferCheckedSigned_default_spl hHEff (by
        have := hSpEff.1
        omega) hSpEff.2 hI8.1 (by omega) hTcs
    have hTokKey : mQTok.key = splTokenProgId := by
      have hK8N : (keyPtr (S.slots.slotPtr 8)).toNat = (S.slots.slotPtr 8).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have hEq : readPubkey sEff (keyPtr (S.slots.slotPtr 8)) =
          readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 8)) :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx => hEffEqSlot48 8 (by decide) (by omega) x (by
          unfold inSpan at hx
          unfold inSlotFull inSpanNat
          have : (32 : UInt64).toNat = 32 := rfl
          omega)
      exact hK8.symm.trans ((S.facts 8 (by omega)).key.symm.trans (hEq.symm.trans hTokSplEff))
    have hDL5Eq : (sEff.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat =
        (S.slots.acct ⟨5, by omega⟩).data.size := by
      have h80 : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      have hEq : sEff.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => hEffEqSlot48 5 (by decide) (by omega) x (by
          unfold inSpan at hx
          unfold inSlotFull inSpanNat
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
      rw [hEq, (S.facts 5 (by omega)).dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hDL6Eq : (sEff.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset)).toNat =
        (S.slots.acct ⟨6, by omega⟩).data.size := by
      have h80 : (S.slots.slotPtr 6 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 6).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      have hEq : sEff.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => hEffEqSlot48 6 (by decide) (by omega) x (by
          unfold inSpan at hx
          unfold inSlotFull inSpanNat
          have : (8 : UInt64).toNat = 8 := rfl
          omega)
      rw [hEq, (S.facts 6 (by omega)).dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hDist56 : accKey sEff (S.slots.slotPtr 5) ≠ accKey sEff (S.slots.slotPtr 6) := by
      unfold accKey
      have hK5N : (keyPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have hK6N : (keyPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have hEq5 : readPubkey sEff (keyPtr (S.slots.slotPtr 5)) =
          readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx => hEffEqSlot48 5 (by decide) (by omega) x (by
          unfold inSpan at hx
          unfold inSlotFull inSpanNat
          have : (32 : UInt64).toNat = 32 := rfl
          omega)
      have hEq6 : readPubkey sEff (keyPtr (S.slots.slotPtr 6)) =
          readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 6)) :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx => hEffEqSlot48 6 (by decide) (by omega) x (by
          unfold inSpan at hx
          unfold inSlotFull inSpanNat
          have : (32 : UInt64).toNat = 32 := rfl
          omega)
      rw [hEq5, hEq6]
      exact hNe56
    have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hDisj56 : spansDisjoint (S.slots.slotPtr 5) 253 (S.slots.slotPtr 6) 253 :=
      S.slotSpanDisjoint (i := ⟨5, by omega⟩) (j := ⟨6, by omega⟩)
        (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 6))
        (by
          change 253 ≤ 88 + _ + 10240
          omega)
        (by
          change 253 ≤ 88 + _ + 10240
          omega)
    have hK0N : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hTcsSpec := tokenTransferCheckedSigned_general_ok_spec
      (defaultCpiHandler_satisfies_cpiPolicyAgave pid) hHEff
      (by
        have := hSpEff.1
        omega) hSpEff.2 hI8.1 (by omega) hTokSplEff
      hI5.1 (by
        rw [hDL5Eq]
        omega) hI6.1 (by
        rw [hDL6Eq]
        omega)
      hI7.1 (by omega) hI4.1 (by omega) (by omega) (by omega) hDist56 hDisj56 hTcs
    rcases hTcsSpec with ⟨_, _, _, _, _, _, _, _, _, _, hDL5Post, hDL6Post,
      _, _, _, _, _, _, _, _, _, _, _, _, hWr5Eff, hWr6Eff, _, _, _, _, _,
      _, hDL6Eff165, _, _, _⟩
    have hSz6 : (c.acctOrEmpty mDst.key).data.size = 165 := by
      rw [← hA6, ← hDL6Eq, hDL6Eff165]
      rfl
    have hWr5 : metaIsWritable ms (S.slots.key ⟨5, by omega⟩) = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hPrivEff
        (j := 5) (by omega) (S.slots.hNonDup ⟨5, by omega⟩ (S.nonDup ⟨5, by omega⟩))).mp hWr5Eff
    have hWr6 : metaIsWritable ms (S.slots.key ⟨6, by omega⟩) = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hPrivEff
        (j := 6) (by omega) (S.slots.hNonDup ⟨6, by omega⟩ (S.nonDup ⟨6, by omega⟩))).mp hWr6Eff
    have hPostSz (j : Fin ms.length) (hWrJ : metaIsWritable ms (S.slots.key j) = true)
        (hDLCpi : sCpi.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = 165) :
        ∀ a', (commitTx c ms sg sPost).accts (S.slots.key j) = some a' → a'.data.size = 165 := by
      intro a' hLk
      have hDLPost : sPost.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = 165 := by
        unfold SvmState.readU64 SvmState.readU32
        simp only [hLogMem]
        exact hDLCpi
      by_cases hLam : sPost.readU64 (S.slots.slotPtr j.val + ABI.accLamportsOffset) = 0
      · have hNone := commitTx_slot_reaped c ms sg sPost hWrJ j.isLt rfl
          (S.slots.hNonDup j (S.nonDup j)) hLam
        rw [hNone] at hLk
        cases hLk
      · have hLiveJ := commitTx_slot_live c ms sg sPost hWrJ j.isLt rfl
          (S.slots.hNonDup j (S.nonDup j)) hLam
        rw [hLiveJ] at hLk
        cases hLk
        change (readByteArray sPost (dataPtr (S.slots.slotPtr j.val))
          (sPost.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat).size = 165
        rw [hDLPost, readByteArray_size]
        rfl
    obtain ⟨⟨v', hVLk, hPayLe, hVSpl⟩, _⟩ := hSplPay hTokKey hPosP
    refine ⟨⟨v', hQVKey ▸ hVLk, ?_, hQVKey ▸ hPayLe, hQVKey ▸ hVSpl⟩, hSz6, ?_, ?_⟩
    · rw [hCommitEq] at hVLk
      exact hPostSz ⟨5, by omega⟩ hWr5 hDL5Post v' (hK5.symm ▸ hVLk)
    · intro d' hLk
      rw [hCommitEq] at hLk
      exact hPostSz ⟨6, by omega⟩ hWr6 hDL6Post d' (hK6.symm ▸ hLk)
    · intro k hk0 hk1 hk2 hk3 hk5 hk6
      rw [hCommitEq]
      exact accts_unchanged_of_accMem_dirty S hLive.1 hPostOut06 fun d hd _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun he => hk0 (he.symm.trans hK0)
        · exact fun he => hk1 (he.symm.trans hK1)
        · exact fun he => hk2 (he.symm.trans hK2)
        · exact fun he => hk3 (he.symm.trans hK3)
        · exact fun he => hk5 ((he.symm.trans hK5).trans hQVKey)
        · exact fun he => hk6 (he.symm.trans hK6)
  have hPay0Case : payC = 0 →
      (runReward c pid ms sg ix).accts (rewQuoteVault cfg0.data) = c.accts (rewQuoteVault cfg0.data) ∧
      (∀ k, k ≠ mCfg.key → k ≠ mEp.key → k ≠ mRec.key → k ≠ mBid.key →
        (runReward c pid ms sg ix).accts k = c.accts k) := by
    intro hP0
    have hNotPos : ¬ (payC > 0) := by
      rw [hP0]
      decide
    rw [hPayEq, ite_eq_right hNotPos] at hTail
    rcases (bind_ok_iff ..).mp hTail with ⟨_, _, h1, hLog⟩
    cases h1
    have hLogMem : sPost.mem = sEff.mem := by
      unfold log64 at hLog
      cases hLog
      rfl
    have hDirty : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots [0, 1, 2, 3]) := by
      intro x hx
      rw [congrFun hLogMem x]
      exact hFrPreEff x (by
        rintro (hLt | h0 | h1 | h2 | h2L | h3L)
        · exact hx (Or.inl hLt)
        · exact hx (Or.inr ⟨⟨0, by omega⟩, by simp, S.nonDup ⟨0, by omega⟩, by
            unfold inSpan at h0
            unfold inSlotFull inSpanNat
            dsimp only
            rw [hSz0]
            have : (408 : UInt64).toNat = 408 := rfl
            omega⟩)
        · exact hx (Or.inr ⟨⟨1, by omega⟩, by simp, S.nonDup ⟨1, by omega⟩, by
            unfold inSpan at h1
            unfold inSlotFull inSpanNat
            dsimp only
            rw [hSz1]
            have : (112 : UInt64).toNat = 112 := rfl
            omega⟩)
        · exact hx (Or.inr ⟨⟨2, by omega⟩, by simp, S.nonDup ⟨2, by omega⟩, by
            have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
              u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
            unfold inSpan at h2
            unfold inSlotFull inSpanNat
            dsimp only
            rw [hSz2]
            have : (120 : UInt64).toNat = 120 := rfl
            omega⟩)
        · exact hx (Or.inr ⟨⟨2, by omega⟩, by simp, S.nonDup ⟨2, by omega⟩, by
            have hL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
              u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
            unfold inSpan at h2L
            unfold inSlotFull inSpanNat
            dsimp only
            have : (8 : UInt64).toNat = 8 := rfl
            omega⟩)
        · exact hx (Or.inr ⟨⟨3, by omega⟩, by simp, S.nonDup ⟨3, by omega⟩, by
            have hL3 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
              u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
            unfold inSpan at h3L
            unfold inSlotFull inSpanNat
            dsimp only
            have : (8 : UInt64).toNat = 8 := rfl
            omega⟩))
    have hFr : ∀ k, k ≠ mCfg.key → k ≠ mEp.key → k ≠ mRec.key → k ≠ mBid.key →
        (runReward c pid ms sg ix).accts k = c.accts k := fun k hk0 hk1 hk2 hk3 => by
      rw [hCommitEq]
      exact accts_unchanged_of_memStackOr_dirty S hLive.1 hDirty fun d hd _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact fun he => hk0 (he.symm.trans hK0)
        · exact fun he => hk1 (he.symm.trans hK1)
        · exact fun he => hk2 (he.symm.trans hK2)
        · exact fun he => hk3 (he.symm.trans hK3)
    have hQVNe0 : rewQuoteVault cfg0.data ≠ mCfg.key := by
      rw [← hQVKey, ← hK5, ← hK0]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 0))
    have hQVNe1 : rewQuoteVault cfg0.data ≠ mEp.key := by
      rw [← hQVKey, ← hK5, ← hK1]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 1))
    have hQVNe2 : rewQuoteVault cfg0.data ≠ mRec.key := by
      rw [← hQVKey, ← hK5, ← hK2]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 2))
    have hQVNe3 : rewQuoteVault cfg0.data ≠ mBid.key := by
      rw [← hQVKey, ← hK5, ← hK3]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 3))
    exact ⟨hFr _ hQVNe0 hQVNe1 hQVNe2 hQVNe3, hFr⟩
  refine ⟨mEp.key, mRec.key, mBid.key, mDst.key, cfg', ep', bid',
    by
      rw [← hK0, ← hK1]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1)),
    by
      rw [← hK0, ← hK2]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 2)),
    by
      rw [← hK1, ← hK2]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (1 : Nat) ≠ 2)),
    by
      rw [← hK2, ← hK3]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (2 : Nat) ≠ 3)),
    by simp [hMs],
    by
      rw [← hQVKey, ← hK5, ← hK0]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 0)),
    by
      rw [← hQVKey, ← hK5, ← hK1]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 1)),
    by
      rw [← hQVKey, ← hK5, ← hK2]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 2)),
    by
      rw [← hQVKey, ← hK5, ← hK6]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 6)),
    hSet1, hA2 ▸ hRecOwn, hA2 ▸ hSz2, hRecMag, hRecCfg, hRecEp, hRecId,
    hRecNone, hBidLk, hBidKeep.1, hBidKeep.2, hCfgLk, hEpLk,
    by rw [hCfgEq', ← hK0, rb0.owner_eq, hA0, hCfgOwn],
    by
      rw [hCfgEq', ← hK0, rb0.data_size_eq, hSz0]
      rfl,
    ?_, ?_,
    hCfgKeepU64 RewOff.minBatchQuote (by decide),
    hCfgKeepU64 RewOff.reserveRateE6 (by decide),
    hCfgKeepPk RewOff.quoteVault (by decide),
    hCfgKeepPk RewOff.targetEscrow (by decide),
    hCfgKeepPk RewOff.activeEpochAcc (by decide),
    hCfgKeepU64 RewOff.activeQuote (by decide),
    by
      rw [hEpEq', ← hK1, rb1.owner_eq]
      rfl,
    by
      rw [hEpEq', ← hK1, rb1.data_size_eq, hSz1]
      rfl,
    ?_, ?_, ?_,
    hEpKeepU64 EpochOff.epochId (by decide),
    hEpKeepU64 EpochOff.quotePot (by decide),
    hEpKeepU64 EpochOff.virtBids (by decide),
    hEpKeepU64 EpochOff.totalBids (by decide),
    hEpKeepU64 EpochOff.quotePaid (by decide),
    hCBEq, hCBNW, hCBLe, hCQLe, hRollEq, hFinal, hNonFinal, hCons,
    hPayPosCase, hPay0Case⟩
  · have hRb : rewMagic cfg'.data = sPost.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) := by
      rw [hCfgEq', ← hK0]
      exact slot_readU32_of_readback rb0 (by
        rw [hSz0]
        decide)
    have hPre := (S.facts 0 (by omega)).readU32 RewOff.magic (by
      rw [hSz0]
      decide)
    rw [hA0] at hPre
    have hEq : sPost.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) =
        S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) :=
      readU32_eq_of_memEqRange (by
        rw [show RewOff.magic = 0 from rfl, UInt64.add_zero]
        omega) fun x hx => by
        rw [show RewOff.magic = 0 from rfl, UInt64.add_zero] at hx
        unfold inSpan at hx
        have : (4 : UInt64).toNat = 4 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hCfgKeepByte _ (by omega) (Or.inl (by omega))
    exact hRb.trans (hEq.trans hPre)
  · have hRb : rewBurnMode cfg'.data = sPost.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) := by
      rw [hCfgEq', ← hK0]
      exact slot_readU8_of_readback rb0 (by
        rw [hSz0]
        decide)
    have hPre := (S.facts 0 (by omega)).readU8 RewOff.burnMode (by
      rw [hSz0]
      decide)
    rw [hA0] at hPre
    exact hRb.trans ((hCfgKeepByte 5 (by decide) (Or.inl (by decide))).trans hPre)
  · have hRb : epMagic ep'.data = sPost.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) := by
      rw [hEpEq', ← hK1]
      exact slot_readU32_of_readback rb1 (by
        rw [hSz1]
        decide)
    have hPre := (S.facts 1 (by omega)).readU32 EpochOff.magic (by
      rw [hSz1]
      decide)
    rw [hA1] at hPre
    have hEq : sPost.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) =
        S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) :=
      readU32_eq_of_memEqRange (by
        rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero]
        omega) fun x hx => by
        rw [show EpochOff.magic = 0 from rfl, UInt64.add_zero] at hx
        unfold inSpan at hx
        have : (4 : UInt64).toNat = 4 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 1) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 1)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hEpKeepByte _ (by omega)
    exact hRb.trans (hEq.trans hPre)
  · have hRb : epCfg ep'.data = readPubkey sPost (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) := by
      rw [hEpEq', ← hK1]
      exact slot_readPubkey_of_readback rb1 (by
        rw [hSz1]
        decide)
    have hPre := (S.facts 1 (by omega)).readPubkey EpochOff.cfg (by
      rw [hSz1]
      decide)
    rw [hA1] at hPre
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := EpochOff.cfg) (by
      have : EpochOff.cfg.toNat = 8 := rfl
      omega)
    have hEq : readPubkey sPost (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) :=
      readPubkey_eq_of_memEqRange (by
        have : EpochOff.cfg.toNat = 8 := rfl
        omega) fun x hx => by
        unfold inSpan at hx
        have : (32 : UInt64).toNat = 32 := rfl
        have : EpochOff.cfg.toNat = 8 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 1) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 1)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        rw [hD]
        exact hEpKeepByte _ (by omega)
    exact hRb.trans (hEq.trans hPre)
  · have hRb : epSettled ep'.data = sPost.readU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) := by
      rw [hEpEq', ← hK1]
      exact slot_readU8_of_readback rb1 (by
        rw [hSz1]
        decide)
    have hPre := (S.facts 1 (by omega)).readU8 EpochOff.settled (by
      rw [hSz1]
      decide)
    rw [hA1] at hPre
    exact hRb.trans ((hEpKeepByte 4 (by decide)).trans (hPre.trans hSet1))

end Percolator.Reward.Proofs
