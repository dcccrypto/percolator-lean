import Percolator.Reward.Proofs.RewardBidCore

/-!
# Percolator.Reward.Proofs.RewardBid

Universal proofs and concrete outer-existential non-vacuity witnesses for Op 2 (`SubmitBid`)
directly over REAL compiled `Percolator.RewardModule.dispatch`, including exact Agave SPL Token v1
delegate-precedence authority (`rewSplV1AuthOk`), exact escrow debit/credit, fresh & existing
receipt branches, Nat no-overflow bounds, strict 4-account frame, and `AgaveTxBounds` alias
rejection.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

/-! ### 1. Post-Receipt SPL Transfer, Accounting, Commit Lifting & 4-Account Frame -/

private theorem submitBid_post_cpi_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hLive : RewardSplLive c ms) (hLen8 : 8 ≤ ms.length)
    {sRec sPost : SvmState} {amt epId prevAmt : UInt64}
    (_hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408)
    (hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112)
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120)
    (hWr1 : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true)
    (hWr2 : metaIsWritable ms (S.slots.key ⟨2, by omega⟩) = true)
    (hNe45 : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) ≠
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)))
    (hRecSp : sRec.stackSp = S.slots.sPre.stackSp - 40)
    (hRecHand : sRec.cpiHandler = defaultCpiHandler)
    (hRecPriv : sRec.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hFrRec : MemStackOr S.slots.sPre sRec (fun x => inSpan (dataPtr (S.slots.slotPtr 2)) 120 x))
    (hRecMag : sRec.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) = MAGIC_BID)
    (hRecCfg : readPubkey sRec (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) = S.slots.key ⟨0, by omega⟩)
    (hRecEp : readPubkey sRec (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) = S.slots.key ⟨1, by omega⟩)
    (hRecBid : readPubkey sRec (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) = S.slots.key ⟨3, by omega⟩)
    (hRecId : sRec.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.epochId) = epId)
    (hRecAmt : sRec.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount) = prevAmt)
    (hTail :
      let cData := dataPtr (S.slots.slotPtr 0)
      let eData := dataPtr (S.slots.slotPtr 1)
      let rData := dataPtr (S.slots.slotPtr 2)
      (do
        let preBal ← loadU64 (dataPtr (S.slots.slotPtr 5)) 64
        let tDec ← loadU8 cData RewOff.targetDecimals
        CPI.tokenTransferChecked (S.slots.slotPtr 7) (S.slots.slotPtr 4) (S.slots.slotPtr 6)
          (S.slots.slotPtr 5) (S.slots.slotPtr 3) amt tDec
        let postBal ← loadU64 (dataPtr (S.slots.slotPtr 5)) 64
        let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
        SolanaM.require (received > 0) PErr.invalidParams
        let newTotBids ← checkedAdd64 (← loadU64 eData EpochOff.totalBids) received
        let virtBids ← loadU64 eData EpochOff.virtBids
        let _ ← checkedAdd64 newTotBids virtBids
        let newRecAmt ← checkedAdd64 (← loadU64 rData BidOff.amount) received
        storeU64 eData EpochOff.totalBids newTotBids
        storeU64 rData BidOff.amount newRecAmt
        log64 EVT_SUBMIT_BID epId received newRecAmt newTotBids) sRec = .ok () sPost) :
    let e0 := (S.slots.acct ⟨1, by omega⟩).data
    S.slots.key ⟨7, by omega⟩ = splTokenProgId ∧
    rewSplV1AuthOk (S.slots.acct ⟨4, by omega⟩) (S.slots.key ⟨3, by omega⟩) amt ∧
    (∃ src', (commitTx c ms sg sPost).accts (S.slots.key ⟨4, by omega⟩) = some src' ∧
      amt.toNat ≤ (S.slots.acct ⟨4, by omega⟩).splAmount.toNat ∧
      src'.splAmount = (S.slots.acct ⟨4, by omega⟩).splAmount - amt) ∧
    (∃ esc', (commitTx c ms sg sPost).accts (S.slots.key ⟨5, by omega⟩) = some esc' ∧
      (S.slots.acct ⟨5, by omega⟩).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
      esc'.splAmount = (S.slots.acct ⟨5, by omega⟩).splAmount + amt) ∧
    (∃ ep' rec',
      (commitTx c ms sg sPost).accts (S.slots.key ⟨1, by omega⟩) = some ep' ∧
      (commitTx c ms sg sPost).accts (S.slots.key ⟨2, by omega⟩) = some rec' ∧
      epTotalBids ep'.data = epTotalBids e0 + amt ∧
      (epTotalBids e0).toNat + amt.toNat + (epVirtBids e0).toNat < 2 ^ 64 ∧
      bidMagic rec'.data = MAGIC_BID ∧ bidCfg rec'.data = S.slots.key ⟨0, by omega⟩ ∧
      bidEpochAcc rec'.data = S.slots.key ⟨1, by omega⟩ ∧
      bidBidder rec'.data = S.slots.key ⟨3, by omega⟩ ∧
      bidEpochId rec'.data = epId ∧
      bidAmount rec'.data = prevAmt + amt ∧
      prevAmt.toNat + amt.toNat < 2 ^ 64) ∧
    (∀ k, k ≠ S.slots.key ⟨1, by omega⟩ → k ≠ S.slots.key ⟨2, by omega⟩ →
      k ≠ S.slots.key ⟨4, by omega⟩ → k ≠ S.slots.key ⟨5, by omega⟩ →
      (commitTx c ms sg sPost).accts k = c.accts k) := by
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hSpPre : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
  have hSpRecVal : sRec.stackSp = STACK_MEM_HI - 40 := hRecSp.trans (by rw [hSpPre])
  have hSpLo : 376 ≤ sRec.stackSp.toNat := by
    rw [hSpRecVal]
    decide
  have hSpHi : sRec.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSpRecVal]
    decide
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  have hInfo4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  have hInfo5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
  have hInfo6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
  have hInfo7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
  dsimp only at hInfo0 hInfo1 hInfo2 hInfo3 hInfo4 hInfo5 hInfo6 hInfo7 hTail
  have hRecEqSlot {j : Nat} (hj : j < ms.length) (hne : j ≠ 2) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x →
        sRec.mem x = S.slots.sPre.mem x := by
    intro x hx
    have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIj
    apply hFrRec x
    rintro (hLt | hIn2)
    · unfold inSlotFull inSpanNat at hx
      omega
    · have hIn2F : inSlotFull (S.slots.slotPtr 2) (S.slots.acct ⟨2, by omega⟩).data.size x := by
        have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        unfold inSlotFull inSpanNat
        unfold inSpan at hIn2
        change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 120 at hIn2
        omega
      exact slot_inSlotFull_disjoint S (i := j) (j := 2) hj (by omega) hne hx hIn2F
  have hRdRecPre {j : Nat} (hj : j < ms.length) (hne : j ≠ 2) {p : Ptr}
      (hp1 : (S.slots.slotPtr j).toNat ≤ p.toNat)
      (hp2 : p.toNat + 8 ≤ (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size) :
      sRec.readU64 p = S.slots.sPre.readU64 p := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIj
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hRecEqSlot hj hne x (by
      unfold inSlotFull inSpanNat
      unfold inSpan at hx
      change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 at hx
      omega))
  have hPkRecPre {j : Nat} (hj : j < ms.length) (hne : j ≠ 2) {p : Ptr}
      (hp1 : (S.slots.slotPtr j).toNat ≤ p.toNat)
      (hp2 : p.toNat + 32 ≤ (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size) :
      readPubkey sRec p = readPubkey S.slots.sPre p := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIj
    exact readPubkey_eq_of_mem_agree (by omega) (fun x hx => hRecEqSlot hj hne x (by
      unfold inSlotFull
      unfold inSpanNat at hx ⊢
      omega))
  rcases (bind_ok_iff ..).mp hTail with ⟨preBal, _, hLdPre, hTail⟩
  cases hLdPre
  rcases (bind_ok_iff ..).mp hTail with ⟨tDec, _, hLdDec, hTail⟩
  cases hLdDec
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sCpi, hXfer, hTail⟩
  have hTokSplRec : accKey sRec (S.slots.slotPtr 7) = splTokenProgId :=
    tokenTransferChecked_default_spl hRecHand hSpLo hSpHi hInfo7.1 (by omega) hXfer
  have hK7 : (keyPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hTokKey : S.slots.key ⟨7, by omega⟩ = splTokenProgId := by
    have h1 := hPkRecPre (j := 7) (by omega) (by decide) (p := keyPtr (S.slots.slotPtr 7)) (by omega) (by omega)
    exact (S.facts 7 (by omega)).key.symm.trans (h1.symm.trans hTokSplRec)
  have hSplAuth := submitBid_spl_auth S hLen8 hTokKey hSz2 hFrRec hRecHand hSpLo hSpHi hXfer
  have hK4 : (keyPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hK5 : (keyPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hDist45 : accKey sRec (S.slots.slotPtr 4) ≠ accKey sRec (S.slots.slotPtr 5) := by
    unfold accKey
    rw [hPkRecPre (j := 4) (by omega) (by decide) (by omega) (by omega),
      hPkRecPre (j := 5) (by omega) (by decide) (by omega) (by omega)]
    exact hNe45
  have hDL4Eq : (sRec.readU64 (S.slots.slotPtr 4 + ABI.accDataLenOffset)).toNat =
      (S.slots.acct ⟨4, by omega⟩).data.size := by
    have h80 : (S.slots.slotPtr 4 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 4).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    rw [hRdRecPre (j := 4) (by omega) (by decide) (by omega) (by omega),
      (S.facts 4 (by omega)).dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hDL5Eq : (sRec.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat =
      (S.slots.acct ⟨5, by omega⟩).data.size := by
    have h80 : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    rw [hRdRecPre (j := 5) (by omega) (by decide) (by omega) (by omega),
      (S.facts 5 (by omega)).dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hDisj45 : spansDisjoint (S.slots.slotPtr 4) 253 (S.slots.slotPtr 5) 253 :=
    S.slotSpanDisjoint (i := ⟨4, by omega⟩) (j := ⟨5, by omega⟩) (fun h => by cases h)
      (by
        unfold FrameAuto.slotSize
        have h253 : (253 : UInt64).toNat = 253 := rfl
        omega) (by
        unfold FrameAuto.slotSize
        have h253 : (253 : UInt64).toNat = 253 := rfl
        omega)
  have hXferSpec := tokenTransferChecked_general_ok
    (defaultCpiHandler_satisfies_cpiPolicyAgave pid) hRecHand hSpLo hSpHi
    hInfo7.1 (by omega) hTokSplRec
    hInfo4.1 (by
        rw [hDL4Eq]
        omega) hInfo5.1 (by
        rw [hDL5Eq]
        omega)
    hInfo6.1 (by omega) hInfo3.1 (by omega) hDist45 hDisj45 hXfer
  rcases hXferSpec with ⟨_, _, _, _, hAmtLe4, hAddLt5, hBal4, hBal5, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hWr4Rec, hWr5Rec, _, hCpiFr, _, hOwn4Rec, _,
    hDL4Rec165, hDL5Rec165, _, _, hLamTrans⟩
  have hSz4 : (S.slots.acct ⟨4, by omega⟩).data.size = 165 := by
    rw [← hDL4Eq, hDL4Rec165]
    rfl
  have hSz5 : (S.slots.acct ⟨5, by omega⟩).data.size = 165 := by
    rw [← hDL5Eq, hDL5Rec165]
    rfl
  have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD5 : (dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  rcases (bind_ok_iff ..).mp hTail with ⟨postBal, _, hLdPost, hTail⟩
  cases hLdPost
  rcases (bind_ok_iff ..).mp hTail with ⟨received, sSub, hSub, hTail⟩
  obtain ⟨hRcvEq, _, hSSub⟩ := bid_chkSub hSub
  subst hRcvEq
  rw [hSSub] at hTail
  rcases (bind_ok_iff ..).mp hTail with ⟨_, _, hReqPos, hTail⟩
  rw [(rew_req_elim hReqPos).2] at hTail
  rcases (bind_ok_iff ..).mp hTail with ⟨curTB, _, hLdTB, hTail⟩
  cases hLdTB
  rcases (bind_ok_iff ..).mp hTail with ⟨newTB, sAdd1, hAdd1, hTail⟩
  obtain ⟨hNTBEq, hTBNW, hSA1⟩ := bid_chkAdd hAdd1
  subst hNTBEq
  rw [hSA1] at hTail
  rcases (bind_ok_iff ..).mp hTail with ⟨virtBids, _, hLdVB, hTail⟩
  cases hLdVB
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sAdd2, hAdd2, hTail⟩
  obtain ⟨_, hVBNW, hSA2⟩ := bid_chkAdd hAdd2
  rw [hSA2] at hTail
  rcases (bind_ok_iff ..).mp hTail with ⟨curRA, _, hLdRA, hTail⟩
  cases hLdRA
  rcases (bind_ok_iff ..).mp hTail with ⟨newRA, sAdd3, hAdd3, hTail⟩
  obtain ⟨hNRAEq, hRANW, hSA3⟩ := bid_chkAdd hAdd3
  subst hNRAEq
  rw [hSA3] at hTail
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sW1, hSt1, hTail⟩
  have hsW1 := rew_st64_elim hSt1
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sW2, hSt2, hLog⟩
  have hsW2 := rew_st64_elim hSt2
  have hLogMem : sPost.mem = sW2.mem := by
    unfold log64 at hLog
    cases hLog
    rfl
  have hRcvAmt : sCpi.readU64 (dataPtr (S.slots.slotPtr 5) + 64) -
      sRec.readU64 (dataPtr (S.slots.slotPtr 5) + 64) = amt := by
    change splBalance sCpi (S.slots.slotPtr 5) - splBalance sRec (S.slots.slotPtr 5) = amt
    rw [hBal5]
    apply UInt64.toNat_inj.mp
    have hLe : splBalance sRec (S.slots.slotPtr 5) ≤ splBalance sRec (S.slots.slotPtr 5) + amt :=
      UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAddLt5]
          omega)
    rw [UInt64.toNat_sub_of_le _ _ hLe, UInt64.toNat_add, Nat.mod_eq_of_lt hAddLt5]
    omega
  rw [hRcvAmt] at hTBNW hVBNW hRANW hsW1 hsW2
  have hCpiOut {x : Ptr} (hLo : ACC_MEM_LO.toNat ≤ x.toNat)
      (hOut4 : ¬ inSlotFull (S.slots.slotPtr 4) (S.slots.acct ⟨4, by omega⟩).data.size x)
      (hOut5 : ¬ inSlotFull (S.slots.slotPtr 5) (S.slots.acct ⟨5, by omega⟩).data.size x) :
      sCpi.mem x = sRec.mem x := by
    apply hCpiFr x hLo
    unfold SplTransferFootprintGen
    rintro (h1 | h2 | h3 | h4)
    · apply hOut4
      unfold inSlotFull inSpanNat
      unfold inSpan at h1
      have hA : (dataPtr (S.slots.slotPtr 4) + 64).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      change (dataPtr (S.slots.slotPtr 4) + 64).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 4) + 64).toNat + 65 at h1
      omega
    · apply hOut5
      unfold inSlotFull inSpanNat
      unfold inSpan at h2
      have hA : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
      change (dataPtr (S.slots.slotPtr 5) + 64).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 5) + 64).toNat + 8 at h2
      omega
    · apply hOut4
      unfold inSlotFull inSpanNat
      unfold inSpan at h3
      have hA : (S.slots.slotPtr 4 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 4).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      change (S.slots.slotPtr 4 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 4 + ABI.accLamportsOffset).toNat + 8 at h3
      omega
    · apply hOut5
      unfold inSlotFull inSpanNat
      unfold inSpan at h4
      have hA : (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 5).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      change (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat + 8 at h4
      omega
  have hCpiSlot {j : Nat} (hj : j < ms.length) (hne4 : j ≠ 4) (hne5 : j ≠ 5) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x → sCpi.mem x = sRec.mem x := by
    intro x hx
    have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIj
    exact hCpiOut (by
        unfold inSlotFull inSpanNat at hx
        omega)
      (fun h4 => slot_inSlotFull_disjoint S hj (by omega) hne4 hx h4)
      (fun h5 => slot_inSlotFull_disjoint S hj (by omega) hne5 hx h5)
  have hA1TB : (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 64 := by
    have h := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := EpochOff.totalBids)
      (by
          change (dataPtr (S.slots.slotPtr 1)).toNat + 64 < 2 ^ 64
          omega)
    exact h
  have hA1VB : (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 56 := by
    have h := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := EpochOff.virtBids)
      (by
          change (dataPtr (S.slots.slotPtr 1)).toNat + 56 < 2 ^ 64
          omega)
    exact h
  have hA2Amt : (dataPtr (S.slots.slotPtr 2) + BidOff.amount).toNat = (dataPtr (S.slots.slotPtr 2)).toNat + 112 := by
    have h := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 2)) (b := BidOff.amount)
      (by
          change (dataPtr (S.slots.slotPtr 2)).toNat + 112 < 2 ^ 64
          omega)
    exact h
  have hN8 : (8 : UInt64).toNat = 8 := rfl
  have hCpiTB : sCpi.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) =
      epTotalBids (S.slots.acct ⟨1, by omega⟩).data := by
    rw [readU64_eq_of_memEqRange (s1 := sCpi) (s2 := S.slots.sPre) (by omega) (fun x hx => by
      have hxF : inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x := by
        unfold inSlotFull inSpanNat
        unfold inSpan at hx
        omega
      exact (hCpiSlot (j := 1) (by omega) (by decide) (by decide) x hxF).trans
        (hRecEqSlot (j := 1) (by omega) (by decide) x hxF))]
    exact (S.facts 1 (by omega)).readU64 64 (by
      rw [hSz1]
      decide)
  have hCpiVB : sCpi.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids) =
      epVirtBids (S.slots.acct ⟨1, by omega⟩).data := by
    rw [readU64_eq_of_memEqRange (s1 := sCpi) (s2 := S.slots.sPre) (by omega) (fun x hx => by
      have hxF : inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x := by
        unfold inSlotFull inSpanNat
        unfold inSpan at hx
        omega
      exact (hCpiSlot (j := 1) (by omega) (by decide) (by decide) x hxF).trans
        (hRecEqSlot (j := 1) (by omega) (by decide) x hxF))]
    exact (S.facts 1 (by omega)).readU64 56 (by
      rw [hSz1]
      decide)
  have hCpiRA : sCpi.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount) = prevAmt := by
    rw [readU64_eq_of_memEqRange (s1 := sCpi) (s2 := sRec) (by omega) (fun x hx =>
      hCpiSlot (j := 2) (by omega) (by decide) (by decide) x (by
        unfold inSlotFull inSpanNat
        unfold inSpan at hx
        omega))]
    exact hRecAmt
  rw [hCpiTB] at hTBNW hVBNW hsW1
  rw [hCpiVB] at hVBNW
  rw [hCpiRA] at hRANW hsW2
  have hTotSumLt : (epTotalBids (S.slots.acct ⟨1, by omega⟩).data).toNat + amt.toNat +
      (epVirtBids (S.slots.acct ⟨1, by omega⟩).data).toNat < 2 ^ 64 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hTBNW] at hVBNW
    exact hVBNW
  have hW1In1 : ∀ x, inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) 8 x →
      inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x := fun x hx => by
    unfold inSlotFull inSpanNat
    unfold inSpan at hx
    omega
  have hW2In2 : ∀ x, inSpan (dataPtr (S.slots.slotPtr 2) + BidOff.amount) 8 x →
      inSlotFull (S.slots.slotPtr 2) (S.slots.acct ⟨2, by omega⟩).data.size x := fun x hx => by
    unfold inSlotFull inSpanNat
    unfold inSpan at hx
    omega
  have hPostEqCpiOf {x : Ptr}
      (hNot1 : ¬ inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x)
      (hNot2 : ¬ inSlotFull (S.slots.slotPtr 2) (S.slots.acct ⟨2, by omega⟩).data.size x) :
      sPost.mem x = sCpi.mem x := by
    rw [congrFun hLogMem x, hsW2, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => hNot2 (hW2In2 x h)),
      hsW1, mem_writeU64_outside_span _ _ _ _ (by omega) (fun h => hNot1 (hW1In1 x h))]
  have hMemDirty : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ S.slots.inDirtySlots [1, 2, 4, 5] x →
      sPost.mem x = S.slots.sPre.mem x := by
    intro x hLo hx
    have hNot1 : ¬ inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x := fun h =>
      hx ⟨⟨1, by omega⟩, by simp, S.nonDup ⟨1, by omega⟩, h⟩
    have hNot2 : ¬ inSlotFull (S.slots.slotPtr 2) (S.slots.acct ⟨2, by omega⟩).data.size x := fun h =>
      hx ⟨⟨2, by omega⟩, by simp, S.nonDup ⟨2, by omega⟩, h⟩
    have hNot4 : ¬ inSlotFull (S.slots.slotPtr 4) (S.slots.acct ⟨4, by omega⟩).data.size x := fun h =>
      hx ⟨⟨4, by omega⟩, by simp, S.nonDup ⟨4, by omega⟩, h⟩
    have hNot5 : ¬ inSlotFull (S.slots.slotPtr 5) (S.slots.acct ⟨5, by omega⟩).data.size x := fun h =>
      hx ⟨⟨5, by omega⟩, by simp, S.nonDup ⟨5, by omega⟩, h⟩
    rw [hPostEqCpiOf hNot1 hNot2, hCpiOut hLo hNot4 hNot5]
    apply hFrRec x
    rintro (hLt | hIn2)
    · omega
    · apply hNot2
      unfold inSlotFull inSpanNat
      unfold inSpan at hIn2
      change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 120 at hIn2
      omega
  have hFrame : ∀ k, k ≠ S.slots.key ⟨1, by omega⟩ → k ≠ S.slots.key ⟨2, by omega⟩ →
      k ≠ S.slots.key ⟨4, by omega⟩ → k ≠ S.slots.key ⟨5, by omega⟩ →
      (commitTx c ms sg sPost).accts k = c.accts k := fun k h1 h2 h4 h5 => by
    apply accts_unchanged_of_accMem_dirty S hLive.1 hMemDirty
    intro d hMem hd hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact h1 hEq.symm
    · exact h2 hEq.symm
    · exact h4 hEq.symm
    · exact h5 hEq.symm
  have hWr4 : metaIsWritable ms (S.slots.key ⟨4, by omega⟩) = true :=
    (accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hRecPriv
      (j := 4) (by omega) (S.slots.hNonDup ⟨4, by omega⟩ (S.nonDup ⟨4, by omega⟩))).mp hWr4Rec
  have hWr5 : metaIsWritable ms (S.slots.key ⟨5, by omega⟩) = true :=
    (accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hRecPriv
      (j := 5) (by omega) (S.slots.hNonDup ⟨5, by omega⟩ (S.nonDup ⟨5, by omega⟩))).mp hWr5Rec
  have hBal4Pre : splBalance sRec (S.slots.slotPtr 4) = (S.slots.acct ⟨4, by omega⟩).splAmount := by
    unfold splBalance ChainAcct.splAmount
    have h64 : (dataPtr (S.slots.slotPtr 4) + 64).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 64 :=
      u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
    rw [hRdRecPre (j := 4) (by omega) (by decide) (p := dataPtr (S.slots.slotPtr 4) + 64) (by omega) (by omega)]
    exact (S.facts 4 (by omega)).readU64 64 (by
      rw [hSz4]
      decide)
  have hBal5Pre : splBalance sRec (S.slots.slotPtr 5) = (S.slots.acct ⟨5, by omega⟩).splAmount := by
    unfold splBalance ChainAcct.splAmount
    have h64 : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
      u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
    rw [hRdRecPre (j := 5) (by omega) (by decide) (p := dataPtr (S.slots.slotPtr 5) + 64) (by omega) (by omega)]
    exact (S.facts 5 (by omega)).readU64 64 (by
      rw [hSz5]
      decide)
  have hSlotCpiEq (j : Nat) (hj : j < ms.length) (hne1 : j ≠ 1) (hne2 : j ≠ 2) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x → sPost.mem x = sCpi.mem x :=
    fun x hx => hPostEqCpiOf
      (fun h1 => slot_inSlotFull_disjoint S hj (by omega) hne1 hx h1)
      (fun h2 => slot_inSlotFull_disjoint S hj (by omega) hne2 hx h2)
  have hLam4Pre : sRec.readU64 (S.slots.slotPtr 4 + ABI.accLamportsOffset) =
      (S.slots.acct ⟨4, by omega⟩).lamports := by
    have h72 : (S.slots.slotPtr 4 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 4).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    rw [hRdRecPre (j := 4) (by omega) (by decide) (by omega) (by omega)]
    exact (S.facts 4 (by omega)).lamports
  have hLam5Pre : sRec.readU64 (S.slots.slotPtr 5 + ABI.accLamportsOffset) =
      (S.slots.acct ⟨5, by omega⟩).lamports := by
    have h72 : (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 5).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    rw [hRdRecPre (j := 5) (by omega) (by decide) (by omega) (by omega)]
    exact (S.facts 5 (by omega)).lamports
  have hOwn4Pre : (S.slots.acct ⟨4, by omega⟩).owner = splTokenProgId := by
    have hO : (ownerPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    have hEq := hPkRecPre (j := 4) (by omega) (by decide) (p := ownerPtr (S.slots.slotPtr 4)) (by omega) (by omega)
    exact (S.facts 4 (by omega)).owner.symm.trans (hEq.symm.trans hOwn4Rec)
  have hNat4Pre : sRec.readU32 (dataPtr (S.slots.slotPtr 4) + 109) = (S.slots.acct ⟨4, by omega⟩).splIsNative := by
    have h109 : (dataPtr (S.slots.slotPtr 4) + 109).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 109 :=
      u64_add_ofNat_toNat_noWrap (k := 109) (by omega)
    rw [readU32_eq_of_memEqRange (s1 := sRec) (s2 := S.slots.sPre) (by omega) (fun x hx =>
      hRecEqSlot (j := 4) (by omega) (by decide) x (by
        unfold inSlotFull inSpanNat
        unfold inSpan at hx
        have h4n : (4 : UInt64).toNat = 4 := rfl
        omega))]
    exact (S.facts 4 (by omega)).readU32 109 (by
      rw [hSz4]
      decide)
  have hLam4Nz : sPost.readU64 (S.slots.slotPtr 4 + ABI.accLamportsOffset) ≠ 0 := by
    have h72 : (S.slots.slotPtr 4 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 4).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hRd : sPost.readU64 (S.slots.slotPtr 4 + ABI.accLamportsOffset) =
        sCpi.readU64 (S.slots.slotPtr 4 + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hSlotCpiEq 4 (by omega) (by decide) (by decide) x (by
        unfold inSlotFull inSpanNat
        unfold inSpan at hx
        omega))
    rw [hRd]
    unfold SplTransferLamports TransferLamports at hLamTrans
    rw [hNat4Pre, hLam4Pre] at hLamTrans
    have hLam4Old : (S.slots.acct ⟨4, by omega⟩).lamports ≠ 0 :=
      live_of_size_ne_zero hLive.1 hWr4 (by
          change (S.slots.acct ⟨4, by omega⟩).data.size ≠ 0
          omega)
    by_cases hNat0 : (S.slots.acct ⟨4, by omega⟩).splIsNative = 0
    · rw [ite_eq_left hNat0] at hLamTrans
      intro hZ
      have h1 := hLamTrans.1
      rw [hZ] at h1
      exact hLam4Old (UInt64.toNat_inj.mp (by omega))
    · rw [ite_eq_right hNat0] at hLamTrans
      have hSplLt : (S.slots.acct ⟨4, by omega⟩).splAmount < (S.slots.acct ⟨4, by omega⟩).lamports := by
        cases hAc : c.accts (S.slots.key ⟨4, by omega⟩) with
        | none =>
          have hSz := hSz4
          simp [TxSlotBundle.acct, Chain.acctOrEmpty, hAc] at hSz
        | some a =>
          have hEqA : S.slots.acct ⟨4, by omega⟩ = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hAc]
          rw [hEqA] at hOwn4Pre hSz4 hNat0 ⊢
          exact hLive.2 (S.slots.key ⟨4, by omega⟩) hWr4 a hAc hOwn4Pre hSz4 hNat0
      intro hZ
      have h1 := hLamTrans.1
      rw [hZ] at h1
      have hAL := UInt64.lt_iff_toNat_lt.mp hSplLt
      have hLe4 : amt.toNat ≤ ((S.slots.acct ⟨4, by omega⟩).splAmount).toNat := by
        rw [← hBal4Pre]
        exact hAmtLe4
      have h0n : (0 : UInt64).toNat = 0 := rfl
      omega
  have hLam5Nz : sPost.readU64 (S.slots.slotPtr 5 + ABI.accLamportsOffset) ≠ 0 := by
    have h72 : (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 5).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hRd : sPost.readU64 (S.slots.slotPtr 5 + ABI.accLamportsOffset) =
        sCpi.readU64 (S.slots.slotPtr 5 + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hSlotCpiEq 5 (by omega) (by decide) (by decide) x (by
        unfold inSlotFull inSpanNat
        unfold inSpan at hx
        omega))
    rw [hRd]
    have hLT5 := hLamTrans.2
    rw [hLam5Pre] at hLT5
    have hLam5Old : (S.slots.acct ⟨5, by omega⟩).lamports ≠ 0 :=
      live_of_size_ne_zero hLive.1 hWr5 (by
        change (S.slots.acct ⟨5, by omega⟩).data.size ≠ 0
        omega)
    intro hZ
    rw [hZ] at hLT5
    have h0n : (0 : UInt64).toNat = 0 := rfl
    have hOldPos : 0 < (S.slots.acct ⟨5, by omega⟩).lamports.toNat :=
      Classical.byContradiction fun hLe => hLam5Old (UInt64.toNat_inj.mp (by omega))
    omega
  obtain ⟨src', hSrcLk, hSrcAmt⟩ := submitBid_commit_tok S hLen8 (j := 4) (by omega) (by decide) (by decide)
    hSz4 hWr4 hLam4Nz (hRecEqSlot (j := 4) (by omega) (by decide))
    (hSlotCpiEq 4 (by omega) (by decide) (by decide)) hCpiFr
  obtain ⟨esc', hEscLk, hEscAmt⟩ := submitBid_commit_tok S hLen8 (j := 5) (by omega) (by decide) (by decide)
    hSz5 hWr5 hLam5Nz (hRecEqSlot (j := 5) (by omega) (by decide))
    (hSlotCpiEq 5 (by omega) (by decide) (by decide)) hCpiFr
  obtain ⟨ep', hEpLk, _, hEpRd64, _⟩ := submitBid_commit_state S hLive hLen8 hSz1 hSz2 hA1TB hA2Amt
    hFrRec (fun hj h4 h5 => hCpiSlot hj h4 h5) hsW1 hsW2 hLogMem 1 (by omega) (by decide) (by decide)
    (by decide) hSz1 hWr1
  obtain ⟨rec', hRecLk, hRecRd32, hRecRd64, hRecRdPk⟩ := submitBid_commit_state S hLive hLen8 hSz1 hSz2 hA1TB hA2Amt
    hFrRec (fun hj h4 h5 => hCpiSlot hj h4 h5) hsW1 hsW2 hLogMem 2 (by omega) (by decide) (by decide)
    (by decide) hSz2 hWr2
  have hPostRecPre (off len : Nat) (ho : off + len ≤ 112) :
      ∀ x, (dataPtr (S.slots.slotPtr 2)).toNat + off ≤ x.toNat ∧
        x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + (off + len) → sPost.mem x = sRec.mem x := by
    intro x hx
    have hxF : inSlotFull (S.slots.slotPtr 2) (S.slots.acct ⟨2, by omega⟩).data.size x := by
      unfold inSlotFull inSpanNat
      omega
    rw [congrFun hLogMem x, hsW2,
      mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
        unfold inSpan at hin
        omega),
      hsW1, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin =>
        slot_inSlotFull_disjoint S (i := 2) (j := 1) (by omega) (by omega) (by decide) hxF (hW1In1 x hin)),
      hCpiSlot (j := 2) (by omega) (by decide) (by decide) x hxF]
  refine ⟨hTokKey, hSplAuth,
    ⟨src', hSrcLk, hBal4Pre ▸ hAmtLe4, hSrcAmt.trans (hBal4.trans (by rw [hBal4Pre]))⟩,
    ⟨esc', hEscLk, hBal5Pre ▸ hAddLt5, hEscAmt.trans (hBal5.trans (by rw [hBal5Pre]))⟩,
    ⟨ep', rec', hEpLk, hRecLk, ?_, hTotSumLt, ?_, ?_, ?_, ?_, ?_, ?_, hRANW⟩, hFrame⟩
  · unfold epTotalBids
    rw [show EpochOff.totalBids.toNat = 64 from rfl, hEpRd64 64 (by decide)]
    have hEq := readU64_eq_of_memEqRange (s1 := sPost) (s2 := sW1)
      (a := dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)
      (by omega) (fun x hx => by
        rw [congrFun hLogMem x, hsW2, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin =>
          slot_inSlotFull_disjoint S (i := 1) (j := 2) (by omega) (by omega) (by decide)
            (hW1In1 x hx) (hW2In2 x hin))])
    rw [show UInt64.ofNat 64 = EpochOff.totalBids from rfl, hEq, hsW1, readU64_writeU64_same']
    rfl
  · unfold bidMagic
    rw [show BidOff.magic.toNat = 0 from rfl, hRecRd32 0 (by decide), show UInt64.ofNat 0 = BidOff.magic from rfl]
    rw [show BidOff.magic = 0 from rfl, u64_add_0]
    have hEq := readU32_eq_of_memEqRange (s1 := sPost) (s2 := sRec) (a := dataPtr (S.slots.slotPtr 2)) (by omega)
      (fun x hx => hPostRecPre 0 4 (by decide) x (by
        unfold inSpan at hx
        have h4n : (4 : UInt64).toNat = 4 := rfl
        omega))
    rw [hEq, ← u64_add_0 (dataPtr (S.slots.slotPtr 2)), ← show BidOff.magic = 0 from rfl]
    exact hRecMag
  · unfold bidCfg
    rw [show BidOff.cfg.toNat = 8 from rfl, hRecRdPk 8 (by decide), show UInt64.ofNat 8 = BidOff.cfg from rfl]
    have hA : (dataPtr (S.slots.slotPtr 2) + BidOff.cfg).toNat = (dataPtr (S.slots.slotPtr 2)).toNat + 8 :=
      u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 2)) (b := BidOff.cfg)
        (by
            change (dataPtr (S.slots.slotPtr 2)).toNat + 8 < 2 ^ 64
            omega)
    rw [readPubkey_eq_of_mem_agree (s1 := sPost) (s2 := sRec) (by omega) (fun x hx =>
      hPostRecPre 8 32 (by decide) x (by
        unfold inSpanNat at hx
        omega))]
    exact hRecCfg
  · unfold bidEpochAcc
    rw [show BidOff.epochAcc.toNat = 40 from rfl, hRecRdPk 40 (by decide),
      show UInt64.ofNat 40 = BidOff.epochAcc from rfl]
    have hA : (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc).toNat = (dataPtr (S.slots.slotPtr 2)).toNat + 40 :=
      u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 2)) (b := BidOff.epochAcc)
        (by
            change (dataPtr (S.slots.slotPtr 2)).toNat + 40 < 2 ^ 64
            omega)
    rw [readPubkey_eq_of_mem_agree (s1 := sPost) (s2 := sRec) (by omega) (fun x hx =>
      hPostRecPre 40 32 (by decide) x (by
        unfold inSpanNat at hx
        omega))]
    exact hRecEp
  · unfold bidBidder
    rw [show BidOff.bidder.toNat = 72 from rfl, hRecRdPk 72 (by decide), show UInt64.ofNat 72 = BidOff.bidder from rfl]
    have hA : (dataPtr (S.slots.slotPtr 2) + BidOff.bidder).toNat = (dataPtr (S.slots.slotPtr 2)).toNat + 72 :=
      u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 2)) (b := BidOff.bidder)
        (by
            change (dataPtr (S.slots.slotPtr 2)).toNat + 72 < 2 ^ 64
            omega)
    rw [readPubkey_eq_of_mem_agree (s1 := sPost) (s2 := sRec) (by omega) (fun x hx =>
      hPostRecPre 72 32 (by decide) x (by
        unfold inSpanNat at hx
        omega))]
    exact hRecBid
  · unfold bidEpochId
    rw [show BidOff.epochId.toNat = 104 from rfl, hRecRd64 104 (by decide),
      show UInt64.ofNat 104 = BidOff.epochId from rfl]
    have hA : (dataPtr (S.slots.slotPtr 2) + BidOff.epochId).toNat = (dataPtr (S.slots.slotPtr 2)).toNat + 104 :=
      u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 2)) (b := BidOff.epochId)
        (by
            change (dataPtr (S.slots.slotPtr 2)).toNat + 104 < 2 ^ 64
            omega)
    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sRec) (by omega) (fun x hx =>
      hPostRecPre 104 8 (by decide) x (by
        unfold inSpan at hx
        omega))]
    exact hRecId
  · unfold bidAmount
    rw [show BidOff.amount.toNat = 112 from rfl, hRecRd64 112 (by decide),
      show UInt64.ofNat 112 = BidOff.amount from rfl]
    have hEq := readU64_eq_of_memEqRange (s1 := sPost) (s2 := sW2) (a := dataPtr (S.slots.slotPtr 2) + BidOff.amount)
      (by omega) (fun x _ => congrFun hLogMem x)
    rw [hEq, hsW2, readU64_writeU64_same']

/-! ### 2. Shared Prefix Peel for `handleSubmitBid` on `LocalTxSetup` -/

theorem submitBid_peel_prefix {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2) {sPost : SvmState}
    (hDisp : dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost) :
    ∃ hLen8 : 8 ≤ ms.length, ∃ sRec,
      9 ≤ ix.size ∧
      let amt := byteArrayReadU64 ix 1
      let c0 := (S.slots.acct ⟨0, by omega⟩).data
      let e0 := (S.slots.acct ⟨1, by omega⟩).data
      let r0 := (S.slots.acct ⟨2, by omega⟩).data
      let prevAmt := if bidMagic r0 = 0 then 0 else bidAmount r0
      0 < amt ∧ S.slots.key ⟨3, by omega⟩ ∈ sg ∧
      c0.size = 408 ∧ e0.size = 112 ∧ r0.size = 120 ∧
      metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true ∧
      metaIsWritable ms (S.slots.key ⟨2, by omega⟩) = true ∧
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) ≠
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) ∧
      rewMagic c0 = MAGIC_REWARD ∧ epMagic e0 = MAGIC_EPOCH ∧ epCfg e0 = S.slots.key ⟨0, by omega⟩ ∧
      0 < rewActiveQuote c0 ∧ S.slots.key ⟨1, by omega⟩ = rewActiveEpochAcc c0 ∧
      epSettled e0 = 0 ∧ c.slot < epEndSlot e0 ∧
      S.slots.key ⟨5, by omega⟩ = rewTargetEscrow c0 ∧
      S.slots.key ⟨6, by omega⟩ = rewTargetMint c0 ∧
      S.slots.key ⟨7, by omega⟩ = rewTargetTokProg c0 ∧
      (bidMagic r0 = 0 → S.slots.key ⟨2, by omega⟩ ∈ sg) ∧
      (bidMagic r0 ≠ 0 →
        bidMagic r0 = MAGIC_BID ∧ bidCfg r0 = S.slots.key ⟨0, by omega⟩ ∧
        bidEpochAcc r0 = S.slots.key ⟨1, by omega⟩ ∧ bidBidder r0 = S.slots.key ⟨3, by omega⟩ ∧
        bidEpochId r0 = epEpochId e0) ∧
      sRec.stackSp = S.slots.sPre.stackSp - 40 ∧
      sRec.cpiHandler = defaultCpiHandler ∧
      sRec.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧
      MemStackOr S.slots.sPre sRec (fun x => inSpan (dataPtr (S.slots.slotPtr 2)) 120 x) ∧
      sRec.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) = MAGIC_BID ∧
      readPubkey sRec (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) = S.slots.key ⟨0, by omega⟩ ∧
      readPubkey sRec (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) = S.slots.key ⟨1, by omega⟩ ∧
      readPubkey sRec (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) = S.slots.key ⟨3, by omega⟩ ∧
      sRec.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.epochId) = epEpochId e0 ∧
      sRec.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount) = prevAmt ∧
      (do
        let preBal ← loadU64 (dataPtr (S.slots.slotPtr 5)) 64
        let tDec ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.targetDecimals
        CPI.tokenTransferChecked (S.slots.slotPtr 7) (S.slots.slotPtr 4) (S.slots.slotPtr 6)
          (S.slots.slotPtr 5) (S.slots.slotPtr 3) amt tDec
        let postBal ← loadU64 (dataPtr (S.slots.slotPtr 5)) 64
        let received ← checkedSub64 postBal preBal Err.arithmeticOverflow
        SolanaM.require (received > 0) PErr.invalidParams
        let newTotBids ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids) received
        let virtBids ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.virtBids
        let _ ← checkedAdd64 newTotBids virtBids
        let newRecAmt ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount) received
        storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids newTotBids
        storeU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount newRecAmt
        log64 EVT_SUBMIT_BID (epEpochId e0) received newRecAmt newTotBids) sRec = .ok () sPost := by
  have hRun := (dispatch_eq_handler S hPos).symm.trans hDisp
  rw [hOp] at hRun
  have hParse := (S.bounds.valid_input pid).parseIxOnly_valid
  have peelReq {cnd : Bool} {err : UInt64} {f : Unit → SolanaM Unit} {u : SvmState}
      (h : (SolanaM.require cnd err >>= f) u = .ok () sPost) : cnd = true ∧ f () u = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hR, hf⟩
    have hE := rew_req_elim hR
    rw [hE.2] at hf
    exact ⟨hE.1, hf⟩
  have peelNc {p : AccountView} {f : AccountView → SolanaM Unit} {u : SvmState}
      (h : (nextCursor p >>= f) u = .ok () sPost) :
      ∃ q, nextCursor p u = .ok q u ∧ f q u = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨q, w, hNc, hf⟩
    have hw := nextCursor_state_eq hNc
    subst hw
    exact ⟨q, hNc, hf⟩
  have peelNd {p : AccountView} {f : Unit → SolanaM Unit} {u : SvmState}
      (h : (RewardModule.requireNonDup p >>= f) u = .ok () sPost) : f () u = .ok () sPost := by
    unfold RewardModule.requireNonDup AccountView.requireNonDup at h
    rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, hf⟩
    rcases (bind_ok_iff ..).mp h1 with ⟨_, _, hL, hR⟩
    cases hL
    rw [(rew_req_elim hR).2] at hf
    exact hf
  have peelPkEq {a b : Ptr} {err : UInt64} {f : Unit → SolanaM Unit} {u : SvmState}
      (h : (pubkeyEq a b >>= fun r => SolanaM.require r err >>= f) u = .ok () sPost) :
      readPubkey u a = readPubkey u b ∧ f () u = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨r, _, hP, hf⟩
    have hE := (pubkeyEq_ok_iff ..).mp hP
    rw [hE.2] at hf
    obtain ⟨hr, hf'⟩ := peelReq hf
    exact ⟨of_decide_eq_true (hE.1.symm.trans hr), hf'⟩
  have peelPkNe {a b : Ptr} {err : UInt64} {f : Unit → SolanaM Unit} {u : SvmState}
      (h : (pubkeyEq a b >>= fun r => SolanaM.require (!r) err >>= f) u = .ok () sPost) :
      readPubkey u a ≠ readPubkey u b ∧ f () u = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨r, _, hP, hf⟩
    have hE := (pubkeyEq_ok_iff ..).mp hP
    rw [hE.2] at hf
    obtain ⟨hr, hf'⟩ := peelReq hf
    have hrF : r = false := by
      cases r
      · rfl
      · cases hr
    rw [hrF] at hE
    exact ⟨of_decide_eq_false hE.1.symm, hf'⟩
  dsimp only at hRun
  have hOp0 : ¬ ((2 : UInt8) == 0) = true := by decide
  have hOp1 : ¬ ((2 : UInt8) == 1) = true := by decide
  have hOp2 : ((2 : UInt8) == 2) = true := by decide
  rw [ite_eq_right hOp0, ite_eq_right hOp1, ite_eq_left hOp2] at hRun
  unfold handleSubmitBid at hRun
  have hParse' : LeanSVM.Input.parseIxOnly ACC_MEM_LO S.slots.sPre =
      .ok (UInt64.ofNat (txAccSpecs c ms sg).length, S.slots.slotPtr 0,
        { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, len := UInt64.ofNat ix.size },
        afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
        S.slots.sPre := hParse
  rw [bid_bind_ok_rw hParse'] at hRun
  dsimp only at hRun
  obtain ⟨hGe89B, hRun⟩ := peelReq hRun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hGe89B
  have hLen8 : 8 ≤ ms.length := by
    have h := UInt64.le_iff_toNat_le.mp hGe89B.1
    rw [UInt64.toNat_ofNat', txAccSpecs_length] at h
    exact Nat.le_trans h (Nat.mod_le _ _)
  have hIx9 : 9 ≤ ix.size := by
    have h := UInt64.le_iff_toNat_le.mp hGe89B.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
        have := S.bounds.2.2
        omega)] at h
    exact h
  obtain ⟨q1, hq1, hRun⟩ := peelNc hRun
  have hq1E := slotPtr_of_nextCursor S (by omega) hq1
  subst hq1E
  obtain ⟨q2, hq2, hRun⟩ := peelNc hRun
  have hq2E := slotPtr_of_nextCursor S (by omega) hq2
  subst hq2E
  obtain ⟨q3, hq3, hRun⟩ := peelNc hRun
  have hq3E := slotPtr_of_nextCursor S (by omega) hq3
  subst hq3E
  obtain ⟨q4, hq4, hRun⟩ := peelNc hRun
  have hq4E := slotPtr_of_nextCursor S (by omega) hq4
  subst hq4E
  obtain ⟨q5, hq5, hRun⟩ := peelNc hRun
  have hq5E := slotPtr_of_nextCursor S (by omega) hq5
  subst hq5E
  obtain ⟨q6, hq6, hRun⟩ := peelNc hRun
  have hq6E := slotPtr_of_nextCursor S (by omega) hq6
  subst hq6E
  obtain ⟨q7, hq7, hRun⟩ := peelNc hRun
  have hq7E := slotPtr_of_nextCursor S (by omega) hq7
  subst hq7E
  have hRun := peelNd (peelNd (peelNd (peelNd (peelNd (peelNd (peelNd (peelNd hRun)))))))
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hSg3B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hWr1B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hWr2B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sCfg, hChkCfg, hRun⟩
  have ⟨hDL0, hMag0R, hSCfg⟩ : S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = RewOff.size ∧
      S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) = MAGIC_REWARD ∧
      sCfg = S.slots.sPre := by
    unfold checkRewardCfg at hChkCfg
    rcases (bind_ok_iff ..).mp hChkCfg with ⟨_, _, hP, hChkCfg⟩
    rw [((pubkeyEq_ok_iff ..).mp hP).2] at hChkCfg
    rcases (bind_ok_iff ..).mp hChkCfg with ⟨_, _, hR, hChkCfg⟩
    rw [(rew_req_elim hR).2] at hChkCfg
    rcases (bind_ok_iff ..).mp hChkCfg with ⟨_, _, hL, hChkCfg⟩
    cases hL
    rcases (bind_ok_iff ..).mp hChkCfg with ⟨_, _, hR, hChkCfg⟩
    have hD := beq_iff_eq.mp (rew_req_elim hR).1
    rw [(rew_req_elim hR).2] at hChkCfg
    rcases (bind_ok_iff ..).mp hChkCfg with ⟨_, _, hL, hR⟩
    cases hL
    exact ⟨hD, beq_iff_eq.mp (rew_req_elim hR).1, (rew_req_elim hR).2⟩
  subst hSCfg
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sEp, hChkEp, hRun⟩
  have ⟨hDL1, hMag1R, hEpCfgR, hSEp⟩ : S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = EpochOff.size ∧
      S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) = MAGIC_EPOCH ∧
      readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) =
        readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) ∧
      sEp = S.slots.sPre := by
    unfold checkEpochAcc at hChkEp
    rcases (bind_ok_iff ..).mp hChkEp with ⟨_, _, hP, hChkEp⟩
    rw [((pubkeyEq_ok_iff ..).mp hP).2] at hChkEp
    rcases (bind_ok_iff ..).mp hChkEp with ⟨_, _, hR, hChkEp⟩
    rw [(rew_req_elim hR).2] at hChkEp
    rcases (bind_ok_iff ..).mp hChkEp with ⟨_, _, hL, hChkEp⟩
    cases hL
    rcases (bind_ok_iff ..).mp hChkEp with ⟨_, _, hR, hChkEp⟩
    have hD := beq_iff_eq.mp (rew_req_elim hR).1
    rw [(rew_req_elim hR).2] at hChkEp
    rcases (bind_ok_iff ..).mp hChkEp with ⟨_, _, hL, hChkEp⟩
    cases hL
    rcases (bind_ok_iff ..).mp hChkEp with ⟨_, _, hR, hChkEp⟩
    have hM := beq_iff_eq.mp (rew_req_elim hR).1
    rw [(rew_req_elim hR).2] at hChkEp
    rcases (bind_ok_iff ..).mp hChkEp with ⟨b, _, hP, hR⟩
    rcases (pubkeyEq_ok_iff ..).mp hP with ⟨hb, rfl⟩
    exact ⟨hD, hM, of_decide_eq_true (hb.symm.trans (rew_req_elim hR).1), (rew_req_elim hR).2⟩
  subst hSEp
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hActPosB, hRun⟩ := peelReq hRun
  obtain ⟨hActEpEq, hRun⟩ := peelPkEq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hSet0B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨curSl, sSl, hGetSl, hRun⟩
  have hSpPre : StackRoom S.slots.sPre 40 := by
    have hSp : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
    exact ⟨by
      rw [hSp]
      decide, by
      rw [hSp]
      decide⟩
  obtain ⟨hSlFr, hCurSlEq, hSlSp, hSlHand⟩ :=
    getSlot_full_spec (u := S.slots.sPre) hSpPre hGetSl
  obtain ⟨hSlPriv, hSlSlot⟩ := getSlot_preserves_priv hGetSl
  have hPreSlot : S.slots.sPre.slot = c.slot := rfl
  have hPreHand : S.slots.sPre.cpiHandler = defaultCpiHandler := rfl
  rw [hPreSlot] at hCurSlEq hSlSlot
  rw [hPreHand] at hSlHand
  subst hCurSlEq
  have hStLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSlAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sSl.mem x = S.slots.sPre.mem x := fun x hx =>
    hSlFr x (by
        rintro (hLt | hF)
        · omega
        · exact hF)
  rcases (bind_ok_iff ..).mp hRun with ⟨endSl, _, hLdEnd, hRun⟩
  cases hLdEnd
  obtain ⟨hSlLtB, hRun⟩ := peelReq hRun
  obtain ⟨hEscEq, hRun⟩ := peelPkEq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨_, hRun⟩ := peelReq hRun
  obtain ⟨hTMintEq, hRun⟩ := peelPkEq hRun
  obtain ⟨hTTokEq, hRun⟩ := peelPkEq hRun
  obtain ⟨hNe45Sl, hRun⟩ := peelPkNe hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨amtR, _, hLdAmt, hRun⟩
  cases hLdAmt
  obtain ⟨hAmtPosB, hRun⟩ := peelReq hRun
  obtain ⟨_, hRun⟩ := peelPkEq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  obtain ⟨hDL2B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨epIdR, _, hLdEpId, hRun⟩
  cases hLdEpId
  rcases (bind_ok_iff ..).mp hRun with ⟨rMagR, _, hLdRMag, hRun⟩
  cases hLdRMag
  have hSplitRec : ∃ sRec,
      (let cfg := S.slots.slotPtr 0
      let epochAcc := S.slots.slotPtr 1
      let bidReceipt := S.slots.slotPtr 2
      let bidder := S.slots.slotPtr 3
      let rData := dataPtr bidReceipt
      let rMagic := sSl.readU32 (rData + BidOff.magic)
      if rMagic == 0 then do
        SolanaM.require (← AccountView.isSigner bidReceipt) Err.missingRequiredSignature
        CPI.zeroWords rData 0 (BidOff.size >>> 3)
        storeU32 rData BidOff.magic MAGIC_BID
        pubkeyCopy (rData + BidOff.cfg) (keyPtr cfg)
        pubkeyCopy (rData + BidOff.epochAcc) (keyPtr epochAcc)
        pubkeyCopy (rData + BidOff.bidder) (keyPtr bidder)
        storeU64 rData BidOff.epochId (sSl.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId))
      else do
        SolanaM.require (rMagic == MAGIC_BID) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (rData + BidOff.cfg) (keyPtr cfg)) RErr.epochMismatch
        SolanaM.require (← pubkeyEq (rData + BidOff.epochAcc) (keyPtr epochAcc)) RErr.epochMismatch
        SolanaM.require (← pubkeyEq (rData + BidOff.bidder) (keyPtr bidder)) PErr.unauthorized
        SolanaM.require ((← loadU64 rData BidOff.epochId) ==
          sSl.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId)) RErr.epochMismatch) sSl = .ok () sRec ∧
      (do
        let preBal ← loadU64 (dataPtr (S.slots.slotPtr 5)) 64
        let tDec ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.targetDecimals
        CPI.tokenTransferChecked (S.slots.slotPtr 7) (S.slots.slotPtr 4) (S.slots.slotPtr 6)
          (S.slots.slotPtr 5) (S.slots.slotPtr 3)
          (sSl.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1)) tDec
        let postBal ← loadU64 (dataPtr (S.slots.slotPtr 5)) 64
        let received ← checkedSub64 postBal preBal
        SolanaM.require (received > 0) PErr.invalidParams
        let newTotBids ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids) received
        let virtBids ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.virtBids
        let _ ← checkedAdd64 newTotBids virtBids
        let newRecAmt ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount) received
        storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids newTotBids
        storeU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount newRecAmt
        log64 EVT_SUBMIT_BID (sSl.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId))
          received newRecAmt newTotBids) sRec = .ok () sPost := by
    dsimp only at hRun ⊢
    by_cases h0 : (sSl.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) == 0) = true
    · rw [ite_eq_left h0] at hRun ⊢
      have hA : ((do
          SolanaM.require (← AccountView.isSigner (S.slots.slotPtr 2)) Err.missingRequiredSignature
          CPI.zeroWords (dataPtr (S.slots.slotPtr 2)) 0 (BidOff.size >>> 3)
          storeU32 (dataPtr (S.slots.slotPtr 2)) BidOff.magic MAGIC_BID
          pubkeyCopy (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) (keyPtr (S.slots.slotPtr 0))
          pubkeyCopy (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) (keyPtr (S.slots.slotPtr 1))
          pubkeyCopy (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) (keyPtr (S.slots.slotPtr 3))
          storeU64 (dataPtr (S.slots.slotPtr 2)) BidOff.epochId
            (sSl.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId))) >>= fun _ => do
          let preBal ← loadU64 (dataPtr (S.slots.slotPtr 5)) 64
          let tDec ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.targetDecimals
          CPI.tokenTransferChecked (S.slots.slotPtr 7) (S.slots.slotPtr 4) (S.slots.slotPtr 6)
            (S.slots.slotPtr 5) (S.slots.slotPtr 3)
            (sSl.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1)) tDec
          let postBal ← loadU64 (dataPtr (S.slots.slotPtr 5)) 64
          let received ← checkedSub64 postBal preBal
          SolanaM.require (received > 0) PErr.invalidParams
          let newTotBids ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids) received
          let virtBids ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.virtBids
          let _ ← checkedAdd64 newTotBids virtBids
          let newRecAmt ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount) received
          storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids newTotBids
          storeU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount newRecAmt
          log64 EVT_SUBMIT_BID (sSl.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId))
            received newRecAmt newTotBids) sSl = .ok () sPost := by
        simpa only [bind_assoc] using hRun
      rcases (bind_ok_iff ..).mp hA with ⟨_, sRec, h1, h2⟩
      exact ⟨sRec, h1, h2⟩
    · rw [ite_eq_right h0] at hRun ⊢
      have hA : ((do
          SolanaM.require (sSl.readU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) == MAGIC_BID) PErr.invalidMagic
          SolanaM.require (← pubkeyEq (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) (keyPtr (S.slots.slotPtr 0)))
            RErr.epochMismatch
          SolanaM.require (← pubkeyEq (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) (keyPtr (S.slots.slotPtr 1)))
            RErr.epochMismatch
          SolanaM.require (← pubkeyEq (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) (keyPtr (S.slots.slotPtr 3)))
            PErr.unauthorized
          SolanaM.require ((← loadU64 (dataPtr (S.slots.slotPtr 2)) BidOff.epochId) ==
            sSl.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId)) RErr.epochMismatch) >>= fun _ => do
          let preBal ← loadU64 (dataPtr (S.slots.slotPtr 5)) 64
          let tDec ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.targetDecimals
          CPI.tokenTransferChecked (S.slots.slotPtr 7) (S.slots.slotPtr 4) (S.slots.slotPtr 6)
            (S.slots.slotPtr 5) (S.slots.slotPtr 3)
            (sSl.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1)) tDec
          let postBal ← loadU64 (dataPtr (S.slots.slotPtr 5)) 64
          let received ← checkedSub64 postBal preBal
          SolanaM.require (received > 0) PErr.invalidParams
          let newTotBids ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids) received
          let virtBids ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.virtBids
          let _ ← checkedAdd64 newTotBids virtBids
          let newRecAmt ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount) received
          storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids newTotBids
          storeU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount newRecAmt
          log64 EVT_SUBMIT_BID (sSl.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId))
            received newRecAmt newTotBids) sSl = .ok () sPost := by
        simpa only [bind_assoc] using hRun
      rcases (bind_ok_iff ..).mp hA with ⟨_, sRec, h1, h2⟩
      exact ⟨sRec, h1, h2⟩
  obtain ⟨sRec, hRecStep, hTail⟩ := hSplitRec
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hInfo4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  have hInfo5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
  have hInfo6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
  have hInfo7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
  dsimp only at hInfo0 hInfo1 hInfo2 hInfo4 hInfo5 hInfo6 hInfo7
  have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408 := by
    rw [(S.facts 0 (by omega)).dataLen] at hDL0
    have h := congrArg UInt64.toNat hDL0
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112 := by
    rw [(S.facts 1 (by omega)).dataLen] at hDL1
    have h := congrArg UInt64.toNat hDL1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120 := by
    have hD2 := beq_iff_eq.mp hDL2B
    have h80 : (S.slots.slotPtr 2 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 2).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have h8n : (8 : UInt64).toNat = 8 := rfl
    rw [readU64_eq_of_memEqRange (s1 := sSl) (s2 := S.slots.sPre)
      (a := S.slots.slotPtr 2 + ABI.accDataLenOffset) (by omega) (fun x hx =>
      hSlAbv x (by
        unfold inSpan at hx
        omega)), (S.facts 2 (by omega)).dataLen] at hD2
    have h := congrArg UInt64.toNat hD2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hSlPk {p : Ptr} (hp1 : ACC_MEM_LO.toNat ≤ p.toNat) (hp2 : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey sSl p = readPubkey S.slots.sPre p :=
    readPubkey_eq_of_mem_agree hp2 (fun x hx => hSlAbv x (by
        unfold inSpanNat at hx
        omega))
  have hSlU64 {p : Ptr} (hp1 : ACC_MEM_LO.toNat ≤ p.toNat) (hp2 : p.toNat + 8 ≤ 2 ^ 64) :
      sSl.readU64 p = S.slots.sPre.readU64 p :=
    readU64_eq_of_memEqRange hp2 (fun x hx => hSlAbv x (by
        unfold inSpan at hx
        omega))
  have hIxAmtEq : sSl.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1) =
      byteArrayReadU64 ix 1 := by
    have hB2 := S.bounds.2.2
    have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
      unfold afterAccsPtr
      exact (S.bounds.valid_input pid).accPtr_toNat (Nat.le_refl _)
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
      rw [u64_add_toNat_noWrap (by
          rw [hAft, h8n]
          omega), hAft, h8n]
    have hIx1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 1).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + 1 := by
      rw [u64_add_toNat_noWrap (by
          rw [hIx8, h1n]
          omega), hIx8, h1n]
    rw [hSlU64 (by omega) (by omega)]
    exact serializeTx_ix_readU64 S.bounds (off := 1) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hEpIdEq : sSl.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId) =
      epEpochId (S.slots.acct ⟨1, by omega⟩).data := by
    have hA : (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 40 :=
      u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := EpochOff.epochId)
        (by
            change (dataPtr (S.slots.slotPtr 1)).toNat + 40 < 2 ^ 64
            omega)
    rw [hSlU64 (by omega) (by omega)]
    exact (S.facts 1 (by omega)).readU64 40 (by
      rw [hSz1]
      decide)
  have hRecSpec := submitBid_rec_prep S hLen8 hSz2 hSlSp hSlHand hSlPriv hSlSlot hSlFr hRecStep
  rw [hIxAmtEq] at hAmtPosB hTail
  rw [hEpIdEq] at hRecSpec hTail
  have hSg3In : S.slots.key ⟨3, by omega⟩ ∈ sg :=
    (serializeTx_isSigner_iff c ms sg ix pid S.bounds.1 S.bounds.2.1 S.bounds.2.2 (by omega : 3 < ms.length)
      (S.slots.hNonDup ⟨3, by omega⟩ (S.nonDup ⟨3, by omega⟩))).mp (bne_iff_ne.mp hSg3B)
  have hWr1 : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true :=
    (serializeTx_isWritable_iff c ms sg ix pid S.bounds (by omega : 1 < ms.length)
      (S.slots.hNonDup ⟨1, by omega⟩ (S.nonDup ⟨1, by omega⟩))).mp (bne_iff_ne.mp hWr1B)
  have hWr2 : metaIsWritable ms (S.slots.key ⟨2, by omega⟩) = true :=
    (serializeTx_isWritable_iff c ms sg ix pid S.bounds (by omega : 2 < ms.length)
      (S.slots.hNonDup ⟨2, by omega⟩ (S.nonDup ⟨2, by omega⟩))).mp (bne_iff_ne.mp hWr2B)
  have hK4 : (keyPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hK5 : (keyPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hK6 : (keyPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hK7 : (keyPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hNe45 : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) ≠
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 5)) := by
    rw [← hSlPk (by omega) (by omega), ← hSlPk (by omega) (by omega)]
    exact hNe45Sl
  have hEndSlEq : sSl.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot) =
      epEndSlot (S.slots.acct ⟨1, by omega⟩).data := by
    have hA : (dataPtr (S.slots.slotPtr 1) + EpochOff.endSlot).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 88 :=
      u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := EpochOff.endSlot)
        (by
            change (dataPtr (S.slots.slotPtr 1)).toNat + 88 < 2 ^ 64
            omega)
    rw [hSlU64 (by omega) (by omega)]
    exact (S.facts 1 (by omega)).readU64 88 (by
      rw [hSz1]
      decide)
  have hEscK : S.slots.key ⟨5, by omega⟩ = rewTargetEscrow (S.slots.acct ⟨0, by omega⟩).data := by
    have hA : (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 200 :=
      u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.targetEscrow)
        (by
            change (dataPtr (S.slots.slotPtr 0)).toNat + 200 < 2 ^ 64
            omega)
    rw [hSlPk (p := keyPtr (S.slots.slotPtr 5)) (by omega) (by omega),
      hSlPk (p := dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow) (by omega) (by omega)] at hEscEq
    exact (S.facts 5 (by omega)).key.symm.trans
      (hEscEq.trans ((S.facts 0 (by omega)).readPubkey 200 (by
        rw [hSz0]
        decide)))
  have hTMintK : S.slots.key ⟨6, by omega⟩ = rewTargetMint (S.slots.acct ⟨0, by omega⟩).data := by
    have hA : (dataPtr (S.slots.slotPtr 0) + RewOff.targetMint).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 168 :=
      u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.targetMint)
        (by
            change (dataPtr (S.slots.slotPtr 0)).toNat + 168 < 2 ^ 64
            omega)
    rw [hSlPk (p := keyPtr (S.slots.slotPtr 6)) (by omega) (by omega),
      hSlPk (p := dataPtr (S.slots.slotPtr 0) + RewOff.targetMint) (by omega) (by omega)] at hTMintEq
    exact (S.facts 6 (by omega)).key.symm.trans
      (hTMintEq.trans ((S.facts 0 (by omega)).readPubkey 168 (by
        rw [hSz0]
        decide)))
  have hTTokK : S.slots.key ⟨7, by omega⟩ = rewTargetTokProg (S.slots.acct ⟨0, by omega⟩).data := by
    have hA : (dataPtr (S.slots.slotPtr 0) + RewOff.targetTokProg).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 232 :=
      u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.targetTokProg)
        (by
            change (dataPtr (S.slots.slotPtr 0)).toNat + 232 < 2 ^ 64
            omega)
    rw [hSlPk (p := keyPtr (S.slots.slotPtr 7)) (by omega) (by omega),
      hSlPk (p := dataPtr (S.slots.slotPtr 0) + RewOff.targetTokProg) (by omega) (by omega)] at hTTokEq
    exact (S.facts 7 (by omega)).key.symm.trans
      (hTTokEq.trans ((S.facts 0 (by omega)).readPubkey 232 (by
        rw [hSz0]
        decide)))
  refine ⟨hLen8, sRec, hIx9, of_decide_eq_true hAmtPosB, hSg3In, hSz0, hSz1, hSz2, hWr1, hWr2, hNe45,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hEscK, hTMintK, hTTokK,
    hRecSpec.2.2.2.2.2.1, hRecSpec.2.2.2.2.2.2.1,
    hRecSpec.1, hRecSpec.2.1, hRecSpec.2.2.1, hRecSpec.2.2.2.2.1,
    hRecSpec.2.2.2.2.2.2.2.1, hRecSpec.2.2.2.2.2.2.2.2.1, hRecSpec.2.2.2.2.2.2.2.2.2.1,
    hRecSpec.2.2.2.2.2.2.2.2.2.2.1, hRecSpec.2.2.2.2.2.2.2.2.2.2.2.1,
    hRecSpec.2.2.2.2.2.2.2.2.2.2.2.2, hTail⟩
  · have h := (S.facts 0 (by omega)).readU32 0 (by
      rw [hSz0]
      decide)
    rw [show RewOff.magic = 0 from rfl] at hMag0R
    exact h.symm.trans hMag0R
  · have h := (S.facts 1 (by omega)).readU32 0 (by
      rw [hSz1]
      decide)
    rw [show EpochOff.magic = 0 from rfl] at hMag1R
    exact h.symm.trans hMag1R
  · exact ((S.facts 1 (by omega)).readPubkey 8 (by
      rw [hSz1]
      decide)).symm.trans
      (hEpCfgR.trans (S.facts 0 (by omega)).key)
  · have h := (S.facts 0 (by omega)).readU64 360 (by
      rw [hSz0]
      decide)
    rw [show (360 : UInt64) = RewOff.activeQuote from rfl] at h
    rw [h] at hActPosB
    exact of_decide_eq_true hActPosB
  · exact (S.facts 1 (by omega)).key.symm.trans
      (hActEpEq.trans ((S.facts 0 (by omega)).readPubkey 296 (by
        rw [hSz0]
        decide)))
  · have h := (S.facts 1 (by omega)).readU8 4 (by
      rw [hSz1]
      decide)
    rw [show (4 : UInt64) = EpochOff.settled from rfl] at h
    rw [h] at hSet0B
    exact beq_iff_eq.mp hSet0B
  · rw [hEndSlEq] at hSlLtB
    exact of_decide_eq_true hSlLtB

/-! ### 3. Universal Promises 9 & 10 -/

private theorem list_ge8 {α : Type} {l : List α} (h : 8 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 r, l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r := by
  match l with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, r, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
    simp at h

theorem submitBidTransfersEscrowAndCreditsReceipt_proved :
    SubmitBidTransfersEscrowAndCreditsReceipt := by
  intro c pid ms sg ix S hLive _ hPos hOp hOk
  obtain ⟨sPost, hDisp⟩ := rewardOk_iff_ok.mp hOk
  obtain ⟨hLen8, sRec, hIx9, hAmtPos, hSg3, hSz0, hSz1, hSz2, hWr1, hWr2, hNe45,
    hMag0, hMag1, hEpCfg, hActPos, hActEp, hSet0, hSlLt, hEscK, hTMintK, hTTokK,
    hFreshSg, hExist, hRecSp, hRecHand, hRecPriv, hFrRec,
    hRecMag, hRecCfg, hRecEp, hRecBid, hRecId, hRecAmt, hTail⟩ :=
    submitBid_peel_prefix S hPos hOp hDisp
  obtain ⟨hTokKey, hSplAuth, hSrcPost, hEscPost, ⟨ep', rec', hEpLk, hRecLk, hTotEq, hTotLt,
    hRM, hRC, hRE, hRB, hRI, hRA, hRANW⟩, hFrame⟩ :=
    submitBid_post_cpi_spec S hLive hLen8 hSz0 hSz1 hSz2 hWr1 hWr2 hNe45
      hRecSp hRecHand hRecPriv hFrRec hRecMag hRecCfg hRecEp hRecBid hRecId hRecAmt hTail
  obtain ⟨cfg, ep, rec, bidder, srcTok, escrow, tMint, tTok, rest, hMs⟩ := list_ge8 hLen8
  have hCommitEq := runReward_of_ok hDisp
  have hK0 : S.slots.key ⟨0, by omega⟩ = cfg.key := by
    change (ms[0]'(by omega)).key = cfg.key
    simp only [hMs, List.getElem_cons_zero]
  have hK1 : S.slots.key ⟨1, by omega⟩ = ep.key := by
    change (ms[1]'(by omega)).key = ep.key
    simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hK2 : S.slots.key ⟨2, by omega⟩ = rec.key := by
    change (ms[2]'(by omega)).key = rec.key
    simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hK3 : S.slots.key ⟨3, by omega⟩ = bidder.key := by
    change (ms[3]'(by omega)).key = bidder.key
    simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hK4 : S.slots.key ⟨4, by omega⟩ = srcTok.key := by
    change (ms[4]'(by omega)).key = srcTok.key
    simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hK5 : S.slots.key ⟨5, by omega⟩ = escrow.key := by
    change (ms[5]'(by omega)).key = escrow.key
    simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hK6 : S.slots.key ⟨6, by omega⟩ = tMint.key := by
    change (ms[6]'(by omega)).key = tMint.key
    simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hK7 : S.slots.key ⟨7, by omega⟩ = tTok.key := by
    change (ms[7]'(by omega)).key = tTok.key
    simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hA0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty cfg.key := by
    simp only [TxSlotBundle.acct, hK0]
  have hA1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty ep.key := by
    simp only [TxSlotBundle.acct, hK1]
  have hA2 : S.slots.acct ⟨2, by omega⟩ = c.acctOrEmpty rec.key := by
    simp only [TxSlotBundle.acct, hK2]
  have hA4 : S.slots.acct ⟨4, by omega⟩ = c.acctOrEmpty srcTok.key := by
    simp only [TxSlotBundle.acct, hK4]
  have hA5 : S.slots.acct ⟨5, by omega⟩ = c.acctOrEmpty escrow.key := by
    simp only [TxSlotBundle.acct, hK5]
  rw [hK3] at hSg3
  rw [hA0] at hMag0 hActPos
  rw [hA1] at hMag1 hSet0 hSlLt
  rw [hA1, hK0] at hEpCfg
  rw [hK1, hA0] at hActEp
  rw [hK5, hA0] at hEscK
  rw [hK6, hA0] at hTMintK
  rw [hK7, hA0] at hTTokK
  rw [hK7] at hTokKey
  rw [hA2, hK2] at hFreshSg
  rw [hA2, hK0, hK1, hK3, hA1] at hExist
  rw [hA4, hK3] at hSplAuth
  rw [hK4, hA4] at hSrcPost
  rw [hK5, hA5] at hEscPost
  rw [hK1] at hEpLk
  rw [hK2] at hRecLk
  rw [hA1] at hTotEq hTotLt
  rw [hK0] at hRC
  rw [hK1] at hRE
  rw [hK3] at hRB
  rw [hA1] at hRI
  rw [hA2] at hRA hRANW
  rw [hK1, hK2, hK4, hK5] at hFrame
  refine ⟨cfg, ep, rec, bidder, srcTok, escrow, tMint, tTok, rest, ep', rec', hMs, hIx9,
    hAmtPos, hSg3, hMag0, hMag1, hEpCfg, hActPos, hActEp, hSet0, hSlLt,
    hEscK, hTMintK, hTTokK, hTokKey, hFreshSg, hExist, hSplAuth,
    by
      rw [hCommitEq]
      exact hSrcPost,
    by
      rw [hCommitEq]
      exact hEscPost,
    hCommitEq ▸ hEpLk, hCommitEq ▸ hRecLk, hTotEq, hTotLt,
    hRM, hRC, hRE, hRB, hRI, hRA, hRANW,
    fun k h1 h2 h4 h5 => hCommitEq ▸ hFrame k h1 h2 h4 h5⟩

theorem submitBidRejectsBadAuthClosedOrAliased_proved :
    SubmitBidRejectsBadAuthClosedOrAliased := by
  refine ⟨?_, ?_⟩
  · intro c pid cfg ep rec bidder rest sg ix ms S hPos hOp hBad
    apply reward_fail_of_not_ok
    intro sPost hDisp
    obtain ⟨hLen8, _, hIx9, hAmtPos, hSg3, _, _, _, _, _, _,
      _, _, _, hActPos, _, hSet0, hSlLt, _, _, _, hFreshSg, hExist, _⟩ :=
      submitBid_peel_prefix S hPos hOp hDisp
    have hK2 : S.slots.key ⟨2, by omega⟩ = rec.key := rfl
    have hK3 : S.slots.key ⟨3, by omega⟩ = bidder.key := rfl
    have hA0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty cfg.key := rfl
    have hA1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty ep.key := rfl
    have hA2 : S.slots.acct ⟨2, by omega⟩ = c.acctOrEmpty rec.key := rfl
    rw [hK3] at hSg3
    rw [hA0] at hActPos
    rw [hA1] at hSet0 hSlLt
    rw [hA2, hK2] at hFreshSg
    rw [hA2, hK3] at hExist
    rcases hBad with hShort | hAmt0 | hNoSg | hAct0 | hSetNe | hEnded | ⟨hM0, hNoRecSg⟩ | ⟨hMNe, hBadRec⟩
    · omega
    · rw [hAmt0] at hAmtPos
      exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp hAmtPos)
    · exact hNoSg hSg3
    · rw [hAct0] at hActPos
      exact Nat.lt_irrefl 0 (UInt64.lt_iff_toNat_lt.mp hActPos)
    · exact hSetNe hSet0
    · have h1 := UInt64.lt_iff_toNat_lt.mp hSlLt
      have h2 := UInt64.le_iff_toNat_le.mp hEnded
      omega
    · exact hNoRecSg (hFreshSg hM0)
    · rcases hBadRec with hBadM | hBadB
      · exact hBadM (hExist hMNe).1
      · exact hBadB (hExist hMNe).2.2.2.1
  · intro c pid cfg ep rec bidder srcTok escrow tMint tTok rest sg ix ms hB hPos hOp hAlias
    apply reward_fail_of_not_ok
    intro sPost hDisp
    have hv := hB.valid_input pid
    have hLenS : (txAccSpecs c (cfg :: ep :: rec :: bidder :: srcTok :: escrow :: tMint :: tTok :: rest) sg).length =
        (cfg :: ep :: rec :: bidder :: srcTok :: escrow :: tMint :: tTok :: rest).length :=
      txAccSpecs_length _ _ _
    have hOpS : (serializeTx c ms sg ix pid).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 2 :=
      (serializeTx_ix_byte c ms sg ix pid hB.2.2 hPos).trans hOp
    have hIxLt : ix.size < 2 ^ 64 := by
      have := hB.2.2
      omega
    have hIxGe1 : UInt64.ofNat ix.size ≥ 1 := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
      exact hPos
    have hRun : handleSubmitBid ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost := by
      unfold Percolator.RewardModule.dispatch at hDisp
      rw [bid_bind_ok_rw hv.parseIxOnly_valid] at hDisp
      dsimp only at hDisp
      have hReq1 : SolanaM.require (decide (UInt64.ofNat ix.size ≥ 1)) Err.invalidInstructionData
          (serializeTx c ms sg ix pid) = .ok () (serializeTx c ms sg ix pid) := by
        unfold SolanaM.require
        simp [decide_eq_true hIxGe1, SolanaM.pure]
      rw [bid_bind_ok_rw hReq1] at hDisp
      have hLd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0
          (serializeTx c ms sg ix pid) = .ok 2 (serializeTx c ms sg ix pid) := by
        change SvmStep.ok ((serializeTx c ms sg ix pid).readU8 _) _ = _
        rw [hOpS]
      rw [bid_bind_ok_rw hLd] at hDisp
      exact hDisp
    let s0 := serializeTx c (cfg :: ep :: rec :: bidder :: srcTok :: escrow :: tMint :: tTok :: rest) sg ix pid
    let specs := txAccSpecs c (cfg :: ep :: rec :: bidder :: srcTok :: escrow :: tMint :: tTok :: rest) sg
    let slot (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k
    have hNc (k k' : Nat) (hk : k < 8) (hkk : k' = k + 1) :
        nextCursor (slot k) s0 = .ok (slot k') s0 := by
      subst hkk
      exact hv.nextCursor_at (by
          rw [hLenS]
          simp
          omega)
    have peelNd {k : Nat} (hk : k < 8) {f : Unit → SolanaM Unit}
        (h : (RewardModule.requireNonDup (slot k) >>= f) s0 = .ok () sPost) :
        (specs[k]'(by
            rw [hLenS]
            simp
            omega)).isDup = false ∧ f () s0 = .ok () sPost := by
      unfold RewardModule.requireNonDup at h
      rcases (bind_ok_iff ..).mp h with ⟨_, _, hNd, hf⟩
      obtain ⟨hMk, hW⟩ := (AccountView.requireNonDup_ok_iff ..).mp hNd
      rw [hW] at hf
      exact ⟨nonDup_of_marker_on_validInput hv (by
          rw [hLenS]
          simp
          omega) hMk, hf⟩
    unfold handleSubmitBid at hRun
    rw [bid_bind_ok_rw hv.parseIxOnly_valid] at hRun
    dsimp only at hRun
    rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hReq, hRun⟩
    rw [(rew_req_elim hReq).2] at hRun
    rw [bid_bind_ok_rw (hNc 0 1 (by decide) rfl), bid_bind_ok_rw (hNc 1 2 (by decide) rfl),
      bid_bind_ok_rw (hNc 2 3 (by decide) rfl), bid_bind_ok_rw (hNc 3 4 (by decide) rfl),
      bid_bind_ok_rw (hNc 4 5 (by decide) rfl), bid_bind_ok_rw (hNc 5 6 (by decide) rfl),
      bid_bind_ok_rw (hNc 6 7 (by decide) rfl)] at hRun
    obtain ⟨_, hRun⟩ := peelNd (k := 0) (by decide) hRun
    obtain ⟨_, hRun⟩ := peelNd (k := 1) (by decide) hRun
    obtain ⟨_, hRun⟩ := peelNd (k := 2) (by decide) hRun
    obtain ⟨_, hRun⟩ := peelNd (k := 3) (by decide) hRun
    obtain ⟨hNd4, hRun⟩ := peelNd (k := 4) (by decide) hRun
    obtain ⟨hNd5, _⟩ := peelNd (k := 5) (by decide) hRun
    exact txAccSpecs_nonDup_key_ne c (cfg :: ep :: rec :: bidder :: srcTok :: escrow :: tMint :: tTok :: rest) sg
      (by simp) (by simp) (by decide) hNd4 hNd5 hAlias

end Percolator.Reward.Proofs
