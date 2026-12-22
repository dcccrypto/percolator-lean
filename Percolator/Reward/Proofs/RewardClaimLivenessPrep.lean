import Percolator.Reward.Proofs.RewardFwdUtil
import Percolator.Reward.Proofs.RewardClaimFwd
import LeanSVM.Verify.SplTransport
import LeanSVM.Verify.CpiCallerTransport

/-!
# Percolator.Reward.Proofs.RewardClaimLivenessPrep

Modular forward building blocks for Promise 12 (`ClaimQuoteForwardLiveness`) over REAL
`Percolator.RewardModule.dispatch` + `defaultCpiHandler`:
1. `claim_prefix_fwd`: executes `handleClaimQuote` through all account/receipt/mint/vault checks
   and field loads (`qPot`, `virtBids`, `totBids`, `bidAmt`), leaving `S.slots.sPre` untouched.
2. `claim_payout_step`: computes `payout = UInt64.ofNat (batchPayoutNat ...)` purely on `S.slots.sPre`.
3. `claim_cei_fwd`: executes the full CEI block (`zeroWords`, `MAGIC_CLOSED`, lamport refund +
   zeroing, `claimedBids`, `if pay > 0`, `if final && dust > 0`), yielding `sEff` with
   `sEff = { S.slots.sPre with mem := sEff.mem }`, exact post-CEI reads, and a strict
   `claimCeiWrites S` memory frame.
4. `claim_eff_transport`: transports `pdaTransferInputs S` across `claimCeiWrites S` via
   `CpiCallerTransport.CallerSlotCert.of_memStackOr` + `SplTransport.transfer_after_writes`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

/-! ### 1. Token-Program & Key-Equality Forward Helpers -/

theorem checkTokenOr2022Prog_spl_fwd {s : SvmState} {p err : UInt64}
    (hKey : readPubkey s (keyPtr p) = splTokenProgId) :
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr p err s = .ok () s := by
  unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  have hSpl : LeanSVM.Token2022.keyIsSplToken (keyPtr p) s = .ok true s := by
    unfold LeanSVM.Token2022.keyIsSplToken loadU64 rawLoadU64
    unfold readPubkey at hKey
    have h0 := congrArg Pubkey.w0 hKey
    have h1 := congrArg Pubkey.w1 hKey
    have h2 := congrArg Pubkey.w2 hKey
    have h3 := congrArg Pubkey.w3 hKey
    dsimp only at h0 h1 h2 h3
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, UInt64.add_zero, h0, h1, h2, h3]
    rfl
  have h2022 : ∃ b, LeanSVM.Token2022.keyIsToken2022 (keyPtr p) s = .ok b s := by
    unfold LeanSVM.Token2022.keyIsToken2022 loadU64 rawLoadU64
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := h2022
  rw [bind_ok hSpl, bind_ok hb]
  exact require_succeeds (true || b) err s (by simp)

theorem requireKeyEq_fwd {s : SvmState} {p1 p2 err : Ptr}
    (h : readPubkey s p1 = readPubkey s p2) :
    requireKeyEq p1 p2 err s = .ok () s := by
  unfold requireKeyEq
  rw [bind_ok (pubkeyEq_fwd h)]
  exact require_succeeds true err s rfl

/-! ### 2. `handleClaimQuote` Prefix Execution (Pure on `S.slots.sPre`) -/

theorem claim_prefix_fwd {c : Chain} {pid cfg ep rec bidder auth qVault dstTok qMint : Pubkey}
    {cfg0 ep0 rec0 bid0 v0 dst0 m0 : ChainAcct}
    (S : LocalTxSetup c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
      [bidder] claimQuoteIx pid)
    (hAc : c.accts cfg = some cfg0 ∧ c.accts ep = some ep0 ∧ c.accts rec = some rec0 ∧
      c.accts bidder = some bid0 ∧ c.accts qVault = some v0 ∧ c.accts dstTok = some dst0 ∧
      c.accts qMint = some m0)
    (hMeta : cfg0.owner = pid ∧ cfg0.data.size = RewOff.size.toNat ∧ cfg0.lamports ≠ 0 ∧
      ep0.owner = pid ∧ ep0.data.size = EpochOff.size.toNat ∧ ep0.lamports ≠ 0 ∧
      rec0.owner = pid ∧ rec0.data.size = BidOff.size.toNat ∧ bid0.lamports ≠ 0)
    (hLinks : rewMagic cfg0.data = MAGIC_REWARD ∧ epMagic ep0.data = MAGIC_EPOCH ∧
      epCfg ep0.data = cfg ∧ epSettled ep0.data = 1 ∧
      bidMagic rec0.data = MAGIC_BID ∧ bidCfg rec0.data = cfg ∧
      bidEpochAcc rec0.data = ep ∧ bidBidder rec0.data = bidder ∧
      bidEpochId rec0.data = epEpochId ep0.data ∧
      qVault = rewQuoteVault cfg0.data ∧ qMint = rewQuoteMint cfg0.data)
    (hOwnSpl : m0.owner = splTokenProgId ∧ v0.owner = splTokenProgId) :
    let p0 := S.slots.slotPtr 0
    let p1 := S.slots.slotPtr 1
    let p2 := S.slots.slotPtr 2
    let p3 := S.slots.slotPtr 3
    let p4 := S.slots.slotPtr 4
    let p5 := S.slots.slotPtr 5
    let p6 := S.slots.slotPtr 6
    let p7 := S.slots.slotPtr 7
    let p8 := S.slots.slotPtr 8
    let cData := dataPtr p0
    let eData := dataPtr p1
    let rData := dataPtr p2
    let qPot := epQuotePot ep0.data
    let virtBids := epVirtBids ep0.data
    let totBids := epTotalBids ep0.data
    let bidAmt := bidAmount rec0.data
    let epId := epEpochId ep0.data
    Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre =
      (do
        let mut payout : UInt64 := 0
        if bidAmt > 0 && totBids > 0 then
          let denom ← checkedAdd64 totBids virtBids
          payout ← Math.mulDiv64 qPot bidAmt denom
        CPI.zeroWords rData 0 (BidOff.size >>> 3)
        storeU32 rData BidOff.magic MAGIC_CLOSED
        let recLam ← AccountView.lamports p2
        let bidLam ← AccountView.lamports p3
        AccountView.setLamports p3 (← checkedAdd64 bidLam recLam)
        AccountView.setLamports p2 0
        let newClaimedBids ← checkedAdd64 (← loadU64 eData EpochOff.claimedBids) bidAmt
        SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
        storeU64 eData EpochOff.claimedBids newClaimedBids
        if payout > 0 then
          let newClaimed ← checkedAdd64 (← loadU64 eData EpochOff.claimedQuote) payout
          let quotePaid ← loadU64 eData EpochOff.quotePaid
          SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
          storeU64 eData EpochOff.claimedQuote newClaimed
          let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) payout Err.arithmeticOverflow
          storeU64 cData RewOff.pendingClaims newPend
        if totBids > 0 && newClaimedBids == totBids then
          let curClaimedQ ← loadU64 eData EpochOff.claimedQuote
          let quotePaid ← loadU64 eData EpochOff.quotePaid
          let dust ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
          if dust > 0 then
            let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) dust Err.arithmeticOverflow
            let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) dust
            storeU64 cData RewOff.pendingClaims newPend
            storeU64 cData RewOff.rolloverQuote newRoll
            storeU64 eData EpochOff.claimedQuote quotePaid
        if payout > 0 then
          let qDec ← loadU8 cData RewOff.quoteDecimals
          let bump ← loadU8 cData RewOff.pdaBump
          CPI.tokenTransferCheckedSigned p8 p5 p7 p6 p4 payout qDec
            TAG_REW_AUTH (keyPtr p0) bump
        log64 EVT_CLAIM_QUOTE epId bidAmt payout (← loadU64 eData EpochOff.claimedQuote)) S.slots.sPre := by
  dsimp only
  have hLen9 : (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId).length = 9 := rfl
  have hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by
    unfold TxSlotBundle.acct
    change c.acctOrEmpty cfg = cfg0
    rw [Chain.acctOrEmpty, hAc.1]
  have hA1 : S.slots.acct ⟨1, by omega⟩ = ep0 := by
    unfold TxSlotBundle.acct
    change c.acctOrEmpty ep = ep0
    rw [Chain.acctOrEmpty, hAc.2.1]
  have hA2 : S.slots.acct ⟨2, by omega⟩ = rec0 := by
    unfold TxSlotBundle.acct
    change c.acctOrEmpty rec = rec0
    rw [Chain.acctOrEmpty, hAc.2.2.1]
  have hA5 : S.slots.acct ⟨5, by omega⟩ = v0 := by
    unfold TxSlotBundle.acct
    change c.acctOrEmpty qVault = v0
    rw [Chain.acctOrEmpty, hAc.2.2.2.2.1]
  have hA7 : S.slots.acct ⟨7, by omega⟩ = m0 := by
    unfold TxSlotBundle.acct
    change c.acctOrEmpty qMint = m0
    rw [Chain.acctOrEmpty, hAc.2.2.2.2.2.2]
  have hDisp := dispatch_eq_handler S (by decide : 0 < claimQuoteIx.size)
  have hOp4 : byteArrayRead claimQuoteIx 0 = 4 := by decide
  simp only [hOp4, show ((4 : UInt8) == 0) = false from rfl,
    show ((4 : UInt8) == 1) = false from rfl,
    show ((4 : UInt8) == 2) = false from rfl,
    show ((4 : UInt8) == 3) = false from rfl,
    show ((4 : UInt8) == 4) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hDisp
  have hParse := (TxForward.fwd_parseIxOnly S.slots).run
  have hGe9 :
      UInt64.ofNat (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId).length ≥ 9 := by
    rw [hLen9]
    decide
  have hNc0 := (TxForward.fwd_nextCursor S.slots (i := 0) (by omega)).run
  have hNc1 := (TxForward.fwd_nextCursor S.slots (i := 1) (by omega)).run
  have hNc2 := (TxForward.fwd_nextCursor S.slots (i := 2) (by omega)).run
  have hNc3 := (TxForward.fwd_nextCursor S.slots (i := 3) (by omega)).run
  have hNc4 := (TxForward.fwd_nextCursor S.slots (i := 4) (by omega)).run
  have hNc5 := (TxForward.fwd_nextCursor S.slots (i := 5) (by omega)).run
  have hNc6 := (TxForward.fwd_nextCursor S.slots (i := 6) (by omega)).run
  have hNc7 := (TxForward.fwd_nextCursor S.slots (i := 7) (by omega)).run
  have hSig3 : AccountView.isSigner (S.slots.slotPtr 3) S.slots.sPre = .ok true S.slots.sPre :=
    isSigner_fwd S ⟨3, by omega⟩ (by
      change bidder ∈ [bidder]
      simp)
  have hWr0 : AccountView.isWritable (S.slots.slotPtr 0) S.slots.sPre = .ok true S.slots.sPre :=
    isWritable_fwd S ⟨0, by omega⟩ (by
      change metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId) cfg = true
      simp [claimQuoteMetas, metaIsWritable])
  have hWr1 : AccountView.isWritable (S.slots.slotPtr 1) S.slots.sPre = .ok true S.slots.sPre :=
    isWritable_fwd S ⟨1, by omega⟩ (by
      change metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId) ep = true
      simp [claimQuoteMetas, metaIsWritable])
  have hWr2 : AccountView.isWritable (S.slots.slotPtr 2) S.slots.sPre = .ok true S.slots.sPre :=
    isWritable_fwd S ⟨2, by omega⟩ (by
      change metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId) rec = true
      simp [claimQuoteMetas, metaIsWritable])
  have hWr3 : AccountView.isWritable (S.slots.slotPtr 3) S.slots.sPre = .ok true S.slots.sPre :=
    isWritable_fwd S ⟨3, by omega⟩ (by
      change metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId) bidder = true
      simp [claimQuoteMetas, metaIsWritable])
  have hF0 := S.facts 0 (by omega)
  have hF1 := S.facts 1 (by omega)
  have hF2 := S.facts 2 (by omega)
  have hF3 := S.facts 3 (by omega)
  have hF5 := S.facts 5 (by omega)
  have hF6 := S.facts 6 (by omega)
  have hF7 := S.facts 7 (by omega)
  have hF8 := S.facts 8 (by omega)
  have hNe23 : pubkeyEq (keyPtr (S.slots.slotPtr 2)) (keyPtr (S.slots.slotPtr 3)) S.slots.sPre =
      .ok false S.slots.sPre :=
    pubkeyEq_fwd_false (by
      change accKey S.slots.sPre (S.slots.slotPtr 2) ≠ accKey S.slots.sPre (S.slots.slotPtr 3)
      rw [hF2.key, hF3.key]
      exact S.key_ne (i := ⟨2, by omega⟩) (j := ⟨3, by omega⟩) (Fin.ne_of_val_ne (by decide : (2 : Nat) ≠ 3)))
  have hChkCfg := checkRewardCfg_fwd S ⟨0, by omega⟩ (hA0.symm ▸ hMeta.1) (hA0.symm ▸ hMeta.2.1)
    (hA0.symm ▸ hLinks.1)
  have hChkEp := checkEpochAcc_fwd S ⟨1, by omega⟩ ⟨0, by omega⟩ (hA1.symm ▸ hMeta.2.2.2.1)
    (hA1.symm ▸ hMeta.2.2.2.2.1) (hA1.symm ▸ hLinks.2.1) (by
      rw [hA1]
      exact hLinks.2.2.1)
  have hLdSet : loadU8 (dataPtr (S.slots.slotPtr 1)) EpochOff.settled S.slots.sPre = .ok 1 S.slots.sPre := by
    unfold loadU8 rawLoadU8
    rw [hF1.readU8 EpochOff.settled (by
      rw [hA1, hMeta.2.2.2.2.1]
      decide), hA1]
    exact congrArg (SvmStep.ok · S.slots.sPre) hLinks.2.2.2.1
  have hPidEq : readPubkey S.slots.sPre S.slots.progIdPtr = pid :=
    serializeTx_progId_eq c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
      [bidder] claimQuoteIx pid S.bounds
  have hRecOwn : pubkeyEq (ownerPtr (S.slots.slotPtr 2)) S.slots.progIdPtr S.slots.sPre =
      .ok true S.slots.sPre :=
    pubkeyEq_fwd (by
      change accOwner S.slots.sPre (S.slots.slotPtr 2) = _
      rw [hF2.owner, hA2, hMeta.2.2.2.2.2.2.1, hPidEq])
  have hRecLen : AccountView.dataLen (S.slots.slotPtr 2) S.slots.sPre = .ok BidOff.size S.slots.sPre := by
    unfold AccountView.dataLen rawLoadU64
    rw [hF2.dataLen, hA2, hMeta.2.2.2.2.2.2.2.1]
    rfl
  have hRecMag : loadU32 (dataPtr (S.slots.slotPtr 2)) BidOff.magic S.slots.sPre =
      .ok MAGIC_BID S.slots.sPre := by
    unfold loadU32 rawLoadU32
    rw [hF2.readU32 BidOff.magic (by
      rw [hA2, hMeta.2.2.2.2.2.2.2.1]
      decide), hA2]
    exact congrArg (SvmStep.ok · S.slots.sPre) hLinks.2.2.2.2.1
  have hRecCfg : pubkeyEq (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) (keyPtr (S.slots.slotPtr 0))
      S.slots.sPre = .ok true S.slots.sPre :=
    pubkeyEq_fwd (by
      change readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.cfg) =
        accKey S.slots.sPre (S.slots.slotPtr 0)
      rw [hF2.readPubkey BidOff.cfg (by
        rw [hA2, hMeta.2.2.2.2.2.2.2.1]
        decide), hA2, hF0.key]
      exact hLinks.2.2.2.2.2.1)
  have hRecEp : pubkeyEq (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) (keyPtr (S.slots.slotPtr 1))
      S.slots.sPre = .ok true S.slots.sPre :=
    pubkeyEq_fwd (by
      change readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.epochAcc) =
        accKey S.slots.sPre (S.slots.slotPtr 1)
      rw [hF2.readPubkey BidOff.epochAcc (by
        rw [hA2, hMeta.2.2.2.2.2.2.2.1]
        decide), hA2, hF1.key]
      exact hLinks.2.2.2.2.2.2.1)
  have hRecBid : pubkeyEq (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) (keyPtr (S.slots.slotPtr 3))
      S.slots.sPre = .ok true S.slots.sPre :=
    pubkeyEq_fwd (by
      change readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 2) + BidOff.bidder) =
        accKey S.slots.sPre (S.slots.slotPtr 3)
      rw [hF2.readPubkey BidOff.bidder (by
        rw [hA2, hMeta.2.2.2.2.2.2.2.1]
        decide), hA2, hF3.key]
      exact hLinks.2.2.2.2.2.2.2.1)
  have hLdEpId : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.epochId S.slots.sPre =
      .ok (epEpochId ep0.data) S.slots.sPre := by
    unfold loadU64 rawLoadU64 epEpochId
    rw [hF1.readU64 EpochOff.epochId (by
      rw [hA1, hMeta.2.2.2.2.1]
      decide), hA1]
  have hLdRecId : loadU64 (dataPtr (S.slots.slotPtr 2)) BidOff.epochId S.slots.sPre =
      .ok (epEpochId ep0.data) S.slots.sPre := by
    unfold loadU64 rawLoadU64
    rw [hF2.readU64 BidOff.epochId (by
      rw [hA2, hMeta.2.2.2.2.2.2.2.1]
      decide), hA2]
    exact congrArg (SvmStep.ok · S.slots.sPre) hLinks.2.2.2.2.2.2.2.2.1
  have hEqQV : pubkeyEq (keyPtr (S.slots.slotPtr 5)) (dataPtr (S.slots.slotPtr 0) + RewOff.quoteVault)
      S.slots.sPre = .ok true S.slots.sPre :=
    pubkeyEq_fwd (by
      change accKey S.slots.sPre (S.slots.slotPtr 5) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.quoteVault)
      rw [hF5.key, hF0.readPubkey RewOff.quoteVault (by
        rw [hA0, hMeta.2.1]
        decide), hA0]
      exact hLinks.2.2.2.2.2.2.2.2.2.1)
  have hEqQM : pubkeyEq (keyPtr (S.slots.slotPtr 7)) (dataPtr (S.slots.slotPtr 0) + RewOff.quoteMint)
      S.slots.sPre = .ok true S.slots.sPre :=
    pubkeyEq_fwd (by
      change accKey S.slots.sPre (S.slots.slotPtr 7) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.quoteMint)
      rw [hF7.key, hF0.readPubkey RewOff.quoteMint (by
        rw [hA0, hMeta.2.1]
        decide), hA0]
      exact hLinks.2.2.2.2.2.2.2.2.2.2)
  have hNe56 : pubkeyEq (keyPtr (S.slots.slotPtr 5)) (keyPtr (S.slots.slotPtr 6)) S.slots.sPre =
      .ok false S.slots.sPre :=
    pubkeyEq_fwd_false (by
      change accKey S.slots.sPre (S.slots.slotPtr 5) ≠ accKey S.slots.sPre (S.slots.slotPtr 6)
      rw [hF5.key, hF6.key]
      exact S.key_ne (i := ⟨5, by omega⟩) (j := ⟨6, by omega⟩) (Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 6)))
  have hChkTok : LeanSVM.Token2022.checkTokenOr2022ProgWithErr (S.slots.slotPtr 8)
      PErr.invalidTokenProg S.slots.sPre = .ok () S.slots.sPre :=
    checkTokenOr2022Prog_spl_fwd (by
      change accKey S.slots.sPre (S.slots.slotPtr 8) = splTokenProgId
      rw [hF8.key]
      rfl)
  have hOwnM : requireKeyEq (ownerPtr (S.slots.slotPtr 7)) (keyPtr (S.slots.slotPtr 8))
      PErr.invalidTokenProg S.slots.sPre = .ok () S.slots.sPre :=
    requireKeyEq_fwd (by
      change accOwner S.slots.sPre (S.slots.slotPtr 7) = accKey S.slots.sPre (S.slots.slotPtr 8)
      rw [hF7.owner, hA7, hOwnSpl.1, hF8.key]
      rfl)
  have hOwnV : requireKeyEq (ownerPtr (S.slots.slotPtr 5)) (keyPtr (S.slots.slotPtr 8))
      PErr.invalidTokenProg S.slots.sPre = .ok () S.slots.sPre :=
    requireKeyEq_fwd (by
      change accOwner S.slots.sPre (S.slots.slotPtr 5) = accKey S.slots.sPre (S.slots.slotPtr 8)
      rw [hF5.owner, hA5, hOwnSpl.2, hF8.key]
      rfl)
  have hLdQ : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePot S.slots.sPre =
      .ok (epQuotePot ep0.data) S.slots.sPre := by
    unfold loadU64 rawLoadU64 epQuotePot
    rw [hF1.readU64 EpochOff.quotePot (by
      rw [hA1, hMeta.2.2.2.2.1]
      decide), hA1]
  have hLdV : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.virtBids S.slots.sPre =
      .ok (epVirtBids ep0.data) S.slots.sPre := by
    unfold loadU64 rawLoadU64 epVirtBids
    rw [hF1.readU64 EpochOff.virtBids (by
      rw [hA1, hMeta.2.2.2.2.1]
      decide), hA1]
  have hLdT : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.totalBids S.slots.sPre =
      .ok (epTotalBids ep0.data) S.slots.sPre := by
    unfold loadU64 rawLoadU64 epTotalBids
    rw [hF1.readU64 EpochOff.totalBids (by
      rw [hA1, hMeta.2.2.2.2.1]
      decide), hA1]
  have hLdB : loadU64 (dataPtr (S.slots.slotPtr 2)) BidOff.amount S.slots.sPre =
      .ok (bidAmount rec0.data) S.slots.sPre := by
    unfold loadU64 rawLoadU64 bidAmount
    rw [hF2.readU64 BidOff.amount (by
      rw [hA2, hMeta.2.2.2.2.2.2.2.1]
      decide), hA2]
  rw [hDisp]
  unfold handleClaimQuote
  rw [bind_ok hParse]
  dsimp only
  rw [bind_ok (require_succeeds _ _ _ (decide_eq_true hGe9)),
    bind_ok hNc0, bind_ok hNc1, bind_ok hNc2, bind_ok hNc3,
    bind_ok hNc4, bind_ok hNc5, bind_ok hNc6, bind_ok hNc7,
    bind_ok (requireNonDup_fwd S ⟨0, by omega⟩), bind_ok (requireNonDup_fwd S ⟨1, by omega⟩),
    bind_ok (requireNonDup_fwd S ⟨2, by omega⟩), bind_ok (requireNonDup_fwd S ⟨3, by omega⟩),
    bind_ok (requireNonDup_fwd S ⟨4, by omega⟩), bind_ok (requireNonDup_fwd S ⟨5, by omega⟩),
    bind_ok (requireNonDup_fwd S ⟨6, by omega⟩), bind_ok (requireNonDup_fwd S ⟨7, by omega⟩),
    bind_ok (requireNonDup_fwd S ⟨8, by omega⟩),
    bind_ok hSig3, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hWr0, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hWr1, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hWr2, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hWr3, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hNe23, bind_ok (require_succeeds (!false) _ _ rfl),
    bind_ok hChkCfg, bind_ok hChkEp,
    bind_ok hLdSet, bind_ok (require_succeeds ((1 : UInt8) == 1) _ _ rfl),
    bind_ok hRecOwn, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hRecLen, bind_ok (require_succeeds (BidOff.size == BidOff.size) _ _ rfl),
    bind_ok hRecMag, bind_ok (require_succeeds (MAGIC_BID == MAGIC_BID) _ _ rfl),
    bind_ok hRecCfg, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hRecEp, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hRecBid, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hLdEpId, bind_ok hLdRecId, bind_ok (require_succeeds _ _ _ (beq_self_eq_true _)),
    bind_ok hEqQV, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hEqQM, bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hNe56, bind_ok (require_succeeds (!false) _ _ rfl),
    bind_ok hChkTok, bind_ok hOwnM, bind_ok hOwnV,
    bind_ok hLdQ, bind_ok hLdV, bind_ok hLdT, bind_ok hLdB]

/-! ### 3. Pure Payout Computation Step -/

theorem claim_payout_step (qPot bidAmt totBids virtBids : UInt64) (s : SvmState)
    (hBidLe : bidAmt.toNat ≤ totBids.toNat) (hSum : totBids.toNat + virtBids.toNat < 2 ^ 64)
    (hRoom : StackRoom s 8) :
    let pay := UInt64.ofNat (batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat)
    (do
      let mut payout : UInt64 := 0
      if bidAmt > 0 && totBids > 0 then
        let denom ← checkedAdd64 totBids virtBids
        payout ← Math.mulDiv64 qPot bidAmt denom
      pure payout) s = .ok pay s ∧
    pay.toNat = batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat := by
  dsimp only
  by_cases hPos : (decide (bidAmt > 0) && decide (totBids > 0)) = true
  · have hPosBoth : 0 < bidAmt ∧ 0 < totBids := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hPos
      exact hPos
    have hTNat : 0 < totBids.toNat := UInt64.lt_iff_toNat_lt.mp hPosBoth.2
    have hDenN : (totBids + virtBids).toNat = totBids.toNat + virtBids.toNat :=
      u64_add_toNat_noWrap hSum
    have hDenNe : totBids + virtBids ≠ 0 := by
      intro h0
      have := congrArg UInt64.toNat h0
      rw [hDenN, UInt64.toNat_zero] at this
      omega
    have hAdd : checkedAdd64 totBids virtBids s = .ok (totBids + virtBids) s := by
      unfold checkedAdd64
      have hGe : totBids + virtBids ≥ totBids := UInt64.le_iff_toNat_le.mpr (by omega)
      simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
        decide_eq_true hGe, ↓reduceIte]
    have hLeQ : floorMulDiv qPot.toNat bidAmt.toNat (totBids + virtBids).toNat ≤ qPot.toNat := by
      unfold floorMulDiv
      rw [hDenN]
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_comm (totBids.toNat + virtBids.toNat)]
      exact Nat.mul_le_mul_left qPot.toNat (Nat.le_trans hBidLe (Nat.le_add_right _ _))
    have hNoOv : floorMulDiv qPot.toNat bidAmt.toNat (totBids + virtBids).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hLeQ qPot.toNat_lt
    obtain ⟨r, hMd, hEq⟩ := mulDiv64_plain qPot bidAmt (totBids + virtBids) s hDenNe hNoOv hRoom
    have hNatEq : floorMulDiv qPot.toNat bidAmt.toNat (totBids + virtBids).toNat =
        batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat := by
      unfold floorMulDiv batchPayoutNat
      have hDnz : totBids.toNat + virtBids.toNat ≠ 0 := by omega
      rw [hDenN, ite_eq_right (fun h => absurd h hDnz)]
    have hR : r = UInt64.ofNat (batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [hEq, hNatEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPayNat : (UInt64.ofNat (batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat)).toNat =
        batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat := by
      rw [← hR, hEq, hNatEq]
    refine ⟨?_, hPayNat⟩
    simp only [hPos, ↓reduceIte]
    rw [bind_ok hAdd, bind_ok hMd, hR]
    rfl
  · have hF : (decide (bidAmt > 0) && decide (totBids > 0)) = false :=
      Bool.eq_false_iff.mpr hPos
    have hZero : batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat = 0 := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hF
      unfold batchPayoutNat
      rcases hF with hb | ht
      · have hB0 : bidAmt.toNat = 0 := by
          have hN : ¬ (0 : UInt64).toNat < bidAmt.toNat := fun h => hb (UInt64.lt_iff_toNat_lt.mpr h)
          simp only [UInt64.toNat_zero] at hN
          omega
        simp [hB0]
      · have hT0 : totBids.toNat = 0 := by
          have hN : ¬ (0 : UInt64).toNat < totBids.toNat := fun h => ht (UInt64.lt_iff_toNat_lt.mpr h)
          simp only [UInt64.toNat_zero] at hN
          omega
        have hB0 : bidAmt.toNat = 0 := by omega
        simp [hB0]
    refine ⟨?_, ?_⟩
    · simp only [hF, Bool.false_eq_true, ↓reduceIte, hZero]
      rfl
    · rw [hZero]
      rfl

/-! ### 4. CEI Write-Region Predicate & CPI Transport -/

def claimCeiWrites {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (x : Ptr) : Prop :=
  S.slots.inDirtyDataSlots [0, 1, 2] x ∨
  inSpan (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨
  inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x

theorem claimCeiWrites_avoid_callerHeader {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 4 ≤ ms.length)
    {x : Ptr} (hx : claimCeiWrites S x) :
    ¬ CpiCallerFrame.CallerHeaderByte ACC_MEM_LO S.slots.specs x := by
  rcases hx with hData | hL2 | hL3
  · exact CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots S.slots hData
  · have h2S : 2 < S.slots.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      omega
    have hNd2 : (S.slots.specs[2]'h2S).isDup = false := S.slots.hNonDup ⟨2, by omega⟩ (S.nonDup ⟨2, by omega⟩)
    have hL2N : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO S.slots.specs 2).toNat + 72 :=
      CpiCallerFrame.hdr_add_toNat S.slots.validInput h2S hNd2 (o := ABI.accLamportsOffset) (by decide)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hL2
    exact CpiCallerFrame.CallerHeaderByte.not_body S.slots.validInput h2S hNd2 (.inl ⟨by omega, by omega⟩)
  · have h3S : 3 < S.slots.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      omega
    have hNd3 : (S.slots.specs[3]'h3S).isDup = false := S.slots.hNonDup ⟨3, by omega⟩ (S.nonDup ⟨3, by omega⟩)
    have hL3N : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO S.slots.specs 3).toNat + 72 :=
      CpiCallerFrame.hdr_add_toNat S.slots.validInput h3S hNd3 (o := ABI.accLamportsOffset) (by decide)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hL3
    exact CpiCallerFrame.CallerHeaderByte.not_body S.slots.validInput h3S hNd3 (.inl ⟨by omega, by omega⟩)

theorem claimCeiWrites_inDirty0123 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 4 ≤ ms.length)
    {x : Ptr} (hx : claimCeiWrites S x) :
    S.slots.inDirtySlots [0, 1, 2, 3] x := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases hx with ⟨d, hd, hnd, hInD⟩ | hL2 | hL3
  · have hId := S.slots.slot_info hnd
    have hDN : (S.slots.dataPtr d.val).toNat = (S.slots.slotPtr d.val).toNat + 88 := by
      change (S.slots.slotPtr d.val + 88).toNat = _
      exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    unfold inSpanNat at hInD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨d, ?_, hnd, by
      unfold inSlotFull inSpanNat
      omega⟩
    rcases hd with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]
  · have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
    dsimp only at hI2
    have hL2N : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    unfold inSpan at hL2
    exact ⟨⟨2, by omega⟩, by simp, S.nonDup ⟨2, by omega⟩, by
      dsimp only
      unfold inSlotFull inSpanNat
      omega⟩
  · have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
    dsimp only at hI3
    have hL3N : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    unfold inSpan at hL3
    exact ⟨⟨3, by omega⟩, by simp, S.nonDup ⟨3, by omega⟩, by
      dsimp only
      unfold inSlotFull inSpanNat
      omega⟩

theorem claim_eff_transport {c : Chain} {pid cfg ep rec bidder auth qVault dstTok qMint : Pubkey}
    {v0 dst0 m0 : ChainAcct} {pay : UInt64} {qDec : UInt8}
    (S : LocalTxSetup c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
      [bidder] claimQuoteIx pid)
    (hA5 : S.slots.acct ⟨5, by simp [claimQuoteMetas]⟩ = v0)
    (hA6 : S.slots.acct ⟨6, by simp [claimQuoteMetas]⟩ = dst0)
    (hA7 : S.slots.acct ⟨7, by simp [claimQuoteMetas]⟩ = m0)
    (hSrcR : RewSplSrcReady v0 qMint auth) (hMintR : RewSplMintReady m0 qDec)
    (hDstR : RewSplDstReady dst0 qMint)
    (hDebit : pay ≤ v0.splAmount) (hCredit : dst0.splAmount.toNat + pay.toNat < 2 ^ 64)
    {sEff : SvmState} (hEq : sEff = { S.slots.sPre with mem := sEff.mem })
    (hFrame : MemStackOr S.slots.sPre sEff (claimCeiWrites S)) :
    ConstructiveAuto.TransferInputsGeneral sEff (S.slots.slotPtr 8) (S.slots.slotPtr 5)
      (S.slots.slotPtr 7) (S.slots.slotPtr 6) (S.slots.slotPtr 4) pay qDec := by
  have hLen9 : (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId).length = 9 := rfl
  have hFacts : SplTransferFacts (S.slots.acct ⟨5, by omega⟩) (S.slots.acct ⟨7, by omega⟩)
      (S.slots.acct ⟨6, by omega⟩) (S.slots.key ⟨7, by omega⟩) (S.slots.key ⟨4, by omega⟩)
      pay qDec := by
    rw [hA5, hA6, hA7]
    exact {
      srcOwner := hSrcR.1
      mintOwner := hMintR.1
      dstOwner := hDstR.1
      srcSize := hSrcR.2.1
      mintSize := hMintR.2.1
      dstSize := hDstR.2.1
      mintInit := hMintR.2.2.2.2.1
      mintDecimals := hMintR.2.2.2.2.2
      srcInit := hSrcR.2.2.2.2.1
      dstInit := hDstR.2.2.2.2.1
      srcMint := hSrcR.2.2.2.2.2.1
      dstMint := hDstR.2.2.2.2.2.1
      srcNative := hSrcR.2.2.2.2.2.2.1
      dstNative := hDstR.2.2.2.2.2.2
      srcAuthority := hSrcR.2.2.2.2.2.2.2.1
      noMatchingDelegate := hSrcR.2.2.2.2.2.2.2.2
      debit := UInt64.le_iff_toNat_le.mp hDebit
      credit := hCredit
      srcNonExec := hSrcR.2.2.2.1
      dstNonExec := hDstR.2.2.2.1 }
  have hDist576 : [(⟨5, by omega⟩ : Fin (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint
      splTokenProgId).length), ⟨7, by omega⟩, ⟨6, by omega⟩].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 7),
      Fin.ne_of_val_ne (by decide : (5 : Nat) ≠ 6)⟩,
      Fin.ne_of_val_ne (by decide : (7 : Nat) ≠ 6)⟩
  have hPreI := pdaTransferInputs S (tok := ⟨8, by omega⟩) (src := ⟨5, by omega⟩)
    (mint := ⟨7, by omega⟩) (dst := ⟨6, by omega⟩) (auth := ⟨4, by omega⟩) hDist576
    (by
      change metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId) qVault = true
      simp [claimQuoteMetas, metaIsWritable])
    (by
      change metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId) dstTok = true
      simp [claimQuoteMetas, metaIsWritable]) hFacts rfl
  have hDirty0123 : MemStackOr S.slots.sPre sEff (S.slots.inDirtySlots [0, 1, 2, 3]) :=
    hFrame.weaken fun _ hx => claimCeiWrites_inDirty0123 S (by omega) hx
  have hStVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h88Val : (88 : UInt64).toNat = 88 := rfl
  have hCleanWin (j : Fin (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId).length)
      (hGe4 : 4 ≤ j.val) (w : UInt64)
      (hW : w.toNat ≤ 88 + (S.slots.acct j).data.size) :
      AccMemUnchanged sEff S.slots.sPre (S.slots.slotPtr j.val) w := by
    intro x hx
    have hIJ := S.slots.slot_info (S.nonDup j)
    dsimp only at hIJ
    unfold inSpan at hx
    exact hDirty0123 x (by
      rintro (hLt | ⟨d, hd, _, hInD⟩)
      · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        have hNe : j.val ≠ d.val := by
          rcases hd with h0 | h1 | h2 | h3
          · omega
          · omega
          · omega
          · omega
        exact slot_inSlotFull_disjoint S j.isLt d.isLt hNe (x := x)
          (by
            unfold inSlotFull inSpanNat
            rw [show S.slots.acct ⟨j.val, j.isLt⟩ = S.slots.acct j from rfl]
            omega) hInD)
  have hLens : sEff.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens := by rw [hEq]
  have hSlotOk (j : Fin (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId).length)
      (m : Bool) (hEx : (!m || !(S.slots.acct j).executable) = true) :
      AgaveAuto.CallerSlotConsistent sEff (S.slots.slotPtr j.val) m :=
    (CpiCallerTransport.callerSlotCert_of_serialized S.slots (S.nonDup j) hEx).of_memStackOr
      hLens hFrame (fun _ hx => claimCeiWrites_avoid_callerHeader S (by omega) hx)
  exact SplTransport.transfer_after_writes hPreI (by rw [hEq]) (by rw [hEq]) (by rw [hEq]) (by rw [hEq])
    (fun h => absurd h (by
      rw [hEq]
      simp [TxSlotBundle.sPre, serializeTx]))
    (hSlotOk ⟨5, by omega⟩ true (by
      rw [hA5, hSrcR.2.2.2.1]
      rfl))
    (hSlotOk ⟨7, by omega⟩ false rfl)
    (hSlotOk ⟨6, by omega⟩ true (by
      rw [hA6, hDstR.2.2.2.1]
      rfl))
    (hSlotOk ⟨4, by omega⟩ false rfl)
    (hCleanWin ⟨8, by omega⟩ (show 4 ≤ (8 : Nat) by decide) 88 (by omega))
    (hCleanWin ⟨5, by omega⟩ (show 4 ≤ (5 : Nat) by decide) 253 (by
      rw [hA5, hSrcR.2.1]
      decide))
    (hCleanWin ⟨7, by omega⟩ (show 4 ≤ (7 : Nat) by decide) 170 (by
      rw [hA7, hMintR.2.1]
      decide))
    (hCleanWin ⟨6, by omega⟩ (show 4 ≤ (6 : Nat) by decide) 253 (by
      rw [hA6, hDstR.2.1]
      decide))
    (hCleanWin ⟨4, by omega⟩ (show 4 ≤ (4 : Nat) by decide) 88 (by omega))

end Percolator.Reward.Proofs
