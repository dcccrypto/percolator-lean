import Percolator.Reward.Proofs.RewardClaimCei

/-!
# Percolator.Reward.Proofs.RewardClaimLiveness

Proves Promise 12 (`ClaimQuoteForwardLiveness`) over REAL `Percolator.RewardModule.dispatch` +
`defaultCpiHandler`:
- Given a settled epoch, matching `BidReceipt`, and ledger invariants (`SPL(quoteVault) ≥
  active + rollover + pending`, `claimedQuote + pay ≤ quotePaid`, `quotePaid - claimedQuote ≤
  pendingClaims`, `claimedBids + bidAmt ≤ totalBids`), `ClaimQuote` succeeds paying exact
  `batchPayoutNat`, permanently closing and reaping `bidReceipt` (`c'.accts rec = none`) with
  100% rent refund to `bidder`, updating `claimedBids` / `claimedQuote` / `pendingClaims` /
  `rolloverQuote` (including final-claim dust sweep), and strictly framing all other accounts.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem claim_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) :
    ((m >>= f) >>= g) = (m >>= fun x => f x >>= g) := by
  funext s
  cases hm : m s
  · simp [Bind.bind, SolanaM.bind, hm]
  · simp [Bind.bind, SolanaM.bind, hm]

private theorem claim_if_bind {α : Type} (P : Prop) [Decidable P]
    (a b : SolanaM Unit) (k : SolanaM α) :
    (if P then (a >>= fun _ => k) else (b >>= fun _ => k)) =
      ((if P then a else b) >>= fun _ => k) := by
  funext s
  by_cases h : P
  · simp [h]
  · simp [h]

private theorem claim_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) :
    (pure a >>= f) = f a := rfl

/-- Promise 12 (`ClaimQuoteForwardLiveness`) proved over real `RewardModule.dispatch`. -/
theorem claimQuoteForwardLiveness_proved : ClaimQuoteForwardLiveness := by
  unfold ClaimQuoteForwardLiveness
  intro c pid cfg ep rec bidder auth qVault dstTok qMint cfg0 ep0 rec0 bid0 v0 dst0 m0
  dsimp only
  intro S hLive hAc hMeta hLinks hOwnSpl hBounds hPosHyp
  have hLen9 : (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId).length = 9 := rfl
  let qPot := epQuotePot ep0.data
  let virtBids := epVirtBids ep0.data
  let totBids := epTotalBids ep0.data
  let bidAmt := bidAmount rec0.data
  let pay : UInt64 := UInt64.ofNat
    (batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat)
  let dust : UInt64 :=
    if 0 < totBids ∧ epClaimedBids ep0.data + bidAmt = totBids then
      epQuotePaid ep0.data - (epClaimedQuote ep0.data + pay)
    else 0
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
  have hA3 : S.slots.acct ⟨3, by omega⟩ = bid0 := by
    unfold TxSlotBundle.acct
    change c.acctOrEmpty bidder = bid0
    rw [Chain.acctOrEmpty, hAc.2.2.2.1]
  have hA5 : S.slots.acct ⟨5, by omega⟩ = v0 := by
    unfold TxSlotBundle.acct
    change c.acctOrEmpty qVault = v0
    rw [Chain.acctOrEmpty, hAc.2.2.2.2.1]
  have hA6 : S.slots.acct ⟨6, by omega⟩ = dst0 := by
    unfold TxSlotBundle.acct
    change c.acctOrEmpty dstTok = dst0
    rw [Chain.acctOrEmpty, hAc.2.2.2.2.2.1]
  have hA7 : S.slots.acct ⟨7, by omega⟩ = m0 := by
    unfold TxSlotBundle.acct
    change c.acctOrEmpty qMint = m0
    rw [Chain.acctOrEmpty, hAc.2.2.2.2.2.2]
  have hWr0 : metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
      cfg = true := by simp [claimQuoteMetas, metaIsWritable]
  have hWr1 : metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
      ep = true := by simp [claimQuoteMetas, metaIsWritable]
  have hWr2 : metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
      rec = true := by simp [claimQuoteMetas, metaIsWritable]
  have hWr3 : metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
      bidder = true := by simp [claimQuoteMetas, metaIsWritable]
  have hWr5 : metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
      qVault = true := by simp [claimQuoteMetas, metaIsWritable]
  have hWr6 : metaIsWritable (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
      dstTok = true := by simp [claimQuoteMetas, metaIsWritable]
  have hCfgSz : cfg0.data.size = RewOff.size.toNat := hMeta.2.1
  have hEpSz : ep0.data.size = EpochOff.size.toNat := hMeta.2.2.2.2.1
  have hRecSz : rec0.data.size = BidOff.size.toNat := hMeta.2.2.2.2.2.2.2.1
  have hStVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hSpPre : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
  have hRoom8 : StackRoom S.slots.sPre 8 :=
    ⟨by rw [hSpPre]
        omega,
     by rw [hSpPre]
        omega⟩
  have hPref := claim_prefix_fwd S hAc hMeta hLinks hOwnSpl
  obtain ⟨hPayRun, hPayNat⟩ := claim_payout_step qPot bidAmt totBids virtBids S.slots.sPre
    (by
      have hCb := hBounds.1.2.1
      dsimp only [bidAmt, totBids]
      omega) hBounds.1.2.2.2.2 hRoom8
  obtain ⟨sEff, hCeiRun, hEqEff, hMemEff, hL2E, hL3E, hCbE, hCqE, hPendE, hRollE, hCfgLoE⟩ :=
    claim_cei_fwd S hA0 hA1 hA2 hA3 hCfgSz hEpSz hRecSz (pay := pay)
      hBounds.1.2.1 hBounds.1.2.2.1 hBounds.1.2.2.2.1 hBounds.2.1 hBounds.2.2
  -- Helper: split `dispatch` RHS cleanly at payout + CEI + optional CPI + log64
  have hSplitDisp (k : UInt64 → SolanaM Unit) :
      (do
        let mut payout : UInt64 := 0
        if bidAmt > 0 && totBids > 0 then
          let denom ← checkedAdd64 totBids virtBids
          payout ← Math.mulDiv64 qPot bidAmt denom
        k payout) S.slots.sPre = k pay S.slots.sPre := by
    have hB : ((do
        let mut payout : UInt64 := 0
        if bidAmt > 0 && totBids > 0 then
          let denom ← checkedAdd64 totBids virtBids
          payout ← Math.mulDiv64 qPot bidAmt denom
        pure payout) >>= k) S.slots.sPre = k pay S.slots.sPre := bind_ok hPayRun
    by_cases hC : (decide (bidAmt > 0) && decide (totBids > 0)) = true
    · simp only [hC, ↓reduceIte, claim_bind_assoc, claim_pure_bind] at hB ⊢
      exact hB
    · simp only [hC] at hB ⊢
      exact hB
  have hSplitCei (k : SolanaM Unit) :
      (do
        CPI.zeroWords (dataPtr (S.slots.slotPtr 2)) 0 (BidOff.size >>> 3)
        storeU32 (dataPtr (S.slots.slotPtr 2)) BidOff.magic MAGIC_CLOSED
        let recLam ← AccountView.lamports (S.slots.slotPtr 2)
        let bidLam ← AccountView.lamports (S.slots.slotPtr 3)
        AccountView.setLamports (S.slots.slotPtr 3) (← checkedAdd64 bidLam recLam)
        AccountView.setLamports (S.slots.slotPtr 2) 0
        let newClaimedBids ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedBids) bidAmt
        SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
        storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedBids newClaimedBids
        if pay > 0 then
          let newClaimed ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote) pay
          let quotePaid ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid
          SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
          storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote newClaimed
          let newPend ← checkedSub64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) pay
            Err.arithmeticOverflow
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
        if totBids > 0 && newClaimedBids == totBids then
          let curClaimedQ ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote
          let quotePaid ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid
          let d ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
          if d > 0 then
            let newPend ← checkedSub64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) d
              Err.arithmeticOverflow
            let newRoll ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote) d
            storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
            storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote newRoll
            storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote quotePaid
        k) S.slots.sPre = k sEff := by
    have hJoin :
        ((do
          CPI.zeroWords (dataPtr (S.slots.slotPtr 2)) 0 (BidOff.size >>> 3)
          storeU32 (dataPtr (S.slots.slotPtr 2)) BidOff.magic MAGIC_CLOSED
          let recLam ← AccountView.lamports (S.slots.slotPtr 2)
          let bidLam ← AccountView.lamports (S.slots.slotPtr 3)
          AccountView.setLamports (S.slots.slotPtr 3) (← checkedAdd64 bidLam recLam)
          AccountView.setLamports (S.slots.slotPtr 2) 0
          let newClaimedBids ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedBids) bidAmt
          SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
          storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedBids newClaimedBids
          if pay > 0 then
            let newClaimed ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote) pay
            let quotePaid ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid
            SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
            storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote newClaimed
            let newPend ← checkedSub64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) pay
              Err.arithmeticOverflow
            storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
          if totBids > 0 && newClaimedBids == totBids then
            let curClaimedQ ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote
            let quotePaid ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid
            let d ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
            if d > 0 then
              let newPend ← checkedSub64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) d
                Err.arithmeticOverflow
              let newRoll ← checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote) d
              storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
              storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote newRoll
              storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote quotePaid) >>= fun _ => k)
          S.slots.sPre = k sEff := by
      rw [bind_ok hCeiRun]
    simp only [claim_bind_assoc, ← claim_if_bind, claim_pure_bind] at hJoin ⊢
    exact hJoin
  -- Helpers: header preservation on slots 0, 1, and owner/dataLen of slot 3 under `claimCeiWrites`
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hNotCeiHdr (j : Fin (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId).length)
      (hj : j.val = 0 ∨ j.val = 1) (x : Ptr)
      (hx : inSpan (S.slots.slotPtr j.val) 88 x) : ¬ claimCeiWrites S x := by
    have hIJ := S.slots.slot_info (S.nonDup j)
    dsimp only at hIJ
    unfold inSpan at hx
    rintro (⟨d, hd, hnd, hInD⟩ | hL2 | hL3)
    · have hId := S.slots.slot_info hnd
      dsimp only at hId
      have hDN : (S.slots.dataPtr d.val).toNat = (S.slots.slotPtr d.val).toNat + 88 := by
        change (S.slots.slotPtr d.val + 88).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      unfold inSpanNat at hInD
      by_cases hEqD : j.val = d.val
      · rw [← hEqD] at hDN hInD
        omega
      · exact slot_inSlotFull_disjoint S j.isLt d.isLt hEqD (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            change (S.slots.slotPtr d.val).toNat ≤ x.toNat ∧
              x.toNat < (S.slots.slotPtr d.val).toNat +
                (88 + (S.slots.acct d).data.size + ABI.maxPermittedDataIncrease.toNat)
            omega)
    · have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
      dsimp only at hI2
      have hL2N : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      unfold inSpan at hL2
      exact slot_inSlotFull_disjoint S j.isLt (by omega : 2 < _) (by omega) (x := x)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          omega)
    · have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
      dsimp only at hI3
      have hL3N : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      unfold inSpan at hL3
      exact slot_inSlotFull_disjoint S j.isLt (by omega : 3 < _) (by omega) (x := x)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          omega)
  have hNotCei3NonLam (x : Ptr) (hx : inSpan (S.slots.slotPtr 3) 88 x)
      (hNL : ¬ inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x) : ¬ claimCeiWrites S x := by
    have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
    dsimp only at hI3
    unfold inSpan at hx
    rintro (⟨d, hd, hnd, hInD⟩ | hL2 | hL3)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      have hNe : (3 : Nat) ≠ d.val := by
        rcases hd with h0 | h1 | h2
        · omega
        · omega
        · omega
      have hId := S.slots.slot_info hnd
      dsimp only at hId
      have hDN : (S.slots.dataPtr d.val).toNat = (S.slots.slotPtr d.val).toNat + 88 := by
        change (S.slots.slotPtr d.val + 88).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
      unfold inSpanNat at hInD
      exact slot_inSlotFull_disjoint S (i := 3) (j := d.val) (by omega) d.isLt hNe (x := x)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          change (S.slots.slotPtr d.val).toNat ≤ x.toNat ∧
            x.toNat < (S.slots.slotPtr d.val).toNat +
              (88 + (S.slots.acct d).data.size + ABI.maxPermittedDataIncrease.toNat)
          omega)
    · have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
      dsimp only at hI2
      have hL2N : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      unfold inSpan at hL2
      exact slot_inSlotFull_disjoint S (i := 3) (j := 2) (by omega) (by omega) (by decide : (3 : Nat) ≠ 2) (x := x)
        (by
          unfold inSlotFull inSpanNat
          omega)
        (by
          unfold inSlotFull inSpanNat
          omega)
    · exact hNL hL3
  have hBidLamNz : bid0.lamports + rec0.lamports ≠ 0 := by
    intro h0
    have h1 := congrArg UInt64.toNat h0
    rw [u64_add_toNat_noWrap hBounds.2.2, UInt64.toNat_zero] at h1
    have hBNz : bid0.lamports.toNat ≠ 0 := fun hz => hMeta.2.2.2.2.2.2.2.2 (UInt64.toNat_inj.mp hz)
    omega
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  dsimp only at hI0 hI1 hI2 hI3
  have hHdr0Eff : AccMemUnchanged S.slots.sPre sEff (S.slots.slotPtr 0) 88 := fun x hx =>
    (hMemEff x (by
      unfold inSpan at hx
      rintro (hLt | hW)
      · omega
      · exact hNotCeiHdr ⟨0, by omega⟩ (Or.inl rfl) x (by
          unfold inSpan
          omega) hW)).symm
  have hHdr1Eff : AccMemUnchanged S.slots.sPre sEff (S.slots.slotPtr 1) 88 := fun x hx =>
    (hMemEff x (by
      unfold inSpan at hx
      rintro (hLt | hW)
      · omega
      · exact hNotCeiHdr ⟨1, by omega⟩ (Or.inr rfl) x (by
          unfold inSpan
          omega) hW)).symm
  have hOwn3Eff : accOwner sEff (S.slots.slotPtr 3) = bid0.owner := by
    have hO3N : (ownerPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 40 := by
      change (S.slots.slotPtr 3 + 40).toNat = _
      exact u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    have hL3N : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hEqO : accOwner sEff (S.slots.slotPtr 3) = accOwner S.slots.sPre (S.slots.slotPtr 3) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hMemEff x (by
          unfold inSpan at hx
          have h32 : (32 : UInt64).toNat = 32 := rfl
          rintro (hLt | hW)
          · omega
          · exact hNotCei3NonLam x (by
              unfold inSpan
              omega) (by
              unfold inSpan
              omega) hW)
    rw [hEqO, (S.facts 3 (by omega)).owner, hA3]
  have hLen3Eff : (sEff.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset)).toNat = bid0.data.size := by
    have hD3N : (S.slots.slotPtr 3 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 3).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have hL3N : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hEqL : sEff.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        hMemEff x (by
          unfold inSpan at hx
          rintro (hLt | hW)
          · omega
          · exact hNotCei3NonLam x (by
              unfold inSpan
              omega) (by
              unfold inSpan
              omega) hW)
    rw [hEqL, (S.facts 3 (by omega)).dataLen, hA3, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    rw [hA3] at hI3
    omega
  -- Common post-commit readback for `rec = none`, `cfg'`, `ep'`, `bid'`
  have hReadCommon (sPost : SvmState)
      (hL2P : sPost.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 0)
      (hL3P : sPost.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = bid0.lamports + rec0.lamports)
      (hCbP : sPost.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) = epClaimedBids ep0.data + bidAmt)
      (hCqP : sPost.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) =
        epClaimedQuote ep0.data + pay + dust)
      (hPendP : sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) =
        rewPendingClaims cfg0.data - pay - dust)
      (hRollP : sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) =
        rewRolloverQuote cfg0.data + dust)
      (hHdr0P : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 0) 88)
      (hHdr1P : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 1) 88)
      (hOwn3P : accOwner sPost (S.slots.slotPtr 3) = bid0.owner)
      (hLen3P : (sPost.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset)).toNat = bid0.data.size) :
      (commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
          [bidder] sPost).accts rec = none ∧
      (∃ cfg' ep' bid',
        (commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
            [bidder] sPost).accts cfg = some cfg' ∧
        (commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
            [bidder] sPost).accts ep = some ep' ∧
        (commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
            [bidder] sPost).accts bidder = some bid' ∧
        bid'.lamports = bid0.lamports + rec0.lamports ∧
        epClaimedBids ep'.data = epClaimedBids ep0.data + bidAmt ∧
        epClaimedQuote ep'.data = epClaimedQuote ep0.data + pay + dust ∧
        rewPendingClaims cfg'.data = rewPendingClaims cfg0.data - pay - dust ∧
        rewRolloverQuote cfg'.data = rewRolloverQuote cfg0.data + dust) := by
    have hK0 : S.slots.key ⟨0, by omega⟩ = cfg := rfl
    have hK1 : S.slots.key ⟨1, by omega⟩ = ep := rfl
    have hK3 : S.slots.key ⟨3, by omega⟩ = bidder := rfl
    have hRecNone : (commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
        [bidder] sPost).accts rec = none :=
      commitTx_slot_reaped c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
        [bidder] sPost hWr2 (j := 2) (by omega) rfl
        (S.slots.hNonDup ⟨2, by omega⟩ (S.nonDup ⟨2, by omega⟩)) hL2P
    obtain ⟨cfg', hCfgC, hCfgEq, hRb0⟩ :=
      slot_readback_of_header S (i := ⟨0, by omega⟩) (hK0.symm ▸ hWr0) (hA0.symm ▸ hMeta.2.2.1) hHdr0P
    obtain ⟨ep', hEpC, hEpEq, hRb1⟩ :=
      slot_readback_of_header S (i := ⟨1, by omega⟩) (hK1.symm ▸ hWr1) (hA1.symm ▸ hMeta.2.2.2.2.2.1) hHdr1P
    have hRb3 : SlotReadback S.slots sPost ⟨3, by omega⟩ :=
      TxCommitFrame.readback_of_fields (S.writableSlot (i := ⟨3, by omega⟩) (hK3.symm ▸ hWr3))
        (by
          rw [hL3P]
          exact hBidLamNz)
        (hA3.symm ▸ hOwn3P) (hA3.symm ▸ hLen3P)
    rw [hK0] at hCfgC hCfgEq
    rw [hK1] at hEpC hEpEq
    refine ⟨hRecNone, cfg', ep',
      (commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
        [bidder] sPost).acctOrEmpty bidder, hCfgC, hEpC, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hK3 ▸ hRb3.lookup
    · have hBL := hRb3.lamports_eq_read
      rw [hK3] at hBL
      exact hBL.trans hL3P
    · rw [hEpEq]
      exact (slot_readU64_of_readback hRb1 (off := EpochOff.claimedBids) (by
        rw [hA1, hEpSz]
        decide)).trans hCbP
    · rw [hEpEq]
      exact (slot_readU64_of_readback hRb1 (off := EpochOff.claimedQuote) (by
        rw [hA1, hEpSz]
        decide)).trans hCqP
    · rw [hCfgEq]
      exact (slot_readU64_of_readback hRb0 (off := RewOff.pendingClaims) (by
        rw [hA0, hCfgSz]
        decide)).trans hPendP
    · rw [hCfgEq]
      exact (slot_readU64_of_readback hRb0 (off := RewOff.rolloverQuote) (by
        rw [hA0, hCfgSz]
        decide)).trans hRollP
  -- Split into `0 < pay` (with SPL Token CPI) and `pay = 0` (no CPI)
  by_cases hPos : 0 < pay
  · obtain ⟨hPda, hSrcR, hMintR, hDstR, hCredit⟩ := hPosHyp hPos
    have hDebit : pay ≤ v0.splAmount := UInt64.le_iff_toNat_le.mpr (by
      have h1 := hBounds.1.1
      have h2 := hBounds.1.2.2.1
      have h3 := hBounds.1.2.2.2.1
      dsimp only [claimPayU64, pay, qPot, bidAmt, totBids, virtBids] at h2 ⊢
      omega)
    have hEffI := claim_eff_transport S hA5 hA6 hA7 hSrcR hMintR hDstR hDebit hCredit hEqEff hMemEff
    have hRoomEff : StackRoom sEff 449 :=
      ⟨by rw [hEqEff, hSpPre]
          omega,
       by rw [hEqEff, hSpPre]
          omega⟩
    have hK0N : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 := by
      change (S.slots.slotPtr 0 + 8).toNat = _
      exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hKey0Eff : readPubkey sEff (keyPtr (S.slots.slotPtr 0)) = cfg := by
      have hEqK : readPubkey sEff (keyPtr (S.slots.slotPtr 0)) =
          readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx =>
          (hHdr0Eff x (by
            unfold inSpan at hx ⊢
            have h32 : (32 : UInt64).toNat = 32 := rfl
            omega)).symm
      rw [hEqK]
      exact (S.facts 0 (by omega)).key
    have hKey4Eff : accKey sEff (S.slots.slotPtr 4) = auth := by
      have hI4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
      dsimp only at hI4
      have hK4N : (keyPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 8 := by
        change (S.slots.slotPtr 4 + 8).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have hEqK : readPubkey sEff (keyPtr (S.slots.slotPtr 4)) =
          readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 4)) :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx =>
          hMemEff x (by
            unfold inSpan at hx
            have h32 : (32 : UInt64).toNat = 32 := rfl
            rintro (hLt | hW)
            · omega
            · obtain ⟨d, hd, _, hInD⟩ := claimCeiWrites_inDirty0123 S (by omega) hW
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              have hNe : (4 : Nat) ≠ d.val := by
                rcases hd with h0 | h1 | h2 | h3
                · omega
                · omega
                · omega
                · omega
              exact slot_inSlotFull_disjoint S (i := 4) (j := d.val) (by omega) d.isLt hNe (x := x)
                (by
                  unfold inSlotFull inSpanNat
                  omega) hInD)
      exact hEqK.trans (S.facts 4 (by omega)).key
    have hCallerPid : sEff.callerProgramId = pubkeyToBytes pid := by
      rw [hEqEff]
      rfl
    have hDer : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey sEff (keyPtr (S.slots.slotPtr 0)))
        (rewPdaBump cfg0.data)) sEff.callerProgramId = pubkeyToBytes (accKey sEff (S.slots.slotPtr 4)) := by
      rw [hKey0Eff, hKey4Eff, hCallerPid, hPda.1]
      unfold pdaDerive pda3SeedsBytes expectedRewAuthPda
      rw [pubkeyToBytes_bytesToPubkey _ (Sha256.hash_length _)]
    obtain ⟨sCpi, hTcs, hDebitPost, hCreditPost, hMemCpi⟩ :=
      ConstructiveAuto.tokenTransferCheckedSigned_exec_ok_general
        (tag := TAG_REW_AUTH) (seed := keyPtr (S.slots.slotPtr 0)) (bump := rewPdaBump cfg0.data)
        hEffI hRoomEff ⟨by omega, by omega⟩
        (by
          rw [hCallerPid]
          simp [pubkeyToBytes, u64ToLeBytes])
        hDer (by
          rw [hKey4Eff]
          exact hPda.2)
    have hLdDec : loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.quoteDecimals sEff =
        .ok (rewQuoteDecimals cfg0.data) sEff := by
      unfold loadU8 rawLoadU8
      change SvmStep.ok (sEff.mem (dataPtr (S.slots.slotPtr 0) + RewOff.quoteDecimals)) sEff = _
      rw [hCfgLoE RewOff.quoteDecimals (by decide)]
      have hR := (S.facts 0 (by omega)).readU8 RewOff.quoteDecimals (by
        rw [hA0, hCfgSz]
        decide)
      rw [hA0] at hR
      exact congrArg (SvmStep.ok · sEff) hR
    have hLdBump : loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump sEff =
        .ok (rewPdaBump cfg0.data) sEff := by
      unfold loadU8 rawLoadU8
      change SvmStep.ok (sEff.mem (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump)) sEff = _
      rw [hCfgLoE RewOff.pdaBump (by decide)]
      have hR := (S.facts 0 (by omega)).readU8 RewOff.pdaBump (by
        rw [hA0, hCfgSz]
        decide)
      rw [hA0] at hR
      exact congrArg (SvmStep.ok · sEff) hR
    -- `transferBalanceWrites (slotPtr 5) (slotPtr 6)` only touches slots 5 and 6 data bytes 64..71
    have hI5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
    have hI6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
    dsimp only at hI5 hI6
    rw [hA5, hSrcR.2.1] at hI5
    rw [hA6, hDstR.2.1] at hI6
    have hD5N : (dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 := by
      change (S.slots.slotPtr 5 + 88).toNat = _
      exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hD6N : (dataPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 88 := by
      change (S.slots.slotPtr 6 + 88).toNat = _
      exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hB5N : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
      u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
    have hB6N : (dataPtr (S.slots.slotPtr 6) + 64).toNat = (dataPtr (S.slots.slotPtr 6)).toNat + 64 :=
      u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
    have hCpiSlotEq (j : Nat) (hj : j < 9) (hj5 : j ≠ 5) (hj6 : j ≠ 6) (x : Ptr)
        (hx : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, by omega⟩).data.size x) :
        sCpi.mem x = sEff.mem x := by
      have hIJ := S.slots.slot_info (S.nonDup ⟨j, by omega⟩)
      dsimp only at hIJ
      unfold inSlotFull inSpanNat at hx
      apply hMemCpi x
      rintro (hLt | (hS5 | hS6))
      · omega
      · unfold inSpan at hS5
        exact slot_inSlotFull_disjoint S (i := j) (j := 5) (by omega) (by omega) hj5 (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hA5, hSrcR.2.1]
            omega)
      · unfold inSpan at hS6
        exact slot_inSlotFull_disjoint S (i := j) (j := 6) (by omega) (by omega) hj6 (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hA6, hDstR.2.1]
            omega)
    have hCpiRdU64 (j : Nat) (hj : j < 9) (hj5 : j ≠ 5) (hj6 : j ≠ 6) {p : Ptr}
        (hFit : p.toNat + 8 ≤ 2 ^ 64)
        (hIn : ∀ x, inSpan p 8 x → inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, by omega⟩).data.size x) :
        sCpi.readU64 p = sEff.readU64 p :=
      readU64_eq_of_memEqRange hFit fun x hx => hCpiSlotEq j hj hj5 hj6 x (hIn x hx)
    have hD0N : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 := by
      change (S.slots.slotPtr 0 + 88).toNat = _
      exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hD1N : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 := by
      change (S.slots.slotPtr 1 + 88).toNat = _
      exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hRewSzV : RewOff.size.toNat = 408 := rfl
    have hEpSzV : EpochOff.size.toNat = 112 := rfl
    have hCbOff : EpochOff.claimedBids.toNat = 104 := rfl
    have hCqOff : EpochOff.claimedQuote.toNat = 96 := rfl
    have hPendOff : RewOff.pendingClaims.toNat = 376 := rfl
    have hRollOff : RewOff.rolloverQuote.toNat = 368 := rfl
    have hL2Cpi : sCpi.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 0 := by
      have hL2N : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      rw [hCpiRdU64 2 (by decide) (by decide) (by decide) (by omega) fun x hx => by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        omega]
      exact hL2E
    have hL3Cpi : sCpi.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = bid0.lamports + rec0.lamports := by
      have hL3N : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      rw [hCpiRdU64 3 (by decide) (by decide) (by decide) (by omega) fun x hx => by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        omega]
      exact hL3E
    have hCbCpi : sCpi.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) =
        epClaimedBids ep0.data + bidAmt := by
      have hO : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat =
          (dataPtr (S.slots.slotPtr 1)).toNat + EpochOff.claimedBids.toNat :=
        u64_add_toNat_noWrap (by
          rw [hA1, hEpSz] at hI1
          omega)
      rw [hCpiRdU64 1 (by decide) (by decide) (by decide) (by
        rw [hA1, hEpSz] at hI1
        omega) fun x hx => by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        rw [hA1, hEpSz]
        omega]
      exact hCbE
    have hCqCpi : sCpi.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) =
        epClaimedQuote ep0.data + pay + dust := by
      have hO : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat =
          (dataPtr (S.slots.slotPtr 1)).toNat + EpochOff.claimedQuote.toNat :=
        u64_add_toNat_noWrap (by
          rw [hA1, hEpSz] at hI1
          omega)
      rw [hCpiRdU64 1 (by decide) (by decide) (by decide) (by
        rw [hA1, hEpSz] at hI1
        omega) fun x hx => by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        rw [hA1, hEpSz]
        omega]
      exact hCqE
    have hPendCpi : sCpi.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) =
        rewPendingClaims cfg0.data - pay - dust := by
      have hO : (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat =
          (dataPtr (S.slots.slotPtr 0)).toNat + RewOff.pendingClaims.toNat :=
        u64_add_toNat_noWrap (by
          rw [hA0, hCfgSz] at hI0
          omega)
      rw [hCpiRdU64 0 (by decide) (by decide) (by decide) (by
        rw [hA0, hCfgSz] at hI0
        omega) fun x hx => by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        rw [hA0, hCfgSz]
        omega]
      exact hPendE
    have hRollCpi : sCpi.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) =
        rewRolloverQuote cfg0.data + dust := by
      have hO : (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote).toNat =
          (dataPtr (S.slots.slotPtr 0)).toNat + RewOff.rolloverQuote.toNat :=
        u64_add_toNat_noWrap (by
          rw [hA0, hCfgSz] at hI0
          omega)
      rw [hCpiRdU64 0 (by decide) (by decide) (by decide) (by
        rw [hA0, hCfgSz] at hI0
        omega) fun x hx => by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        rw [hA0, hCfgSz]
        omega]
      exact hRollE
    obtain ⟨sPost, hLog, hPostMem⟩ :
        ∃ sPost,
          log64 EVT_CLAIM_QUOTE (epEpochId ep0.data) bidAmt pay
            (epClaimedQuote ep0.data + pay + dust) sCpi = .ok () sPost ∧
          sPost.mem = sCpi.mem :=
      ⟨_, (fwd_log64 EVT_CLAIM_QUOTE (epEpochId ep0.data) bidAmt pay
        (epClaimedQuote ep0.data + pay + dust) sCpi).run, rfl⟩
    have hPostRd64 (p : Ptr) : sPost.readU64 p = sCpi.readU64 p := by
      unfold SvmState.readU64 SvmState.readU32
      simp only [hPostMem]
    have hDispOk : Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
      rw [hPref]
      rw [hSplitDisp, hSplitCei]
      simp only [show pay > 0 from hPos, ↓reduceIte]
      rw [bind_ok hLdDec, bind_ok hLdBump, bind_ok hTcs]
      have hLdCqPost : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote sCpi =
          .ok (epClaimedQuote ep0.data + pay + dust) sCpi := by
        unfold loadU64 rawLoadU64
        rw [hCqCpi]
      rw [bind_ok hLdCqPost]
      exact hLog
    have hOk : rewardOk c pid (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
        [bidder] claimQuoteIx = true := rewardOk_iff_ok.mpr ⟨sPost, hDispOk⟩
    have hRunC : runReward c pid (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
        [bidder] claimQuoteIx =
        commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId) [bidder] sPost :=
      runReward_of_ok hDispOk
    have hHdr0Post : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 0) 88 := fun x hx => by
      rw [hPostMem]
      exact (hHdr0Eff x hx).trans (hCpiSlotEq 0 (by decide) (by decide) (by decide) x (by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        omega)).symm
    have hHdr1Post : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 1) 88 := fun x hx => by
      rw [hPostMem]
      exact (hHdr1Eff x hx).trans (hCpiSlotEq 1 (by decide) (by decide) (by decide) x (by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        omega)).symm
    have hOwn3Post : accOwner sPost (S.slots.slotPtr 3) = bid0.owner := by
      have hO3N : (ownerPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 40 := by
        change (S.slots.slotPtr 3 + 40).toNat = _
        exact u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
      have hEq : accOwner sPost (S.slots.slotPtr 3) = accOwner sEff (S.slots.slotPtr 3) :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx => by
          rw [hPostMem]
          exact hCpiSlotEq 3 (by decide) (by decide) (by decide) x (by
            unfold inSpan at hx
            have h32 : (32 : UInt64).toNat = 32 := rfl
            unfold inSlotFull inSpanNat
            omega)
      exact hEq.trans hOwn3Eff
    have hLen3Post : (sPost.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset)).toNat = bid0.data.size := by
      have hD3N : (S.slots.slotPtr 3 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 3).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      have hEq : sPost.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) =
          sEff.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) := by
        rw [hPostRd64]
        exact hCpiRdU64 3 (by decide) (by decide) (by decide) (by omega) fun x hx => by
          unfold inSpan at hx
          unfold inSlotFull inSpanNat
          omega
      rw [hEq]
      exact hLen3Eff
    have hCommon := hReadCommon sPost
      ((hPostRd64 _).trans hL2Cpi) ((hPostRd64 _).trans hL3Cpi)
      ((hPostRd64 _).trans hCbCpi) ((hPostRd64 _).trans hCqCpi)
      ((hPostRd64 _).trans hPendCpi) ((hPostRd64 _).trans hRollCpi)
      hHdr0Post hHdr1Post hOwn3Post hLen3Post
    have hHdr56 (j : Fin (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId).length)
        (hj : j.val = 5 ∨ j.val = 6) :
        AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr j.val) 88 := fun x hx => by
      rw [hPostMem]
      have hIJ := S.slots.slot_info (S.nonDup j)
      dsimp only at hIJ
      unfold inSpan at hx
      have hNotTbw : ¬ ConstructiveAuto.transferBalanceWrites (S.slots.slotPtr 5) (S.slots.slotPtr 6) x := by
        rintro (h5 | h6)
        · unfold inSpan at h5
          rcases hj with hJ5 | hJ6
          · rw [hJ5] at hx
            omega
          · exact slot_inSlotFull_disjoint S (i := j.val) (j := 5) j.isLt (by omega) (by omega) (x := x)
              (by
                unfold inSlotFull inSpanNat
                omega)
              (by
                unfold inSlotFull inSpanNat
                rw [hA5, hSrcR.2.1]
                omega)
        · unfold inSpan at h6
          rcases hj with hJ5 | hJ6
          · exact slot_inSlotFull_disjoint S (i := j.val) (j := 6) j.isLt (by omega) (by omega) (x := x)
              (by
                unfold inSlotFull inSpanNat
                omega)
              (by
                unfold inSlotFull inSpanNat
                rw [hA6, hDstR.2.1]
                omega)
          · rw [hJ6] at hx
            omega
      have hCpiE : sCpi.mem x = sEff.mem x := hMemCpi x (by
        rintro (hLt | hW)
        · omega
        · exact hNotTbw hW)
      have hEffP : sEff.mem x = S.slots.sPre.mem x := hMemEff x (by
        rintro (hLt | hW)
        · omega
        · obtain ⟨d, hd, _, hInD⟩ := claimCeiWrites_inDirty0123 S (by omega) hW
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          have hNe : j.val ≠ d.val := by
            rcases hd with h0 | h1 | h2 | h3
            · omega
            · omega
            · omega
            · omega
          exact slot_inSlotFull_disjoint S (i := j.val) (j := d.val) j.isLt d.isLt hNe (x := x)
            (by
              unfold inSlotFull inSpanNat
              omega) hInD)
      exact (hCpiE.trans hEffP).symm
    have hK5 : S.slots.key ⟨5, by omega⟩ = qVault := rfl
    have hK6 : S.slots.key ⟨6, by omega⟩ = dstTok := rfl
    obtain ⟨v', hVC, hVEq, hRb5⟩ :=
      slot_readback_of_header S (i := ⟨5, by omega⟩) (hK5.symm ▸ hWr5) (hA5.symm ▸ hSrcR.2.2.1)
        (hHdr56 ⟨5, by omega⟩ (Or.inl rfl))
    obtain ⟨dst', hDstC, hDstEq, hRb6⟩ :=
      slot_readback_of_header S (i := ⟨6, by omega⟩) (hK6.symm ▸ hWr6) (hA6.symm ▸ hDstR.2.2.1)
        (hHdr56 ⟨6, by omega⟩ (Or.inr rfl))
    rw [hK5] at hVC hVEq
    rw [hK6] at hDstC hDstEq
    have hPreV : splBalance sEff (S.slots.slotPtr 5) = v0.splAmount := by
      unfold splBalance
      have hEq : sEff.readU64 (dataPtr (S.slots.slotPtr 5) + 64) =
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 5) + 64) :=
        readU64_eq_of_memEqRange (by omega) fun x hx =>
          hMemEff x (by
            unfold inSpan at hx
            rintro (hLt | hW)
            · omega
            · obtain ⟨d, hd, _, hInD⟩ := claimCeiWrites_inDirty0123 S (by omega) hW
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              have hNe : (5 : Nat) ≠ d.val := by
                rcases hd with h0 | h1 | h2 | h3
                · omega
                · omega
                · omega
                · omega
              exact slot_inSlotFull_disjoint S (i := 5) (j := d.val) (by omega) d.isLt hNe (x := x)
                (by
                  unfold inSlotFull inSpanNat
                  rw [hA5, hSrcR.2.1]
                  omega) hInD)
      rw [hEq, (S.facts 5 (by omega)).readU64 64 (by
        rw [hA5, hSrcR.2.1]
        decide), hA5]
      rfl
    have hPreDst : splBalance sEff (S.slots.slotPtr 6) = dst0.splAmount := by
      unfold splBalance
      have hEq : sEff.readU64 (dataPtr (S.slots.slotPtr 6) + 64) =
          S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 6) + 64) :=
        readU64_eq_of_memEqRange (by omega) fun x hx =>
          hMemEff x (by
            unfold inSpan at hx
            rintro (hLt | hW)
            · omega
            · obtain ⟨d, hd, _, hInD⟩ := claimCeiWrites_inDirty0123 S (by omega) hW
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              have hNe : (6 : Nat) ≠ d.val := by
                rcases hd with h0 | h1 | h2 | h3
                · omega
                · omega
                · omega
                · omega
              exact slot_inSlotFull_disjoint S (i := 6) (j := d.val) (by omega) d.isLt hNe (x := x)
                (by
                  unfold inSlotFull inSpanNat
                  rw [hA6, hDstR.2.1]
                  omega) hInD)
      rw [hEq, (S.facts 6 (by omega)).readU64 64 (by
        rw [hA6, hDstR.2.1]
        decide), hA6]
      rfl
    have hVBal : v'.splAmount = v0.splAmount - pay := by
      rw [hVEq]
      change byteArrayReadU64 ((commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
          [bidder] sPost).acctOrEmpty (S.slots.key ⟨5, by omega⟩)).data (64 : UInt64).toNat = _
      rw [slot_readU64_of_readback hRb5 (off := 64) (by
        rw [hA5, hSrcR.2.1]
        decide)]
      change sPost.readU64 (dataPtr (S.slots.slotPtr 5) + 64) = _
      rw [hPostRd64]
      exact hDebitPost.trans (congrArg (· - pay) hPreV)
    have hDstBal : dst'.splAmount = dst0.splAmount + pay := by
      rw [hDstEq]
      change byteArrayReadU64 ((commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
          [bidder] sPost).acctOrEmpty (S.slots.key ⟨6, by omega⟩)).data (64 : UInt64).toNat = _
      rw [slot_readU64_of_readback hRb6 (off := 64) (by
        rw [hA6, hDstR.2.1]
        decide)]
      change sPost.readU64 (dataPtr (S.slots.slotPtr 6) + 64) = _
      rw [hPostRd64]
      exact hCreditPost.trans (congrArg (· + pay) hPreDst)
    have hDirty : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots [0, 1, 2, 3, 5, 6]) := fun x hx => by
      rw [hPostMem]
      have hNotTbw : ¬ ConstructiveAuto.transferBalanceWrites (S.slots.slotPtr 5) (S.slots.slotPtr 6) x := by
        rintro (h5 | h6)
        · unfold inSpan at h5
          exact hx (.inr ⟨⟨5, by omega⟩, by simp, S.nonDup ⟨5, by omega⟩, by
            dsimp only
            unfold inSlotFull inSpanNat
            rw [hA5, hSrcR.2.1]
            omega⟩)
        · unfold inSpan at h6
          exact hx (.inr ⟨⟨6, by omega⟩, by simp, S.nonDup ⟨6, by omega⟩, by
            dsimp only
            unfold inSlotFull inSpanNat
            rw [hA6, hDstR.2.1]
            omega⟩)
      have hNotCei : ¬ claimCeiWrites S x := fun hW => by
        obtain ⟨d, hd, hnd, hInD⟩ := claimCeiWrites_inDirty0123 S (by omega) hW
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        have hIn6 : d.val ∈ ([0, 1, 2, 3, 5, 6] : List Nat) := by
          rcases hd with h | h | h | h
          · simp [h]
          · simp [h]
          · simp [h]
          · simp [h]
        exact hx (.inr ⟨d, hIn6, hnd, hInD⟩)
      exact (hMemCpi x (by
        rintro (hLt | hW)
        · exact hx (.inl hLt)
        · exact hNotTbw hW)).trans
        (hMemEff x (by
          rintro (hLt | hW)
          · exact hx (.inl hLt)
          · exact hNotCei hW))
    have hFrame : ∀ k, k ≠ cfg → k ≠ ep → k ≠ rec → k ≠ bidder → k ≠ qVault → k ≠ dstTok →
        (commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
          [bidder] sPost).accts k = c.accts k := fun k h0 h1 h2 h3 h5 h6 =>
      accts_unchanged_of_memStackOr_dirty S hLive hDirty fun d hd _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun hEq => h0 hEq.symm
        · exact fun hEq => h1 hEq.symm
        · exact fun hEq => h2 hEq.symm
        · exact fun hEq => h3 hEq.symm
        · exact fun hEq => h5 hEq.symm
        · exact fun hEq => h6 hEq.symm
    dsimp only [ClaimQuotePostOk, claimPayU64, claimDustU64]
    rw [hRunC]
    exact ⟨hOk, hCommon.1, hCommon.2, fun _ => ⟨v', dst', hVC, hDstC, hVBal, hDstBal, hFrame⟩,
      fun h0 => absurd (show (0 : UInt64) < 0 from by
        have hP : (0 : UInt64) < pay := hPos
        dsimp only [pay, qPot, bidAmt, totBids, virtBids] at hP
        rw [h0] at hP
        exact hP) (by decide)⟩
  · obtain ⟨sPost, hLog, hPostMem⟩ :
        ∃ sPost,
          log64 EVT_CLAIM_QUOTE (epEpochId ep0.data) bidAmt pay
            (epClaimedQuote ep0.data + pay + dust) sEff = .ok () sPost ∧
          sPost.mem = sEff.mem :=
      ⟨_, (fwd_log64 EVT_CLAIM_QUOTE (epEpochId ep0.data) bidAmt pay
        (epClaimedQuote ep0.data + pay + dust) sEff).run, rfl⟩
    have hPostRd64 (p : Ptr) : sPost.readU64 p = sEff.readU64 p := by
      unfold SvmState.readU64 SvmState.readU32
      simp only [hPostMem]
    have hDispOk : Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
      rw [hPref]
      rw [hSplitDisp, hSplitCei]
      have hNotGt : ¬ (pay > 0) := hPos
      simp only [hNotGt, ↓reduceIte]
      have hLdCqPost : loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote sEff =
          .ok (epClaimedQuote ep0.data + pay + dust) sEff := by
        unfold loadU64 rawLoadU64
        rw [hCqE]
      rw [bind_ok hLdCqPost]
      exact hLog
    have hOk : rewardOk c pid (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
        [bidder] claimQuoteIx = true := rewardOk_iff_ok.mpr ⟨sPost, hDispOk⟩
    have hRunC : runReward c pid (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
        [bidder] claimQuoteIx =
        commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId) [bidder] sPost :=
      runReward_of_ok hDispOk
    have hCommon := hReadCommon sPost
      ((hPostRd64 _).trans hL2E) ((hPostRd64 _).trans hL3E)
      ((hPostRd64 _).trans hCbE) ((hPostRd64 _).trans hCqE)
      ((hPostRd64 _).trans hPendE) ((hPostRd64 _).trans hRollE)
      (fun x hx => hPostMem.symm ▸ hHdr0Eff x hx)
      (fun x hx => hPostMem.symm ▸ hHdr1Eff x hx)
      (by
        have hEq : accOwner sPost (S.slots.slotPtr 3) = accOwner sEff (S.slots.slotPtr 3) := by
          unfold accOwner readPubkey
          simp only [hPostRd64]
        exact hEq.trans hOwn3Eff)
      ((congrArg UInt64.toNat (hPostRd64 _)).trans hLen3Eff)
    have hDirty : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots [0, 1, 2, 3]) := fun x hx => by
      rw [hPostMem]
      exact hMemEff x (by
        rintro (hLt | hW)
        · exact hx (.inl hLt)
        · exact hx (.inr (claimCeiWrites_inDirty0123 S (by omega) hW)))
    have hFrame : ∀ k, k ≠ cfg → k ≠ ep → k ≠ rec → k ≠ bidder →
        (commitTx c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
          [bidder] sPost).accts k = c.accts k := fun k h0 h1 h2 h3 =>
      accts_unchanged_of_memStackOr_dirty S hLive hDirty fun d hd _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact fun hEq => h0 hEq.symm
        · exact fun hEq => h1 hEq.symm
        · exact fun hEq => h2 hEq.symm
        · exact fun hEq => h3 hEq.symm
    dsimp only [ClaimQuotePostOk, claimPayU64, claimDustU64]
    rw [hRunC]
    exact ⟨hOk, hCommon.1, hCommon.2, fun hGt => absurd hGt hPos, fun _ => hFrame⟩

end Percolator.Reward.Proofs
