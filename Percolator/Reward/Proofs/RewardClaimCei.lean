import Percolator.Reward.Proofs.RewardClaimLivenessPrep

/-!
# Percolator.Reward.Proofs.RewardClaimCei

Forward CEI execution theorem (`claim_cei_fwd`) for `handleClaimQuote`: executes the full
Checks-Effects-Interactions block (`zeroWords`, `MAGIC_CLOSED`, lamport refund + zeroing,
`claimedBids`, `if pay > 0`, `if totBids > 0 && newClaimedBids == totBids` with optional dust
sweep) on `S.slots.sPre`, yielding a unified post-CEI state `sEff` with:
- `sEff = { S.slots.sPre with mem := sEff.mem }`
- `MemStackOr S.slots.sPre sEff (claimCeiWrites S)`
- exact `sEff` reads for `rec.lamports = 0`, `bidder.lamports = bid0.lamports + rec0.lamports`,
  `ep.claimedBids`, `ep.claimedQuote`, `cfg.pendingClaims`, `cfg.rolloverQuote`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem if_bind_unit {α : Type} (P : Prop) [Decidable P]
    (a b : SolanaM Unit) (k : SolanaM α) (s : SvmState) :
    (if P then (a >>= fun _ => k) else (b >>= fun _ => k)) s =
      ((if P then a else b) >>= fun _ => k) s := by
  by_cases h : P
  · simp [h]
  · simp [h]

private theorem s_writeU64_eq_with_mem {s0 s : SvmState} {p v : UInt64}
    (h : s = { s0 with mem := s.mem }) :
    s.writeU64 p v = { s0 with mem := (s.writeU64 p v).mem } := by
  have h1 : s.writeU64 p v = { s with mem := (s.writeU64 p v).mem } := rfl
  rw [h1, h]

/-- Execute the full CEI block of `handleClaimQuote` from `S.slots.sPre` to `sEff`. -/
theorem claim_cei_fwd {c : Chain} {pid cfg ep rec bidder auth qVault dstTok qMint : Pubkey}
    {cfg0 ep0 rec0 bid0 : ChainAcct}
    (S : LocalTxSetup c (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId)
      [bidder] claimQuoteIx pid)
    (hA0 : S.slots.acct ⟨0, by simp [claimQuoteMetas]⟩ = cfg0)
    (hA1 : S.slots.acct ⟨1, by simp [claimQuoteMetas]⟩ = ep0)
    (hA2 : S.slots.acct ⟨2, by simp [claimQuoteMetas]⟩ = rec0)
    (hA3 : S.slots.acct ⟨3, by simp [claimQuoteMetas]⟩ = bid0)
    (hCfgSz : cfg0.data.size = RewOff.size.toNat)
    (hEpSz : ep0.data.size = EpochOff.size.toNat)
    (hRecSz : rec0.data.size = BidOff.size.toNat)
    {pay : UInt64}
    (hCbLe : (epClaimedBids ep0.data).toNat + (bidAmount rec0.data).toNat ≤ (epTotalBids ep0.data).toNat)
    (hCqLe : (epClaimedQuote ep0.data).toNat + pay.toNat ≤ (epQuotePaid ep0.data).toNat)
    (hPendGe : (epQuotePaid ep0.data).toNat - (epClaimedQuote ep0.data).toNat ≤
      (rewPendingClaims cfg0.data).toNat)
    (hRollOv : (rewRolloverQuote cfg0.data).toNat +
      (if 0 < epTotalBids ep0.data ∧ epClaimedBids ep0.data + bidAmount rec0.data = epTotalBids ep0.data then
        epQuotePaid ep0.data - (epClaimedQuote ep0.data + pay) else 0).toNat < 2 ^ 64)
    (hLamOv : bid0.lamports.toNat + rec0.lamports.toNat < 2 ^ 64) :
    let cData := dataPtr (S.slots.slotPtr 0)
    let eData := dataPtr (S.slots.slotPtr 1)
    let rData := dataPtr (S.slots.slotPtr 2)
    let totBids := epTotalBids ep0.data
    let bidAmt := bidAmount rec0.data
    let dust : UInt64 :=
      if 0 < totBids ∧ epClaimedBids ep0.data + bidAmt = totBids then
        epQuotePaid ep0.data - (epClaimedQuote ep0.data + pay)
      else 0
    ∃ sEff,
      (do
        CPI.zeroWords rData 0 (BidOff.size >>> 3)
        storeU32 rData BidOff.magic MAGIC_CLOSED
        let recLam ← AccountView.lamports (S.slots.slotPtr 2)
        let bidLam ← AccountView.lamports (S.slots.slotPtr 3)
        AccountView.setLamports (S.slots.slotPtr 3) (← checkedAdd64 bidLam recLam)
        AccountView.setLamports (S.slots.slotPtr 2) 0
        let newClaimedBids ← checkedAdd64 (← loadU64 eData EpochOff.claimedBids) bidAmt
        SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
        storeU64 eData EpochOff.claimedBids newClaimedBids
        if pay > 0 then
          let newClaimed ← checkedAdd64 (← loadU64 eData EpochOff.claimedQuote) pay
          let quotePaid ← loadU64 eData EpochOff.quotePaid
          SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
          storeU64 eData EpochOff.claimedQuote newClaimed
          let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) pay Err.arithmeticOverflow
          storeU64 cData RewOff.pendingClaims newPend
        if totBids > 0 && newClaimedBids == totBids then
          let curClaimedQ ← loadU64 eData EpochOff.claimedQuote
          let quotePaid ← loadU64 eData EpochOff.quotePaid
          let d ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
          if d > 0 then
            let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) d Err.arithmeticOverflow
            let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) d
            storeU64 cData RewOff.pendingClaims newPend
            storeU64 cData RewOff.rolloverQuote newRoll
            storeU64 eData EpochOff.claimedQuote quotePaid) S.slots.sPre = .ok () sEff ∧
      sEff = { S.slots.sPre with mem := sEff.mem } ∧
      MemStackOr S.slots.sPre sEff (claimCeiWrites S) ∧
      sEff.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 0 ∧
      sEff.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = bid0.lamports + rec0.lamports ∧
      sEff.readU64 (eData + EpochOff.claimedBids) = epClaimedBids ep0.data + bidAmt ∧
      sEff.readU64 (eData + EpochOff.claimedQuote) = epClaimedQuote ep0.data + pay + dust ∧
      sEff.readU64 (cData + RewOff.pendingClaims) = rewPendingClaims cfg0.data - pay - dust ∧
      sEff.readU64 (cData + RewOff.rolloverQuote) = rewRolloverQuote cfg0.data + dust ∧
      (∀ off : UInt64, off.toNat < 368 →
        sEff.mem (cData + off) = S.slots.sPre.mem (cData + off)) := by
  dsimp only
  have hLen9 : (claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId).length = 9 := rfl
  let cData := dataPtr (S.slots.slotPtr 0)
  let eData := dataPtr (S.slots.slotPtr 1)
  let rData := dataPtr (S.slots.slotPtr 2)
  let totBids := epTotalBids ep0.data
  let bidAmt := bidAmount rec0.data
  let cb0 := epClaimedBids ep0.data
  let cq0 := epClaimedQuote ep0.data
  let qp0 := epQuotePaid ep0.data
  let pend0 := rewPendingClaims cfg0.data
  let roll0 := rewRolloverQuote cfg0.data
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  dsimp only at hI0 hI1 hI2 hI3
  rw [hA0, hCfgSz] at hI0
  rw [hA1, hEpSz] at hI1
  rw [hA2, hRecSz] at hI2
  rw [hA3] at hI3
  have hRewSzV : RewOff.size.toNat = 408 := rfl
  have hEpSzV : EpochOff.size.toNat = 112 := rfl
  have hBidSzV : BidOff.size.toNat = 120 := rfl
  have hRollOff : RewOff.rolloverQuote.toNat = 368 := rfl
  have hPendOff : RewOff.pendingClaims.toNat = 376 := rfl
  have hQpOff : EpochOff.quotePaid.toNat = 72 := rfl
  have hCqOff : EpochOff.claimedQuote.toNat = 96 := rfl
  have hCbOff : EpochOff.claimedBids.toNat = 104 := rfl
  have hLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hD0 : cData.toNat = (S.slots.slotPtr 0).toNat + 88 := by
    change (S.slots.slotPtr 0 + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : eData.toNat = (S.slots.slotPtr 1).toNat + 88 := by
    change (S.slots.slotPtr 1 + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD2 : rData.toNat = (S.slots.slotPtr 2).toNat + 88 := by
    change (S.slots.slotPtr 2 + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hL3 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hOffC (off : UInt64) (hFit : off.toNat + 8 ≤ RewOff.size.toNat) :
      (cData + off).toNat = cData.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hOffE (off : UInt64) (hFit : off.toNat + 8 ≤ EpochOff.size.toNat) :
      (eData + off).toNat = eData.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have hInC (off : UInt64) (hFit : off.toNat + 8 ≤ RewOff.size.toNat) (x : Ptr)
      (hx : inSpan (cData + off) 8 x) : claimCeiWrites S x := by
    have hO := hOffC off hFit
    unfold inSpan at hx
    exact Or.inl ⟨⟨0, by omega⟩, by simp, S.nonDup ⟨0, by omega⟩, by
      dsimp only
      unfold inSpanNat
      rw [hA0, hCfgSz]
      change cData.toNat ≤ x.toNat ∧ x.toNat < cData.toNat + (RewOff.size.toNat + ABI.maxPermittedDataIncrease.toNat)
      omega⟩
  have hInE (off : UInt64) (hFit : off.toNat + 8 ≤ EpochOff.size.toNat) (x : Ptr)
      (hx : inSpan (eData + off) 8 x) : claimCeiWrites S x := by
    have hO := hOffE off hFit
    unfold inSpan at hx
    exact Or.inl ⟨⟨1, by omega⟩, by simp, S.nonDup ⟨1, by omega⟩, by
      dsimp only
      unfold inSpanNat
      rw [hA1, hEpSz]
      change eData.toNat ≤ x.toNat ∧ x.toNat < eData.toNat + (EpochOff.size.toNat + ABI.maxPermittedDataIncrease.toNat)
      omega⟩
  have hInR {x : Ptr} (hx : inSpanNat rData 120 x) : claimCeiWrites S x := by
    unfold inSpanNat at hx
    exact Or.inl ⟨⟨2, by omega⟩, by simp, S.nonDup ⟨2, by omega⟩, by
      dsimp only
      unfold inSpanNat
      rw [hA2, hRecSz]
      change rData.toNat ≤ x.toNat ∧ x.toNat < rData.toNat + (BidOff.size.toNat + ABI.maxPermittedDataIncrease.toNat)
      omega⟩
  have hDisjSlot {i j : Nat} (hi : i < 9) (hj : j < 9) (hne : i ≠ j) {p q w1 w2 : UInt64}
      (hw1 : 0 < w1.toNat) (hw2 : 0 < w2.toNat)
      (h1 : p.toNat + w1.toNat ≤ 2 ^ 64) (h2 : q.toNat + w2.toNat ≤ 2 ^ 64)
      (hIn1 : ∀ x, inSpan p w1 x → inSlotFull (S.slots.slotPtr i) (S.slots.acct ⟨i, by omega⟩).data.size x)
      (hIn2 : ∀ x, inSpan q w2 x → inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, by omega⟩).data.size x) :
      spansDisjoint p w1 q w2 := by
    unfold spansDisjoint
    exact Classical.byContradiction fun hNot => by
      have hLt1 : q.toNat < p.toNat + w1.toNat := Nat.lt_of_not_ge fun h => hNot (Or.inl h)
      have hLt2 : p.toNat < q.toNat + w2.toNat := Nat.lt_of_not_ge fun h => hNot (Or.inr h)
      have hpLt : p.toNat < 2 ^ 64 := p.toNat_lt
      have hqLt : q.toNat < 2 ^ 64 := q.toNat_lt
      have hmLt : max p.toNat q.toNat < 2 ^ 64 := Nat.max_lt.mpr ⟨hpLt, hqLt⟩
      have hM1 : inSpan p w1 (UInt64.ofNat (max p.toNat q.toNat)) := by
        unfold inSpan
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmLt]
        exact ⟨Nat.le_max_left _ _, Nat.max_lt.mpr ⟨by omega, hLt1⟩⟩
      have hM2 : inSpan q w2 (UInt64.ofNat (max p.toNat q.toNat)) := by
        unfold inSpan
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmLt]
        exact ⟨Nat.le_max_right _ _, Nat.max_lt.mpr ⟨hLt2, by omega⟩⟩
      exact slot_inSlotFull_disjoint S (i := i) (j := j) (by omega) (by omega) hne
        (hIn1 _ hM1) (hIn2 _ hM2)
  have hStepW64 {s : SvmState} {p v : UInt64} (hFit : p.toNat + 8 ≤ 2 ^ 64)
      (hM : MemStackOr S.slots.sPre s (claimCeiWrites S))
      (hW : ∀ x, inSpan p 8 x → claimCeiWrites S x) :
      MemStackOr S.slots.sPre (s.writeU64 p v) (claimCeiWrites S) := fun x hx => by
    have hNotIn : ¬ inSpan p 8 x := fun h => hx (.inr (hW x h))
    rw [mem_writeU64_outside_span _ _ _ _ hFit hNotIn]
    exact hM x hx
  -- Step 1: zeroWords + storeU32 MAGIC_CLOSED on rData
  have h0Val : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨m1, hZw, hZwOut⟩ := fwd_zeroWords_plain rData 15 0 (BidOff.size >>> 3) S.slots.sPre rfl (by omega)
  let s1 : SvmState := { S.slots.sPre with mem := m1 }
  let s2 : SvmState := s1.writeU32 (rData + BidOff.magic) MAGIC_CLOSED
  have hS2Out : ∀ x, ¬ inSpanNat rData 120 x → s2.mem x = S.slots.sPre.mem x := fun x hx => by
    have hZ0 : (rData + (0 : UInt64)) = rData := UInt64.add_zero rData
    have hM0 : rData + BidOff.magic = rData := UInt64.add_zero rData
    have hNot4 : ¬ inSpan rData 4 x := fun h4x => hx (by
      unfold inSpan at h4x
      unfold inSpanNat
      omega)
    change (s1.writeU32 (rData + BidOff.magic) MAGIC_CLOSED).mem x = S.slots.sPre.mem x
    rw [hM0, mem_writeU32_outside_span _ _ _ _ (by omega) hNot4]
    exact hZwOut x (by
      rw [hZ0]
      exact hx)
  have hMem2 : MemStackOr S.slots.sPre s2 (claimCeiWrites S) := fun x hx =>
    hS2Out x fun hIn => hx (.inr (hInR hIn))
  -- Step 2: read & update lamports of rec (slot 2) and bidder (slot 3)
  have hRecLam : s2.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = rec0.lamports := by
    have hEq : s2.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        hS2Out x (by
          unfold inSpan at hx
          unfold inSpanNat
          omega)
    rw [hEq, hI2.2.2.2.2.2.1]
  have hBidLam : s2.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = bid0.lamports := by
    have hEq : s2.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        hS2Out x fun hIn =>
          slot_inSlotFull_disjoint S (i := 3) (j := 2) (by omega) (by omega) (by decide : (3 : Nat) ≠ 2) (x := x)
            (by
              unfold inSpan at hx
              unfold inSlotFull inSpanNat
              omega)
            (by
              unfold inSpanNat at hIn
              unfold inSlotFull inSpanNat
              rw [hA2, hRecSz]
              omega)
    rw [hEq, hI3.2.2.2.2.2.1]
  have hAddLam : checkedAdd64 bid0.lamports rec0.lamports s2 = .ok (bid0.lamports + rec0.lamports) s2 := by
    unfold checkedAdd64
    have hGe : bid0.lamports + rec0.lamports ≥ bid0.lamports := UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap hLamOv]
      omega)
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
      decide_eq_true hGe, ↓reduceIte]
  let s3 : SvmState := s2.writeU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) (bid0.lamports + rec0.lamports)
  let s4 : SvmState := s3.writeU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) 0
  have hMem3 : MemStackOr S.slots.sPre s3 (claimCeiWrites S) :=
    hStepW64 (by omega) hMem2 (fun _ hx => Or.inr (Or.inr hx))
  have hMem4 : MemStackOr S.slots.sPre s4 (claimCeiWrites S) :=
    hStepW64 (by omega) hMem3 (fun _ hx => Or.inr (Or.inl hx))
  have hDisjL2L3 : spansDisjoint (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8
      (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 :=
    hDisjSlot (i := 2) (j := 3) (by decide) (by decide) (by decide : (2 : Nat) ≠ 3)
      (by omega) (by omega) (by omega) (by omega)
      (fun x hx => by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        omega)
      (fun x hx => by
        unfold inSpan at hx
        unfold inSlotFull inSpanNat
        omega)
  have hS4EqPre (j : Nat) (hj : j = 0 ∨ j = 1) (x : Ptr)
      (hx : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, by omega⟩).data.size x) :
      s4.mem x = S.slots.sPre.mem x := by
    have hNotL2 : ¬ inSpan (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8 x := fun h =>
      slot_inSlotFull_disjoint S (i := j) (j := 2) (by omega) (by omega) (by omega) hx (by
        unfold inSpan at h
        unfold inSlotFull inSpanNat
        omega)
    have hNotL3 : ¬ inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x := fun h =>
      slot_inSlotFull_disjoint S (i := j) (j := 3) (by omega) (by omega) (by omega) hx (by
        unfold inSpan at h
        unfold inSlotFull inSpanNat
        omega)
    have hNotR : ¬ inSpanNat rData 120 x := fun h =>
      slot_inSlotFull_disjoint S (i := j) (j := 2) (by omega) (by omega) (by omega) hx (by
        unfold inSpanNat at h
        unfold inSlotFull inSpanNat
        rw [hA2, hRecSz]
        omega)
    change ((s2.writeU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) _).writeU64
      (S.slots.slotPtr 2 + ABI.accLamportsOffset) 0).mem x = _
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) hNotL2,
      mem_writeU64_outside_span _ _ _ _ (by omega) hNotL3]
    exact hS2Out x hNotR
  have hS4ReadE {off : UInt64} (hFit : off.toNat + 8 ≤ EpochOff.size.toNat) :
      s4.readU64 (eData + off) = byteArrayReadU64 ep0.data off.toNat := by
    have hO := hOffE off hFit
    have hEq : s4.readU64 (eData + off) = S.slots.sPre.readU64 (eData + off) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        hS4EqPre 1 (Or.inr rfl) x (by
          unfold inSpan at hx
          unfold inSlotFull inSpanNat
          rw [hA1, hEpSz]
          omega)
    rw [hEq, (S.facts 1 (by omega)).readU64 off (by
      rw [hA1, hEpSz]
      exact hFit), hA1]
  have hS4ReadC {off : UInt64} (hFit : off.toNat + 8 ≤ RewOff.size.toNat) :
      s4.readU64 (cData + off) = byteArrayReadU64 cfg0.data off.toNat := by
    have hO := hOffC off hFit
    have hEq : s4.readU64 (cData + off) = S.slots.sPre.readU64 (cData + off) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        hS4EqPre 0 (Or.inl rfl) x (by
          unfold inSpan at hx
          unfold inSlotFull inSpanNat
          rw [hA0, hCfgSz]
          omega)
    rw [hEq, (S.facts 0 (by omega)).readU64 off (by
      rw [hA0, hCfgSz]
      exact hFit), hA0]
  -- Disjointness helpers between slots 0, 1, 2, 3
  have hDisj01 {o0 o1 : UInt64} (h0 : o0.toNat + 8 ≤ RewOff.size.toNat)
      (h1 : o1.toNat + 8 ≤ EpochOff.size.toNat) :
      spansDisjoint (cData + o0) 8 (eData + o1) 8 :=
    S.dataDisjoint (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
      (Nat.le_add_right_of_le (k := ABI.maxPermittedDataIncrease.toNat) (by
        rw [hA0, hCfgSz]
        exact h0))
      (Nat.le_add_right_of_le (k := ABI.maxPermittedDataIncrease.toNat) (by
        rw [hA1, hEpSz]
        exact h1))
  have hDisjC {o1 o2 : UInt64} (h1 : o1.toNat + 8 ≤ RewOff.size.toNat)
      (h2 : o2.toNat + 8 ≤ RewOff.size.toNat) (hSep : o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) :
      spansDisjoint (cData + o1) 8 (cData + o2) 8 := by
    have hO1 := hOffC o1 h1
    have hO2 := hOffC o2 h2
    unfold spansDisjoint
    omega
  have hDisjE {o1 o2 : UInt64} (h1 : o1.toNat + 8 ≤ EpochOff.size.toNat)
      (h2 : o2.toNat + 8 ≤ EpochOff.size.toNat) (hSep : o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) :
      spansDisjoint (eData + o1) 8 (eData + o2) 8 := by
    have hO1 := hOffE o1 h1
    have hO2 := hOffE o2 h2
    unfold spansDisjoint
    omega
  have hDisj01_L {j : Nat} (hj : j = 0 ∨ j = 1) {k : Nat} (hk : k = 2 ∨ k = 3) {p : Ptr}
      (hFit : p.toNat + 8 ≤ 2 ^ 64)
      (hInJ : ∀ x, inSpan p 8 x → inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, by omega⟩).data.size x) :
      spansDisjoint p 8 (S.slots.slotPtr k + ABI.accLamportsOffset) 8 :=
    hDisjSlot (i := j) (j := k) (by omega) (by omega) (by omega) (by omega) (by omega) hFit (by
      rcases hk with rfl | rfl
      · omega
      · omega) hInJ (fun x hx => by
      rcases hk with rfl | rfl
      · unfold inSpan at hx
        unfold inSlotFull inSpanNat
        omega
      · unfold inSpan at hx
        unfold inSlotFull inSpanNat
        omega)
  have hDisjE_L {k : Nat} (hk : k = 2 ∨ k = 3) {off : UInt64} (hFit : off.toNat + 8 ≤ EpochOff.size.toNat) :
      spansDisjoint (eData + off) 8 (S.slots.slotPtr k + ABI.accLamportsOffset) 8 := by
    have hO := hOffE off hFit
    exact hDisj01_L (Or.inr rfl) hk (by omega) fun x hx => by
      unfold inSpan at hx
      unfold inSlotFull inSpanNat
      rw [hA1, hEpSz]
      omega
  have hDisjC_L {k : Nat} (hk : k = 2 ∨ k = 3) {off : UInt64} (hFit : off.toNat + 8 ≤ RewOff.size.toNat) :
      spansDisjoint (cData + off) 8 (S.slots.slotPtr k + ABI.accLamportsOffset) 8 := by
    have hO := hOffC off hFit
    exact hDisj01_L (Or.inl rfl) hk (by omega) fun x hx => by
      unfold inSpan at hx
      unfold inSlotFull inSpanNat
      rw [hA0, hCfgSz]
      omega
  -- Step 3: update claimedBids
  have hCbSumLt : cb0.toNat + bidAmt.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hCbLe totBids.toNat_lt
  have hAddCb : checkedAdd64 cb0 bidAmt s4 = .ok (cb0 + bidAmt) s4 := by
    unfold checkedAdd64
    have hGe : cb0 + bidAmt ≥ cb0 := UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap hCbSumLt]
      omega)
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
      decide_eq_true hGe, ↓reduceIte]
  have hCbLeU : cb0 + bidAmt ≤ totBids := UInt64.le_iff_toNat_le.mpr (by
    rw [u64_add_toNat_noWrap hCbSumLt]
    exact hCbLe)
  let s5 : SvmState := s4.writeU64 (eData + EpochOff.claimedBids) (cb0 + bidAmt)
  have hOCb := hOffE EpochOff.claimedBids (by decide)
  have hOCq := hOffE EpochOff.claimedQuote (by decide)
  have hOQp := hOffE EpochOff.quotePaid (by decide)
  have hOPend := hOffC RewOff.pendingClaims (by decide)
  have hORoll := hOffC RewOff.rolloverQuote (by decide)
  have hMem5 : MemStackOr S.slots.sPre s5 (claimCeiWrites S) :=
    hStepW64 (by omega) hMem4 (hInE EpochOff.claimedBids (by decide))
  have hS5L2 : s5.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 0 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE_L (Or.inl rfl) (by decide))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hS5L3 : s5.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = bid0.lamports + rec0.lamports := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE_L (Or.inr rfl) (by decide)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjL2L3]
    exact SvmState.readU64_writeU64_same _ _ _
  have hS5Cb : s5.readU64 (eData + EpochOff.claimedBids) = cb0 + bidAmt :=
    SvmState.readU64_writeU64_same _ _ _
  have hS5Cq : s5.readU64 (eData + EpochOff.claimedQuote) = cq0 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE (by decide) (by decide) (by decide))]
    exact hS4ReadE (by decide)
  have hS5Qp : s5.readU64 (eData + EpochOff.quotePaid) = qp0 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE (by decide) (by decide) (by decide))]
    exact hS4ReadE (by decide)
  have hS5Pend : s5.readU64 (cData + RewOff.pendingClaims) = pend0 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (spansDisjoint_symm (hDisj01 (by decide) (by decide)))]
    exact hS4ReadC (by decide)
  have hS5Roll : s5.readU64 (cData + RewOff.rolloverQuote) = roll0 := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
      (spansDisjoint_symm (hDisj01 (by decide) (by decide)))]
    exact hS4ReadC (by decide)
  have hNotInCLo (off co : UInt64) (hLo : off.toNat < 368)
      (hCo : 368 ≤ co.toNat ∧ co.toNat + 8 ≤ RewOff.size.toNat) :
      ¬ inSpan (cData + co) 8 (cData + off) := by
    have hO1 := hOffC off (by omega)
    have hO2 := hOffC co hCo.2
    unfold inSpan
    omega
  have hNotInELo (off eo : UInt64) (hLo : off.toNat < 368)
      (hEo : eo.toNat + 8 ≤ EpochOff.size.toNat) :
      ¬ inSpan (eData + eo) 8 (cData + off) := by
    have hO1 := hOffC off (by omega)
    have hO2 := hOffE eo hEo
    intro hIn
    exact slot_inSlotFull_disjoint S (i := 0) (j := 1) (by omega) (by omega) (by decide : (0 : Nat) ≠ 1)
      (x := cData + off)
      (by
        unfold inSlotFull inSpanNat
        rw [hA0, hCfgSz]
        omega)
      (by
        unfold inSpan at hIn
        unfold inSlotFull inSpanNat
        rw [hA1, hEpSz]
        omega)
  have hS5CfgLo (off : UInt64) (hLo : off.toNat < 368) :
      s5.mem (cData + off) = S.slots.sPre.mem (cData + off) := by
    have hO1 := hOffC off (by omega)
    have hO2 := hOffE EpochOff.claimedBids (by decide)
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNotInELo off EpochOff.claimedBids hLo (by decide))]
    exact hS4EqPre 0 (Or.inl rfl) (cData + off) (by
      unfold inSlotFull inSpanNat
      rw [hA0, hCfgSz]
      omega)
  -- Step 4: `if pay > 0 then ...`
  have hPayBlock :
      ∃ s6,
        (if pay > 0 then do
          let newClaimed ← checkedAdd64 (← loadU64 eData EpochOff.claimedQuote) pay
          let quotePaid ← loadU64 eData EpochOff.quotePaid
          SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
          storeU64 eData EpochOff.claimedQuote newClaimed
          let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) pay Err.arithmeticOverflow
          storeU64 cData RewOff.pendingClaims newPend
        else pure ()) s5 = .ok () s6 ∧
        s6 = { S.slots.sPre with mem := s6.mem } ∧
        MemStackOr S.slots.sPre s6 (claimCeiWrites S) ∧
        s6.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 0 ∧
        s6.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = bid0.lamports + rec0.lamports ∧
        s6.readU64 (eData + EpochOff.claimedBids) = cb0 + bidAmt ∧
        s6.readU64 (eData + EpochOff.claimedQuote) = cq0 + pay ∧
        s6.readU64 (eData + EpochOff.quotePaid) = qp0 ∧
        s6.readU64 (cData + RewOff.pendingClaims) = pend0 - pay ∧
        s6.readU64 (cData + RewOff.rolloverQuote) = roll0 ∧
        (∀ off : UInt64, off.toNat < 368 →
          s6.mem (cData + off) = S.slots.sPre.mem (cData + off)) := by
    by_cases hP : pay > 0
    · have hCqSumLt : cq0.toNat + pay.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hCqLe qp0.toNat_lt
      have hAddCq : checkedAdd64 cq0 pay s5 = .ok (cq0 + pay) s5 := by
        unfold checkedAdd64
        have hGe : cq0 + pay ≥ cq0 := UInt64.le_iff_toNat_le.mpr (by
          rw [u64_add_toNat_noWrap hCqSumLt]
          omega)
        simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
          decide_eq_true hGe, ↓reduceIte]
      have hCqLeU : cq0 + pay ≤ qp0 := UInt64.le_iff_toNat_le.mpr (by
        rw [u64_add_toNat_noWrap hCqSumLt]
        exact hCqLe)
      let s5a := s5.writeU64 (eData + EpochOff.claimedQuote) (cq0 + pay)
      have hS5aPend : s5a.readU64 (cData + RewOff.pendingClaims) = pend0 := by
        rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (spansDisjoint_symm (hDisj01 (by decide) (by decide)))]
        exact hS5Pend
      have hPayLePend : pay ≤ pend0 := UInt64.le_iff_toNat_le.mpr (by
        dsimp only [pend0, qp0, cq0] at hCqLe hPendGe ⊢
        omega)
      have hSubPend : checkedSub64 pend0 pay Err.arithmeticOverflow s5a = .ok (pend0 - pay) s5a := by
        unfold checkedSub64
        simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
          decide_eq_true hPayLePend, ↓reduceIte]
      let s6 := s5a.writeU64 (cData + RewOff.pendingClaims) (pend0 - pay)
      have hMem5a : MemStackOr S.slots.sPre s5a (claimCeiWrites S) :=
        hStepW64 (by omega) hMem5 (hInE EpochOff.claimedQuote (by decide))
      have hMem6 : MemStackOr S.slots.sPre s6 (claimCeiWrites S) :=
        hStepW64 (by omega) hMem5a (hInC RewOff.pendingClaims (by decide))
      refine ⟨s6, ?_, rfl, hMem6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hP, ↓reduceIte]
        have hLdCq : loadU64 eData EpochOff.claimedQuote s5 = .ok cq0 s5 := by
          unfold loadU64 rawLoadU64
          rw [hS5Cq]
        have hLdQp : loadU64 eData EpochOff.quotePaid s5 = .ok qp0 s5 := by
          unfold loadU64 rawLoadU64
          rw [hS5Qp]
        have hLdP : loadU64 cData RewOff.pendingClaims s5a = .ok pend0 s5a := by
          unfold loadU64 rawLoadU64
          rw [hS5aPend]
        rw [bind_ok hLdCq, bind_ok hAddCq, bind_ok hLdQp,
          bind_ok (require_succeeds _ _ _ (decide_eq_true hCqLeU)),
          bind_ok (show storeU64 eData EpochOff.claimedQuote (cq0 + pay) s5 = .ok () s5a from rfl),
          bind_ok hLdP, bind_ok hSubPend]
        rfl
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjC_L (Or.inl rfl) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE_L (Or.inl rfl) (by decide))]
        exact hS5L2
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjC_L (Or.inr rfl) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE_L (Or.inr rfl) (by decide))]
        exact hS5L3
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj01 (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE (by decide) (by decide) (by decide))]
        exact hS5Cb
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj01 (by decide) (by decide))]
        exact SvmState.readU64_writeU64_same _ _ _
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj01 (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE (by decide) (by decide) (by decide))]
        exact hS5Qp
      · exact SvmState.readU64_writeU64_same _ _ _
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjC (by decide) (by decide) (by decide)),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
            (spansDisjoint_symm (hDisj01 (by decide) (by decide)))]
        exact hS5Roll
      · intro off hLo
        have hOp := hOffC RewOff.pendingClaims (by decide)
        have hOc := hOffE EpochOff.claimedQuote (by decide)
        rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNotInCLo off RewOff.pendingClaims hLo (by decide)),
          mem_writeU64_outside_span _ _ _ _ (by omega) (hNotInELo off EpochOff.claimedQuote hLo (by decide))]
        exact hS5CfgLo off hLo
    · have hPay0 : pay = 0 := by
        apply UInt64.toNat_inj.mp
        have hN : ¬ (0 : UInt64).toNat < pay.toNat := fun h => hP (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [UInt64.toNat_zero] at hN ⊢
        omega
      refine ⟨s5, ?_, rfl, hMem5, hS5L2, hS5L3, hS5Cb, ?_, hS5Qp, ?_, hS5Roll, hS5CfgLo⟩
      · simp only [hP, ↓reduceIte]
        rfl
      · rw [hPay0, UInt64.add_zero]
        exact hS5Cq
      · rw [hPay0, UInt64.sub_zero]
        exact hS5Pend
  obtain ⟨s6, hRun6, hEq6, hMem6, hS6L2, hS6L3, hS6Cb, hS6Cq, hS6Qp, hS6Pend, hS6Roll, hS6CfgLo⟩ := hPayBlock
  -- Step 5: final-claim dust sweep
  let dust : UInt64 :=
    if 0 < totBids ∧ cb0 + bidAmt = totBids then qp0 - (cq0 + pay) else 0
  have hDustBlock :
      ∃ sEff,
        (if totBids > 0 && (cb0 + bidAmt) == totBids then do
          let curClaimedQ ← loadU64 eData EpochOff.claimedQuote
          let quotePaid ← loadU64 eData EpochOff.quotePaid
          let d ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
          if d > 0 then
            let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) d Err.arithmeticOverflow
            let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) d
            storeU64 cData RewOff.pendingClaims newPend
            storeU64 cData RewOff.rolloverQuote newRoll
            storeU64 eData EpochOff.claimedQuote quotePaid
        else pure ()) s6 = .ok () sEff ∧
        sEff = { S.slots.sPre with mem := sEff.mem } ∧
        MemStackOr S.slots.sPre sEff (claimCeiWrites S) ∧
        sEff.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = 0 ∧
        sEff.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = bid0.lamports + rec0.lamports ∧
        sEff.readU64 (eData + EpochOff.claimedBids) = cb0 + bidAmt ∧
        sEff.readU64 (eData + EpochOff.claimedQuote) = cq0 + pay + dust ∧
        sEff.readU64 (cData + RewOff.pendingClaims) = pend0 - pay - dust ∧
        sEff.readU64 (cData + RewOff.rolloverQuote) = roll0 + dust ∧
        (∀ off : UInt64, off.toNat < 368 →
          sEff.mem (cData + off) = S.slots.sPre.mem (cData + off)) := by
    by_cases hFin : 0 < totBids ∧ cb0 + bidAmt = totBids
    · have hCond : (decide (totBids > 0) && ((cb0 + bidAmt) == totBids)) = true := by
        simp [hFin.1, hFin.2]
      have hDustEq : dust = qp0 - (cq0 + pay) := by
        dsimp only [dust]
        simp [hFin]
      have hCqSumLt : cq0.toNat + pay.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hCqLe qp0.toNat_lt
      have hCqLeU : cq0 + pay ≤ qp0 := UInt64.le_iff_toNat_le.mpr (by
        rw [u64_add_toNat_noWrap hCqSumLt]
        exact hCqLe)
      have hSubD : checkedSub64 qp0 (cq0 + pay) Err.arithmeticOverflow s6 = .ok dust s6 := by
        unfold checkedSub64
        rw [hDustEq]
        simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
          decide_eq_true hCqLeU, ↓reduceIte]
      have hLdCq : loadU64 eData EpochOff.claimedQuote s6 = .ok (cq0 + pay) s6 := by
        unfold loadU64 rawLoadU64
        rw [hS6Cq]
      have hLdQp : loadU64 eData EpochOff.quotePaid s6 = .ok qp0 s6 := by
        unfold loadU64 rawLoadU64
        rw [hS6Qp]
      by_cases hDPos : dust > 0
      · have hDustN : dust.toNat = qp0.toNat - (cq0.toNat + pay.toNat) := by
          rw [hDustEq, UInt64.toNat_sub_of_le _ _ hCqLeU, u64_add_toNat_noWrap hCqSumLt]
        have hPayLePend : pay ≤ pend0 := UInt64.le_iff_toNat_le.mpr (by
          dsimp only [pend0, qp0, cq0] at hCqLe hPendGe ⊢
          omega)
        have hPendSubN : (pend0 - pay).toNat = pend0.toNat - pay.toNat :=
          UInt64.toNat_sub_of_le _ _ hPayLePend
        have hDustLePend : dust ≤ pend0 - pay := UInt64.le_iff_toNat_le.mpr (by
          rw [hPendSubN, hDustN]
          dsimp only [pend0, qp0, cq0] at hCqLe hPendGe ⊢
          omega)
        have hSubP : checkedSub64 (pend0 - pay) dust Err.arithmeticOverflow s6 = .ok (pend0 - pay - dust) s6 := by
          unfold checkedSub64
          simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
            decide_eq_true hDustLePend, ↓reduceIte]
        have hAddR : checkedAdd64 roll0 dust s6 = .ok (roll0 + dust) s6 := by
          unfold checkedAdd64
          have hGe : roll0 + dust ≥ roll0 := UInt64.le_iff_toNat_le.mpr (by
            have hRo : roll0.toNat + dust.toNat < 2 ^ 64 := hRollOv
            rw [u64_add_toNat_noWrap hRo]
            omega)
          simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
            decide_eq_true hGe, ↓reduceIte]
        let s7a := s6.writeU64 (cData + RewOff.pendingClaims) (pend0 - pay - dust)
        let s7b := s7a.writeU64 (cData + RewOff.rolloverQuote) (roll0 + dust)
        let sEff := s7b.writeU64 (eData + EpochOff.claimedQuote) qp0
        have hMem7a : MemStackOr S.slots.sPre s7a (claimCeiWrites S) :=
          hStepW64 (by omega) hMem6 (hInC RewOff.pendingClaims (by decide))
        have hMem7b : MemStackOr S.slots.sPre s7b (claimCeiWrites S) :=
          hStepW64 (by omega) hMem7a (hInC RewOff.rolloverQuote (by decide))
        have hMemEff : MemStackOr S.slots.sPre sEff (claimCeiWrites S) :=
          hStepW64 (by omega) hMem7b (hInE EpochOff.claimedQuote (by decide))
        have hEqEff : sEff = { S.slots.sPre with mem := sEff.mem } :=
          s_writeU64_eq_with_mem (s_writeU64_eq_with_mem (s_writeU64_eq_with_mem hEq6))
        have hQpSum : cq0 + pay + dust = qp0 := by
          apply UInt64.toNat_inj.mp
          have hCqPayLt : (cq0 + pay).toNat + dust.toNat < 2 ^ 64 := by
            rw [u64_add_toNat_noWrap hCqSumLt, hDustN]
            have hQpLt := qp0.toNat_lt
            omega
          rw [u64_add_toNat_noWrap hCqPayLt, u64_add_toNat_noWrap hCqSumLt, hDustN]
          dsimp only [qp0, cq0] at hCqLe ⊢
          omega
        refine ⟨sEff, ?_, hEqEff, hMemEff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hCond, ↓reduceIte]
          rw [bind_ok hLdCq, bind_ok hLdQp, bind_ok hSubD]
          simp only [hDPos, ↓reduceIte]
          have hLdP : loadU64 cData RewOff.pendingClaims s6 = .ok (pend0 - pay) s6 := by
            unfold loadU64 rawLoadU64
            rw [hS6Pend]
          have hLdR : loadU64 cData RewOff.rolloverQuote s6 = .ok roll0 s6 := by
            unfold loadU64 rawLoadU64
            rw [hS6Roll]
          rw [bind_ok hLdP, bind_ok hSubP, bind_ok hLdR, bind_ok hAddR]
          rfl
        · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE_L (Or.inl rfl) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjC_L (Or.inl rfl) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjC_L (Or.inl rfl) (by decide))]
          exact hS6L2
        · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE_L (Or.inr rfl) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjC_L (Or.inr rfl) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjC_L (Or.inr rfl) (by decide))]
          exact hS6L3
        · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjE (by decide) (by decide) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj01 (by decide) (by decide)),
            readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj01 (by decide) (by decide))]
          exact hS6Cb
        · rw [hQpSum]
          exact SvmState.readU64_writeU64_same _ _ _
        · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
              (spansDisjoint_symm (hDisj01 (by decide) (by decide))),
            readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisjC (by decide) (by decide) (by decide))]
          exact SvmState.readU64_writeU64_same _ _ _
        · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
            (spansDisjoint_symm (hDisj01 (by decide) (by decide)))]
          exact SvmState.readU64_writeU64_same _ _ _
        · intro off hLo
          have hOc := hOffE EpochOff.claimedQuote (by decide)
          have hOr := hOffC RewOff.rolloverQuote (by decide)
          have hOp := hOffC RewOff.pendingClaims (by decide)
          rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNotInELo off EpochOff.claimedQuote hLo (by decide)),
            mem_writeU64_outside_span _ _ _ _ (by omega) (hNotInCLo off RewOff.rolloverQuote hLo (by decide)),
            mem_writeU64_outside_span _ _ _ _ (by omega) (hNotInCLo off RewOff.pendingClaims hLo (by decide))]
          exact hS6CfgLo off hLo
      · have hDust0 : dust = 0 := by
          apply UInt64.toNat_inj.mp
          have hN : ¬ (0 : UInt64).toNat < dust.toNat := fun h => hDPos (UInt64.lt_iff_toNat_lt.mpr h)
          simp only [UInt64.toNat_zero] at hN ⊢
          omega
        refine ⟨s6, ?_, hEq6, hMem6, hS6L2, hS6L3, hS6Cb, ?_, ?_, ?_, hS6CfgLo⟩
        · simp only [hCond, ↓reduceIte]
          rw [bind_ok hLdCq, bind_ok hLdQp, bind_ok hSubD]
          simp only [hDPos, ↓reduceIte]
          rfl
        · rw [hDust0, UInt64.add_zero]
          exact hS6Cq
        · rw [hDust0, UInt64.sub_zero]
          exact hS6Pend
        · rw [hDust0, UInt64.add_zero]
          exact hS6Roll
    · have hCondF : (decide (totBids > 0) && ((cb0 + bidAmt) == totBids)) = false := by
        apply Bool.eq_false_iff.mpr
        intro hT
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hT
        exact hFin hT
      have hDust0 : dust = 0 := by
        dsimp only [dust]
        simp [hFin]
      refine ⟨s6, ?_, hEq6, hMem6, hS6L2, hS6L3, hS6Cb, ?_, ?_, ?_, hS6CfgLo⟩
      · simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
        rfl
      · rw [hDust0, UInt64.add_zero]
        exact hS6Cq
      · rw [hDust0, UInt64.sub_zero]
        exact hS6Pend
      · rw [hDust0, UInt64.add_zero]
        exact hS6Roll
  obtain ⟨sEff, hRunEff, hEqEff, hMemEff, hL2E, hL3E, hCbE, hCqE, hPendE, hRollE, hCfgLoE⟩ := hDustBlock
  refine ⟨sEff, ?_, hEqEff, hMemEff, hL2E, hL3E, hCbE, hCqE, hPendE, hRollE, hCfgLoE⟩
  have hLdLam2 : AccountView.lamports (S.slots.slotPtr 2) s2 = .ok rec0.lamports s2 := by
    unfold AccountView.lamports rawLoadU64
    rw [hRecLam]
  have hLdLam3 : AccountView.lamports (S.slots.slotPtr 3) s2 = .ok bid0.lamports s2 := by
    unfold AccountView.lamports rawLoadU64
    rw [hBidLam]
  have hLdCb : loadU64 eData EpochOff.claimedBids s4 = .ok cb0 s4 := by
    unfold loadU64 rawLoadU64
    rw [hS4ReadE (by decide)]
  rw [bind_ok hZw,
    bind_ok (show storeU32 rData BidOff.magic MAGIC_CLOSED s1 = .ok () s2 from rfl),
    bind_ok hLdLam2, bind_ok hLdLam3, bind_ok hAddLam,
    bind_ok (show AccountView.setLamports (S.slots.slotPtr 3) (bid0.lamports + rec0.lamports) s2 = .ok () s3 from rfl),
    bind_ok (show AccountView.setLamports (S.slots.slotPtr 2) 0 s3 = .ok () s4 from rfl),
    bind_ok hLdCb, bind_ok hAddCb,
    bind_ok (require_succeeds _ _ _ (decide_eq_true hCbLeU)),
    bind_ok (show storeU64 eData EpochOff.claimedBids (cb0 + bidAmt) s4 = .ok () s5 from rfl)]
  have hJoin :
      (if pay > 0 then
        (do
          let newClaimed ← checkedAdd64 (← loadU64 eData EpochOff.claimedQuote) pay
          let quotePaid ← loadU64 eData EpochOff.quotePaid
          SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
          storeU64 eData EpochOff.claimedQuote newClaimed
          let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) pay Err.arithmeticOverflow
          storeU64 cData RewOff.pendingClaims newPend) >>= fun _ =>
        (if totBids > 0 && (cb0 + bidAmt) == totBids then do
          let curClaimedQ ← loadU64 eData EpochOff.claimedQuote
          let quotePaid ← loadU64 eData EpochOff.quotePaid
          let d ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
          if d > 0 then
            let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) d Err.arithmeticOverflow
            let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) d
            storeU64 cData RewOff.pendingClaims newPend
            storeU64 cData RewOff.rolloverQuote newRoll
            storeU64 eData EpochOff.claimedQuote quotePaid
        else pure ())
      else
        pure () >>= fun _ =>
        (if totBids > 0 && (cb0 + bidAmt) == totBids then do
          let curClaimedQ ← loadU64 eData EpochOff.claimedQuote
          let quotePaid ← loadU64 eData EpochOff.quotePaid
          let d ← checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
          if d > 0 then
            let newPend ← checkedSub64 (← loadU64 cData RewOff.pendingClaims) d Err.arithmeticOverflow
            let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) d
            storeU64 cData RewOff.pendingClaims newPend
            storeU64 cData RewOff.rolloverQuote newRoll
            storeU64 eData EpochOff.claimedQuote quotePaid
        else pure ())) s5 = .ok () sEff := by
    rw [if_bind_unit, bind_ok hRun6]
    exact hRunEff
  have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      ((m >>= f) >>= g) = (m >>= fun x => f x >>= g) := by
    intro α β γ m f g
    funext s
    cases hm : m s
    · simp [Bind.bind, SolanaM.bind, hm]
    · simp [Bind.bind, SolanaM.bind, hm]
  by_cases hP : pay > 0
  · simp only [hP, ↓reduceIte] at hJoin ⊢
    simp only [hAssoc] at hJoin
    exact hJoin
  · simp only [hP, ↓reduceIte] at hJoin ⊢
    exact hJoin

end Percolator.Reward.Proofs
