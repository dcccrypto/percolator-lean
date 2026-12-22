import Percolator.Reward.Audit.RewardLiveness
import Percolator.Reward.Proofs.RewardClaim

/-!
# Percolator.Reward.Proofs.RewardLedgerClaimPre

Ledger step extractor for Op 4 (`ClaimQuote`) directly over REAL compiled
`Percolator.RewardModule.dispatch`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem bind_ok_rw {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s₁ : SvmState} {a : α}
    (hm : m s = .ok a s₁) : (m >>= f) s = f a s₁ := by
  show (match m s with | .ok x st => f x st | .err e st => .err e st) = f a s₁
  rw [hm]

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

/-- Abstract-continuation frame for the `if pay > 0` bookkeeping block in `handleClaimQuote`. -/
private theorem claim_pay_book_frame {s sPost : SvmState} {cfgData epData : Ptr} {pay : UInt64}
    {W : Ptr → Prop} {k : Unit → SolanaM Unit}
    (hC376 : (cfgData + RewOff.pendingClaims).toNat + 8 ≤ 2 ^ 64)
    (hE96 : (epData + EpochOff.claimedQuote).toNat + 8 ≤ 2 ^ 64)
    (hWC : ∀ x, inSpan (cfgData + RewOff.pendingClaims) 8 x → W x)
    (hWE : ∀ x, inSpan (epData + EpochOff.claimedQuote) 8 x → W x)
    (h : (if pay > 0 then do
        let __do_lift ← loadU64 epData EpochOff.claimedQuote
        let newClaimed ← LeanSVM.checkedAdd64 __do_lift pay
        let quotePaid ← loadU64 epData EpochOff.quotePaid
        SolanaM.require (decide (newClaimed ≤ quotePaid)) Err.arithmeticOverflow
        storeU64 epData EpochOff.claimedQuote newClaimed
        let __do_lift ← loadU64 cfgData RewOff.pendingClaims
        let newPend ← LeanSVM.checkedSub64 __do_lift pay
        let __r ← storeU64 cfgData RewOff.pendingClaims newPend
        k __r
      else k ()) s = .ok () sPost) :
    ∃ s', s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ MemStackOr s s' W ∧
      k () s' = .ok () sPost := by
  split at h
  · rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩
    cases h1
    rcases (bind_ok_iff ..).mp h with ⟨newCl, _, hAdd, h⟩
    obtain ⟨_, _, _, hS⟩ := (checkedAdd64_ok_iff ..).mp hAdd
    rw [hS] at h
    rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩
    cases h1
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hReq, h⟩
    obtain ⟨_, hS⟩ := (require_ok_iff ..).mp hReq
    rw [hS] at h
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hW1, h⟩
    cases hW1
    rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩
    cases h1
    rcases (bind_ok_iff ..).mp h with ⟨newPd, _, hSub, h⟩
    obtain ⟨_, _, _, hS⟩ := (checkedSub64_ok_iff ..).mp hSub
    rw [hS] at h
    rcases (bind_ok_iff ..).mp h with ⟨_, s', hW2, h⟩
    have hEq : s' = (s.writeU64 (epData + EpochOff.claimedQuote) newCl).writeU64
        (cfgData + RewOff.pendingClaims) newPd := by
      cases hW2
      rfl
    refine ⟨s', hEq ▸ rfl, hEq ▸ rfl, hEq ▸ rfl, fun x hx => ?_, h⟩
    rw [hEq,
      mem_writeU64_outside_span _ _ _ _ hC376 (fun hi => hx (Or.inr (hWC x hi))),
      mem_writeU64_outside_span _ _ _ _ hE96 (fun hi => hx (Or.inr (hWE x hi)))]
  · exact ⟨s, rfl, rfl, rfl, MemStackOr.refl _ _, h⟩

/-- Abstract-continuation frame for the final-claim dust-sweep block in `handleClaimQuote`. -/
private theorem claim_dust_frame {s sPost : SvmState} {cfgData epData : Ptr} {cond : Bool}
    {W : Ptr → Prop} {k : Unit → SolanaM Unit}
    (hC368 : (cfgData + RewOff.rolloverQuote).toNat + 8 ≤ 2 ^ 64)
    (hC376 : (cfgData + RewOff.pendingClaims).toNat + 8 ≤ 2 ^ 64)
    (hE96 : (epData + EpochOff.claimedQuote).toNat + 8 ≤ 2 ^ 64)
    (hWR : ∀ x, inSpan (cfgData + RewOff.rolloverQuote) 8 x → W x)
    (hWP : ∀ x, inSpan (cfgData + RewOff.pendingClaims) 8 x → W x)
    (hWE : ∀ x, inSpan (epData + EpochOff.claimedQuote) 8 x → W x)
    (h : (if cond = true then do
        let curClaimedQ ← loadU64 epData EpochOff.claimedQuote
        let quotePaid ← loadU64 epData EpochOff.quotePaid
        let dust ← LeanSVM.checkedSub64 quotePaid curClaimedQ
        if dust > 0 then do
          let __do_lift ← loadU64 cfgData RewOff.pendingClaims
          let newPend ← LeanSVM.checkedSub64 __do_lift dust
          let __do_lift ← loadU64 cfgData RewOff.rolloverQuote
          let newRoll ← LeanSVM.checkedAdd64 __do_lift dust
          storeU64 cfgData RewOff.pendingClaims newPend
          storeU64 cfgData RewOff.rolloverQuote newRoll
          let __r ← storeU64 epData EpochOff.claimedQuote quotePaid
          k __r
        else k ()
      else k ()) s = .ok () sPost) :
    ∃ s', s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ MemStackOr s s' W ∧
      k () s' = .ok () sPost := by
  split at h
  · rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩
    cases h1
    rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩
    cases h1
    rcases (bind_ok_iff ..).mp h with ⟨dust, _, hSub, h⟩
    obtain ⟨_, _, _, hS⟩ := (checkedSub64_ok_iff ..).mp hSub
    rw [hS] at h
    split at h
    · rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩
      cases h1
      rcases (bind_ok_iff ..).mp h with ⟨newPd, _, hSubP, h⟩
      obtain ⟨_, _, _, hS⟩ := (checkedSub64_ok_iff ..).mp hSubP
      rw [hS] at h
      rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩
      cases h1
      rcases (bind_ok_iff ..).mp h with ⟨newRo, _, hAddR, h⟩
      obtain ⟨_, _, _, hS⟩ := (checkedAdd64_ok_iff ..).mp hAddR
      rw [hS] at h
      rcases (bind_ok_iff ..).mp h with ⟨_, _, hW1, h⟩
      cases hW1
      rcases (bind_ok_iff ..).mp h with ⟨_, _, hW2, h⟩
      cases hW2
      rcases (bind_ok_iff ..).mp h with ⟨_, s', hW3, h⟩
      have hEq : s' = ((s.writeU64 (cfgData + RewOff.pendingClaims) newPd).writeU64
          (cfgData + RewOff.rolloverQuote) newRo).writeU64
          (epData + EpochOff.claimedQuote) (s.readU64 (epData + EpochOff.quotePaid)) := by
        cases hW3
        rfl
      refine ⟨s', hEq ▸ rfl, hEq ▸ rfl, hEq ▸ rfl, fun x hx => ?_, h⟩
      rw [hEq,
        mem_writeU64_outside_span _ _ _ _ hE96 (fun hi => hx (Or.inr (hWE x hi))),
        mem_writeU64_outside_span _ _ _ _ hC368 (fun hi => hx (Or.inr (hWR x hi))),
        mem_writeU64_outside_span _ _ _ _ hC376 (fun hi => hx (Or.inr (hWP x hi)))]
    · exact ⟨s, rfl, rfl, rfl, MemStackOr.refl _ _, h⟩
  · exact ⟨s, rfl, rfl, rfl, MemStackOr.refl _ _, h⟩

/-- Peel `handleClaimQuote` up to the post-effects state `sEff`, returning `rec.owner = pid`
    and byte-level preservation of all unmodified `cfg` fields (outside `rolloverQuote..pendingClaims`)
    and unmodified `ep` fields (outside `claimedBids..claimedQuote`). -/
theorem claimQuote_effects_keep_fields {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hLen9 : 9 ≤ ms.length)
    (hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408)
    (hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112)
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120)
    {sPost : SvmState} (hRun : handleClaimQuote ACC_MEM_LO S.slots.sPre = .ok () sPost) :
    (S.slots.acct ⟨2, by omega⟩).owner = pid ∧
    ∃ sEff,
      let qPot := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot)
      let virtBids := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)
      let totBids := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)
      let bidAmt := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount)
      let epId := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId)
      let pay := UInt64.ofNat (batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat)
      StackRoom sEff 449 ∧ sEff.cpiHandler = defaultCpiHandler ∧
      sEff.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧
      MemStackOr S.slots.sPre sEff (fun x =>
        inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨ inSpan (dataPtr (S.slots.slotPtr 1)) 112 x ∨
        inSpan (dataPtr (S.slots.slotPtr 2)) 120 x ∨
        inSpan (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨
        inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 0)) 408 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) 16 x →
        sEff.mem x = S.slots.sPre.mem x) ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 1)) 112 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) 16 x →
        sEff.mem x = S.slots.sPre.mem x) ∧
      (do
        if pay > 0 then
          let qDec ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.quoteDecimals
          let bump ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump
          CPI.tokenTransferCheckedSigned (S.slots.slotPtr 8) (S.slots.slotPtr 5) (S.slots.slotPtr 7)
            (S.slots.slotPtr 6) (S.slots.slotPtr 4) pay qDec
            TAG_REW_AUTH (keyPtr (S.slots.slotPtr 0)) bump
        log64 EVT_CLAIM_QUOTE epId bidAmt pay
          (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote)) sEff = .ok () sPost := by
  unfold handleClaimQuote checkRewardCfg checkEpochAcc RewardModule.requireNonDup at hRun
  simp only [bind_assoc] at hRun
  rw [bind_ok_rw (TxForward.fwd_parseIxOnly S.slots).run] at hRun
  dsimp only at hRun
  have peelReq {b : Bool} {e : UInt64} {u : SvmState} {k : Unit → SolanaM Unit}
      (h : (SolanaM.require b e >>= k) u = .ok () sPost) : b = true ∧ k () u = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨_, u', hr, hk⟩
    obtain ⟨hb, hu⟩ := (require_ok_iff ..).mp hr
    rw [hu] at hk
    exact ⟨hb, hk⟩
  have peelNd {a : AccountView} {u : SvmState} {k : Unit → SolanaM Unit}
      (h : (AccountView.requireNonDup a PErr.aliasedAccounts >>= k) u = .ok () sPost) :
      k () u = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨_, u', hr, hk⟩
    rw [((AccountView.requireNonDup_ok_iff ..).mp hr).2] at hk
    exact hk
  have peelPk {a b : Ptr} {e : UInt64} {u : SvmState} {k : Unit → SolanaM Unit}
      (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq e >>= k) u = .ok () sPost) :
      readPubkey u a = readPubkey u b ∧ k () u = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨r, u1, hp, hk⟩
    have hEq := (pubkeyEq_ok_iff a b r u u1).mp hp
    rw [hEq.2] at hk
    obtain ⟨hc, hrest⟩ := peelReq hk
    exact ⟨of_decide_eq_true (hEq.1.symm.trans hc), hrest⟩
  obtain ⟨_, hRun⟩ := peelReq hRun
  rw [bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 0) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 1) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 2) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 3) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 4) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 5) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 6) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 7) (by omega)).run] at hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hNe23, hRun⟩
  rw [((pubkeyEq_ok_iff ..).mp hNe23).2] at hRun
  obtain ⟨_, hRun⟩ := peelReq hRun
  -- checkRewardCfg
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  -- checkEpochAcc
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  -- checkReceiptAcc
  obtain ⟨hRecOwnEq, hRun⟩ := peelPk hRun
  have hRecOwn : (S.slots.acct ⟨2, by omega⟩).owner = pid := by
    have hPid := serializeTx_progId_eq c ms sg ix pid S.bounds
    exact (S.facts 2 (by omega)).owner.symm.trans (hRecOwnEq.trans hPid)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  obtain ⟨_, hRun⟩ := peelReq hRun
  -- quoteVault / quoteMint / non-alias / token program checks
  obtain ⟨_, hRun⟩ := peelPk hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hNe56, hRun⟩
  rw [((pubkeyEq_ok_iff ..).mp hNe56).2] at hRun
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sTok, hTokChk, hRun⟩
  rw [((LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp hTokChk).1] at hRun
  unfold requireKeyEq at hRun
  simp only [bind_assoc] at hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  -- Load epoch/receipt fields and compute `pay`
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  dsimp only at hI0 hI1 hI2 hI3
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let qPot := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.quotePot)
  let virtBids := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.virtBids)
  let totBids := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids)
  let bidAmt := S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + BidOff.amount)
  let pay := UInt64.ofNat (batchPayoutNat qPot.toNat bidAmt.toNat totBids.toNat virtBids.toNat)
  have hPayStep : ∃ pOut sPay,
      (pOut = pay ∨ (pOut = 0 ∧ (bidAmt = 0 ∨ totBids = 0))) ∧
      StackRoom sPay 449 ∧ sPay.cpiHandler = defaultCpiHandler ∧
      sPay.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧
      MemStackOr S.slots.sPre sPay (fun _ => False) ∧
      (do
        CPI.zeroWords (dataPtr (S.slots.slotPtr 2)) 0 (BidOff.size >>> 3)
        storeU32 (dataPtr (S.slots.slotPtr 2)) BidOff.magic MAGIC_CLOSED
        let recLam ← AccountView.lamports (S.slots.slotPtr 2)
        let bidLam ← AccountView.lamports (S.slots.slotPtr 3)
        AccountView.setLamports (S.slots.slotPtr 3) (← LeanSVM.checkedAdd64 bidLam recLam)
        AccountView.setLamports (S.slots.slotPtr 2) 0
        let newClaimedBids ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedBids) bidAmt
        SolanaM.require (newClaimedBids <= totBids) Err.arithmeticOverflow
        storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedBids newClaimedBids
        if pOut > 0 then
          let newClaimed ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote) pOut
          let quotePaid ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid
          SolanaM.require (newClaimed <= quotePaid) Err.arithmeticOverflow
          storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote newClaimed
          let newPend ← LeanSVM.checkedSub64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) pOut
            Err.arithmeticOverflow
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
        if totBids > 0 && newClaimedBids == totBids then
          let curClaimedQ ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote
          let quotePaid ← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid
          let dust ← LeanSVM.checkedSub64 quotePaid curClaimedQ Err.arithmeticOverflow
          if dust > 0 then
            let newPend ← LeanSVM.checkedSub64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) dust
              Err.arithmeticOverflow
            let newRoll ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote) dust
            storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
            storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote newRoll
            storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote quotePaid
        if pOut > 0 then
          let qDec ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.quoteDecimals
          let bump ← loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump
          CPI.tokenTransferCheckedSigned (S.slots.slotPtr 8) (S.slots.slotPtr 5) (S.slots.slotPtr 7)
            (S.slots.slotPtr 6) (S.slots.slotPtr 4) pOut qDec
            TAG_REW_AUTH (keyPtr (S.slots.slotPtr 0)) bump
        log64 EVT_CLAIM_QUOTE (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.epochId)) bidAmt pOut
          (← loadU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.claimedQuote)) sPay = .ok () sPost := by
    by_cases hPosBT : (decide (bidAmt > 0) && decide (totBids > 0)) = true
    · rw [ite_eq_left hPosBT] at hRun
      have hBPos : 0 < bidAmt.toNat :=
        UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hPosBT).1)
      have hTPos : 0 < totBids.toNat :=
        UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hPosBT).2)
      rcases (bind_ok_iff ..).mp hRun with ⟨denom, sD, hAdd, hRun⟩
      obtain ⟨hDenNW, hDenEq, _, hSD⟩ := (checkedAdd64_ok_iff ..).mp hAdd
      rw [hDenEq, hSD] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨pOut, sMd, hMd, hRun⟩
      have hMdNat := LeanSVM.Verify.UInt64ArithAuto.mulDiv64_nat (by
        have hSt : S.slots.sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
        rw [hSt]
        decide) hMd
      have hPEq : pOut = pay := by
        apply UInt64.toNat_inj.mp
        dsimp only [pay, batchPayoutNat]
        have hNe0 : totBids.toNat + virtBids.toNat ≠ 0 := by omega
        rw [ite_eq_right hNe0, hMdNat.1, u64_add_toNat_noWrap hDenNW,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
            rw [← u64_add_toNat_noWrap hDenNW, ← hMdNat.1]
            exact pOut.toNat_lt)]
      have hSpMd := mulDiv64_memStackOr (k := 449) (S.room (by decide)) hMd
      have hMdSt := MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hMd
      have hMetaMd : sMd.cpiHandler = defaultCpiHandler ∧
          sMd.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by
        rcases hMdSt with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      exact ⟨pOut, sMd, Or.inl hPEq, hSpMd.2, hMetaMd.1, hMetaMd.2, hSpMd.1, hRun⟩
    · rw [ite_eq_right hPosBT] at hRun
      have hZero : bidAmt = 0 ∨ totBids = 0 := by
        by_cases hb : bidAmt > 0
        · right
          by_cases ht : totBids > 0
          · exfalso
            exact hPosBT (by
              rw [Bool.and_eq_true]
              exact ⟨decide_eq_true hb, decide_eq_true ht⟩)
          · exact UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun hp => ht (UInt64.lt_iff_toNat_lt.mpr hp))
        · left
          exact UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun hp => hb (UInt64.lt_iff_toNat_lt.mpr hp))
      exact ⟨0, S.slots.sPre, Or.inr ⟨rfl, hZero⟩, S.room (by decide), rfl, rfl, MemStackOr.refl _ _, hRun⟩
  obtain ⟨pOut, sPay, hPOr, hSpPay, hHPay, hPrivPay, hFrPay, hEff⟩ := hPayStep
  have hDisj01 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (dataPtr (S.slots.slotPtr 1)) 112 := by
    have hd := S.dataDisjoint (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1)) (oi := 0) (wi := 408) (oj := 0) (wj := 112)
      (by
        rw [hSz0]
        decide) (by
        rw [hSz1]
        decide)
    simpa only [UInt64.add_zero] using hd
  have hDisjSlot (a b : Fin ms.length) (hab : a ≠ b) (wa wb : UInt64)
      (ha : wa.toNat ≤ 88 + (S.slots.acct a).data.size)
      (hb : wb.toNat ≤ 88 + (S.slots.acct b).data.size) :
      spansDisjoint (S.slots.slotPtr a.val) wa (S.slots.slotPtr b.val) wb := by
    have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    exact S.slotSpanDisjoint hab (by
      change wa.toNat ≤ 88 + (S.slots.acct a).data.size + 10240
      omega) (by
      change wb.toNat ≤ 88 + (S.slots.acct b).data.size + 10240
      omega)
  have hSubSpan {p q : Ptr} {w1 w2 : UInt64} (hd : spansDisjoint p w1 q w2)
      (p' : Ptr) (w1' : UInt64) (hLo : p.toNat ≤ p'.toNat) (hHi : p'.toNat + w1'.toNat ≤ p.toNat + w1.toNat) :
      spansDisjoint p' w1' q w2 := by
    unfold spansDisjoint at hd ⊢
    omega
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h120 : (120 : UInt64).toNat = 120 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have h208 : (208 : UInt64).toNat = 208 := rfl
  have h408 : (408 : UInt64).toNat = 408 := rfl
  have h496 : (496 : UInt64).toNat = 496 := rfl
  have hDisj02 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (S.slots.slotPtr 2) 208 :=
    hSubSpan (hDisjSlot ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 2)) 496 208
      (by
        rw [hSz0]
        decide) (by
        rw [hSz2]
        decide)) _ 408
      (by
        change (S.slots.slotPtr 0).toNat ≤ (dataPtr (S.slots.slotPtr 0)).toNat
        omega)
      (by
        change (dataPtr (S.slots.slotPtr 0)).toNat + 408 ≤ (S.slots.slotPtr 0).toNat + 496
        omega)
  have hDisj03 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (S.slots.slotPtr 3) 88 :=
    hSubSpan (hDisjSlot ⟨0, by omega⟩ ⟨3, by omega⟩ (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 3)) 496 88
      (by
        rw [hSz0]
        decide) (by omega)) _ 408
      (by
        change (S.slots.slotPtr 0).toNat ≤ (dataPtr (S.slots.slotPtr 0)).toNat
        omega)
      (by
        change (dataPtr (S.slots.slotPtr 0)).toNat + 408 ≤ (S.slots.slotPtr 0).toNat + 496
        omega)
  have hDisj12 : spansDisjoint (dataPtr (S.slots.slotPtr 1)) 112 (S.slots.slotPtr 2) 208 :=
    hSubSpan (hDisjSlot ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ne_of_val_ne (by decide : (1 : Nat) ≠ 2)) 200 208
      (by
        rw [hSz1]
        decide) (by
        rw [hSz2]
        decide)) _ 112
      (by
        change (S.slots.slotPtr 1).toNat ≤ (dataPtr (S.slots.slotPtr 1)).toNat
        omega)
      (by
        change (dataPtr (S.slots.slotPtr 1)).toNat + 112 ≤ (S.slots.slotPtr 1).toNat + 200
        omega)
  have hDisj13 : spansDisjoint (dataPtr (S.slots.slotPtr 1)) 112 (S.slots.slotPtr 3) 88 :=
    hSubSpan (hDisjSlot ⟨1, by omega⟩ ⟨3, by omega⟩ (Fin.ne_of_val_ne (by decide : (1 : Nat) ≠ 3)) 200 88
      (by
        rw [hSz1]
        decide) (by omega)) _ 112
      (by
        change (S.slots.slotPtr 1).toNat ≤ (dataPtr (S.slots.slotPtr 1)).toNat
        omega)
      (by
        change (dataPtr (S.slots.slotPtr 1)).toNat + 112 ≤ (S.slots.slotPtr 1).toNat + 200
        omega)
  have hDisj23 : spansDisjoint (S.slots.slotPtr 2) 208 (S.slots.slotPtr 3) 88 :=
    hDisjSlot ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.ne_of_val_ne (by decide : (2 : Nat) ≠ 3)) 208 88
      (by
        rw [hSz2]
        decide) (by omega)
  -- Peel the CEI body directly to record the exact 4 written addresses in `cfg` and `ep`
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hC368 : (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 368 :=
    u64_add_toNat_noWrap (by
      have : RewOff.rolloverQuote.toNat = 368 := rfl
      omega)
  have hC376 : (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 376 :=
    u64_add_toNat_noWrap (by
      have : RewOff.pendingClaims.toNat = 376 := rfl
      omega)
  have hE96 : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 96 :=
    u64_add_toNat_noWrap (by
      have : EpochOff.claimedQuote.toNat = 96 := rfl
      omega)
  have hE104 : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat = (dataPtr (S.slots.slotPtr 1)).toNat + 104 :=
    u64_add_toNat_noWrap (by
      have : EpochOff.claimedBids.toNat = 104 := rfl
      omega)
  have hR72 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hB72 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  -- Track the exact write predicate W: only rec(208), bidder.lamports, cfg[368..384), ep[96..112)
  let W : Ptr → Prop := fun x =>
    inSpan (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) 16 x ∨
    inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) 16 x ∨
    inSpan (dataPtr (S.slots.slotPtr 2)) 120 x ∨
    inSpan (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨
    inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x
  rcases (bind_ok_iff ..).mp hEff with ⟨_, s1, hZw, hEff1⟩
  have hZwSpan := zeroWords_span (base := dataPtr (S.slots.slotPtr 2)) (sz := BidOff.size)
    ⟨by omega, by
      change (dataPtr (S.slots.slotPtr 2)).toNat + 120 < 2 ^ 64
      omega⟩ (by decide) hZw
  have hZwMeta := zeroWords_preservesMeta hZw
  rcases (bind_ok_iff ..).mp hEff1 with ⟨_, s2, hMagW, hEff2⟩
  cases hMagW
  rcases (bind_ok_iff ..).mp hEff2 with ⟨_, _, hLdRL, hEff3⟩
  cases hLdRL
  rcases (bind_ok_iff ..).mp hEff3 with ⟨_, _, hLdBL, hEff4⟩
  cases hLdBL
  rcases (bind_ok_iff ..).mp hEff4 with ⟨sumLam, s3, hAddLam, hEff5⟩
  obtain ⟨_, _, _, hS3⟩ := (checkedAdd64_ok_iff ..).mp hAddLam
  rw [hS3] at hEff5
  rcases (bind_ok_iff ..).mp hEff5 with ⟨_, s4, hSetBL, hEff6⟩
  cases hSetBL
  rcases (bind_ok_iff ..).mp hEff6 with ⟨_, s5, hSetRL, hEff7⟩
  cases hSetRL
  rcases (bind_ok_iff ..).mp hEff7 with ⟨_, _, hLdCB, hEff8⟩
  cases hLdCB
  rcases (bind_ok_iff ..).mp hEff8 with ⟨newCB, s6, hAddCB, hEff9⟩
  obtain ⟨hCBNW, _, hCBNat, hS6⟩ := (checkedAdd64_ok_iff ..).mp hAddCB
  rw [hS6] at hEff9
  rcases (bind_ok_iff ..).mp hEff9 with ⟨_, s7, hReqCB, hEff10⟩
  obtain ⟨hCBLeB, hS7⟩ := (require_ok_iff ..).mp hReqCB
  have hPOutEq : pOut = pay := by
    rcases hPOr with rfl | ⟨rfl, hB0 | hT0⟩
    · rfl
    · dsimp only [pay, batchPayoutNat]
      rw [hB0]
      simp
    · have hLeN : newCB.toNat ≤ totBids.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hCBLeB)
      have hB0 : bidAmt = 0 := UInt64.toNat_inj.mp (by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        rw [hT0] at hLeN
        omega)
      dsimp only [pay, batchPayoutNat]
      rw [hB0]
      simp
  rw [hPOutEq] at hEff10
  rw [hS7] at hEff10
  rcases (bind_ok_iff ..).mp hEff10 with ⟨_, s8, hStCB, hEff11⟩
  have hS8Eq : s8 = (((s1.writeU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) MAGIC_CLOSED).writeU64
      (S.slots.slotPtr 3 + ABI.accLamportsOffset) sumLam).writeU64
      (S.slots.slotPtr 2 + ABI.accLamportsOffset) 0).writeU64
      (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) newCB := by
    cases hStCB
    rfl
  have hMeta8 : s8.stackSp = sPay.stackSp ∧ s8.cpiHandler = sPay.cpiHandler ∧
      s8.callerSlotPrivileges = sPay.callerSlotPrivileges := by
    rw [hS8Eq]
    exact ⟨hZwMeta.2.2.2.2, hZwMeta.1, hZwMeta.2.2.2.1⟩
  have hFr8 : MemStackOr sPay s8 W := fun x hx => by
    have hNotR : ¬ inSpan (dataPtr (S.slots.slotPtr 2)) 120 x := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hNotRL : ¬ inSpan (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8 x :=
      fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hNotBL : ¬ inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x :=
      fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    have hNotCB : ¬ inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) 8 x := fun h =>
      hx (Or.inr (Or.inr (Or.inl (by
        unfold inSpan at h ⊢
        omega))))
    have hNotM : ¬ inSpan (dataPtr (S.slots.slotPtr 2) + BidOff.magic) 4 x := fun h => hNotR (by
      rw [show BidOff.magic = 0 from rfl, UInt64.add_zero] at h
      unfold inSpan at h ⊢
      have : (4 : UInt64).toNat = 4 := rfl
      omega)
    rw [hS8Eq]
    change (((((s1.writeU32 (dataPtr (S.slots.slotPtr 2) + BidOff.magic) MAGIC_CLOSED).writeU64
      (S.slots.slotPtr 3 + ABI.accLamportsOffset) sumLam).writeU64
      (S.slots.slotPtr 2 + ABI.accLamportsOffset) 0).writeU64
      (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) newCB).mem x) = sPay.mem x
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) hNotCB,
      mem_writeU64_outside_span _ _ _ _ (by omega) hNotRL,
      mem_writeU64_outside_span _ _ _ _ (by omega) hNotBL,
      mem_writeU32_outside_span _ _ _ _ (by
        rw [show BidOff.magic = 0 from rfl, UInt64.add_zero]
        omega) hNotM]
    exact hZwSpan.2.1 x hNotR
  -- Step 1 + Step 2: peel via abstract-continuation helpers (O(1) unification, zero `whnf`)
  have hWR : ∀ x, inSpan (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) 8 x → W x := fun x h =>
    Or.inl (by
      unfold inSpan at h ⊢
      omega)
  have hWP : ∀ x, inSpan (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) 8 x → W x := fun x h =>
    Or.inl (by
      unfold inSpan at h ⊢
      omega)
  have hWE : ∀ x, inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) 8 x → W x := fun x h =>
    Or.inr (Or.inl (by
      unfold inSpan at h ⊢
      omega))
  obtain ⟨s9, hSp9, hH9, hPriv9, hFr9, hEff12⟩ :=
    claim_pay_book_frame (by omega) (by omega) hWP hWE hEff11
  obtain ⟨sEff, hSpE, hHE, hPrivE, hFrE, hTail⟩ :=
    claim_dust_frame (by omega) (by omega) (by omega) hWR hWP hWE hEff12
  have hFrAll : MemStackOr S.slots.sPre sEff W :=
    ((hFrPay.weaken fun _ hf => hf.elim).trans_same hFr8).trans_same (hFr9.trans_same hFrE)
  refine ⟨hRecOwn, sEff, ?_, hHE.trans (hH9.trans (hMeta8.2.1.trans hHPay)),
    hPrivE.trans (hPriv9.trans (hMeta8.2.2.trans hPrivPay)), ?_, ?_, ?_, hTail⟩
  · unfold StackRoom at hSpPay ⊢
    rw [hSpE, hSp9, hMeta8.1]
    exact hSpPay
  · exact hFrAll.weaken fun x hw => by
      rcases hw with hC | hE | hR | hRL | hBL
      · exact Or.inl (by
          unfold inSpan at hC ⊢
          omega)
      · exact Or.inr (Or.inl (by
          unfold inSpan at hE ⊢
          omega))
      · exact Or.inr (Or.inr (Or.inl hR))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hRL)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hBL)))
  · intro x hx hNotRo
    exact hFrAll x (by
      rintro (hLt | hC | hE | hR | hRL | hBL)
      · unfold inSpan at hx
        omega
      · exact hNotRo hC
      · unfold spansDisjoint at hDisj01
        unfold inSpan at hx hE
        omega
      · unfold spansDisjoint at hDisj02
        unfold inSpan at hx hR
        omega
      · unfold spansDisjoint at hDisj02
        unfold inSpan at hx hRL
        omega
      · unfold spansDisjoint at hDisj03
        unfold inSpan at hx hBL
        omega)
  · intro x hx hNotCB
    exact hFrAll x (by
      rintro (hLt | hC | hE | hR | hRL | hBL)
      · unfold inSpan at hx
        omega
      · unfold spansDisjoint at hDisj01
        unfold inSpan at hx hC
        omega
      · exact hNotCB hE
      · unfold spansDisjoint at hDisj12
        unfold inSpan at hx hR
        omega
      · unfold spansDisjoint at hDisj12
        unfold inSpan at hx hRL
        omega
      · unfold spansDisjoint at hDisj13
        unfold inSpan at hx hBL
        omega)


end Percolator.Reward.Proofs
