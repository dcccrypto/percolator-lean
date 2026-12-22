import Percolator.Reward.Audit.RewardLiveness
import Percolator.Reward.Proofs.RewardBid

/-!
# Percolator.Reward.Proofs.RewardLedgerBid

Ledger step extractor for Op 2 (`SubmitBid`) directly over REAL compiled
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

private theorem bind_ok_rw {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s₁ : SvmState} {a : α}
    (hm : m s = .ok a s₁) : (m >>= f) s = f a s₁ := by
  show (match m s with | .ok x st => f x st | .err e st => .err e st) = f a s₁
  rw [hm]

private theorem list_ge8' {α : Type} {l : List α} (h : 8 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 rest,
      l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest := by
  match l with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rest, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
    simp at h

private theorem submitBid_rec_owner {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2) {sPost : SvmState}
    (hDisp : dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost)
    (hLen8 : 8 ≤ ms.length) :
    (S.slots.acct ⟨2, by omega⟩).owner = pid := by
  have hRun : handleSubmitBid ACC_MEM_LO S.slots.sPre = .ok () sPost := by
    have hD := dispatch_eq_handler S hPos
    rw [hOp] at hD
    simp only [show ((2 : UInt8) == 0) = false from rfl,
      show ((2 : UInt8) == 1) = false from rfl,
      show ((2 : UInt8) == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hD
    rw [← hD]
    exact hDisp
  unfold handleSubmitBid RewardModule.requireNonDup at hRun
  rw [bind_ok_rw (TxForward.fwd_parseIxOnly S.slots).run] at hRun
  dsimp only at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rw [bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 0) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 1) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 2) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 3) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 4) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 5) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 6) (by omega)).run] at hRun
  have peelNd {k : Nat} {f : Unit → SolanaM Unit}
      (h : (AccountView.requireNonDup (S.slots.slotPtr k) PErr.aliasedAccounts >>= f) S.slots.sPre =
        .ok () sPost) : f () S.slots.sPre = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨_, _, hNd, hf⟩
    rw [((AccountView.requireNonDup_ok_iff ..).mp hNd).2] at hf
    exact hf
  have hRun := peelNd (peelNd (peelNd (peelNd (peelNd (peelNd (peelNd (peelNd hRun)))))))
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s1, hCfgC, hRun⟩
  have hs1 : s1 = S.slots.sPre := by
    unfold checkRewardCfg at hCfgC
    rcases (bind_ok_iff ..).mp hCfgC with ⟨_, _, h1, hCfgC⟩
    rw [((pubkeyEq_ok_iff ..).mp h1).2] at hCfgC
    rcases (bind_ok_iff ..).mp hCfgC with ⟨_, _, h2, hCfgC⟩
    rw [((require_ok_iff ..).mp h2).2] at hCfgC
    rcases (bind_ok_iff ..).mp hCfgC with ⟨_, _, h3, hCfgC⟩
    cases h3
    rcases (bind_ok_iff ..).mp hCfgC with ⟨_, _, h4, hCfgC⟩
    rw [((require_ok_iff ..).mp h4).2] at hCfgC
    rcases (bind_ok_iff ..).mp hCfgC with ⟨_, _, h5, hCfgC⟩
    cases h5
    exact ((require_ok_iff ..).mp hCfgC).2
  subst hs1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s2, hEpC, hRun⟩
  have hs2 : s2 = S.slots.sPre := by
    unfold checkEpochAcc at hEpC
    rcases (bind_ok_iff ..).mp hEpC with ⟨_, _, h1, hEpC⟩
    rw [((pubkeyEq_ok_iff ..).mp h1).2] at hEpC
    rcases (bind_ok_iff ..).mp hEpC with ⟨_, _, h2, hEpC⟩
    rw [((require_ok_iff ..).mp h2).2] at hEpC
    rcases (bind_ok_iff ..).mp hEpC with ⟨_, _, h3, hEpC⟩
    cases h3
    rcases (bind_ok_iff ..).mp hEpC with ⟨_, _, h4, hEpC⟩
    rw [((require_ok_iff ..).mp h4).2] at hEpC
    rcases (bind_ok_iff ..).mp hEpC with ⟨_, _, h5, hEpC⟩
    cases h5
    rcases (bind_ok_iff ..).mp hEpC with ⟨_, _, h6, hEpC⟩
    rw [((require_ok_iff ..).mp h6).2] at hEpC
    rcases (bind_ok_iff ..).mp hEpC with ⟨_, _, h7, hEpC⟩
    rw [((pubkeyEq_ok_iff ..).mp h7).2] at hEpC
    exact ((require_ok_iff ..).mp hEpC).2
  subst hs2
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  rw [((pubkeyEq_ok_iff ..).mp h1).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sSl, hSl, hRun⟩
  have hSlFr := getSlot_memStackOr (S.room (by decide)) hSl
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  rw [((pubkeyEq_ok_iff ..).mp h1).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  rw [((pubkeyEq_ok_iff ..).mp h1).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  rw [((pubkeyEq_ok_iff ..).mp h1).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  rw [((pubkeyEq_ok_iff ..).mp h1).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
  cases hL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
  rw [((require_ok_iff ..).mp hR).2] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
  obtain ⟨hB, hSt⟩ := (pubkeyEq_ok_iff ..).mp hPk
  rw [hSt] at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, _⟩
  have hEq := of_decide_eq_true (hB.symm.trans ((require_ok_iff ..).mp hR).1)
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  dsimp only at hI2
  have hO2N : (ownerPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hO2Eq : readPubkey sSl (ownerPtr (S.slots.slotPtr 2)) = (S.slots.acct ⟨2, by omega⟩).owner := by
    have h1 : readPubkey sSl (ownerPtr (S.slots.slotPtr 2)) =
        readPubkey S.slots.sPre (ownerPtr (S.slots.slotPtr 2)) :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hSlFr x (fun hBad => hBad.elim (by
          unfold inSpan at hx
          omega) False.elim)
    exact h1.trans (S.facts 2 (by omega)).owner
  have hPidEq : readPubkey sSl S.slots.progIdPtr = pid := by
    have hv := S.bounds.valid_input pid
    have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := hv.accPtr_toNat (Nat.le_refl _)
    have hB2 := S.bounds.2.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
      rw [u64_add_toNat_noWrap (by
        rw [hAft, h8]
        omega), hAft, h8]
    have hPN : S.slots.progIdPtr.toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size := by
      change (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size).toNat = _
      rw [u64_add_ofNat_toNat_noWrap (by omega), hIx8]
    have h1 : readPubkey sSl S.slots.progIdPtr = readPubkey S.slots.sPre S.slots.progIdPtr :=
      readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hSlFr x (fun hBad => hBad.elim (by
          unfold inSpan at hx
          omega) False.elim)
    exact h1.trans (serializeTx_progId_eq c ms sg ix pid S.bounds)
  rw [hO2Eq, hPidEq] at hEq
  exact hEq

/-- Passing Op 2 (`SubmitBid`) preserves `ep` metadata/settled/quotePot/virtBids/epochId/claimed*
    while adding `amt` to `epTotalBids` and `bidAmount`, guarantees `srcTok`/`escrow` are 165B SPL
    accounts, and strictly frames all accounts outside `{ep, rec, srcTok, escrow}`. -/
theorem submitBid_ledger_step {c : Chain} {pid cfgKey : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : RewardSplLive c ms)
    (hNe2022 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hSrcNeQV : (ms[4]?.map TxAccMeta.key) ≠ some (rewQuoteVault (c.acctOrEmpty cfgKey).data))
    (hOk : rewardOk c pid ms sg ix = true) :
    ∃ epKey recKey srcKey escKey ep' rec' amt,
      let c0 := (c.acctOrEmpty cfgKey).data
      let e0 := (c.acctOrEmpty epKey).data
      let r0 := (c.acctOrEmpty recKey).data
      let prevAmt := if bidMagic r0 = 0 then 0 else bidAmount r0
      cfgKey ≠ epKey ∧ cfgKey ≠ recKey ∧ cfgKey ≠ srcKey ∧ cfgKey ≠ escKey ∧
      epKey ≠ recKey ∧ srcKey ≠ rewQuoteVault c0 ∧ escKey = rewTargetEscrow c0 ∧
      0 < amt ∧ 0 < rewActiveQuote c0 ∧ epKey = rewActiveEpochAcc c0 ∧ epSettled e0 = 0 ∧
      (c.acctOrEmpty srcKey).data.size = 165 ∧ (c.acctOrEmpty escKey).data.size = 165 ∧
      (bidMagic r0 = 0 ∨
        (bidMagic r0 = MAGIC_BID ∧ bidCfg r0 = cfgKey ∧ bidEpochAcc r0 = epKey ∧
          bidEpochId r0 = epEpochId e0)) ∧
      (c.acctOrEmpty recKey).owner = pid ∧ (c.acctOrEmpty recKey).data.size = BidOff.size.toNat ∧
      (runReward c pid ms sg ix).accts epKey = some ep' ∧
      (runReward c pid ms sg ix).accts recKey = some rec' ∧
      ep'.owner = (c.acctOrEmpty epKey).owner ∧ ep'.data.size = EpochOff.size.toNat ∧
      epMagic ep'.data = epMagic e0 ∧ epCfg ep'.data = epCfg e0 ∧
      epSettled ep'.data = epSettled e0 ∧ epEpochId ep'.data = epEpochId e0 ∧
      epQuotePot ep'.data = epQuotePot e0 ∧ epVirtBids ep'.data = epVirtBids e0 ∧
      epClaimedBids ep'.data = epClaimedBids e0 ∧ epClaimedQuote ep'.data = epClaimedQuote e0 ∧
      epTotalBids ep'.data = epTotalBids e0 + amt ∧
      (epTotalBids e0).toNat + amt.toNat + (epVirtBids e0).toNat < 2 ^ 64 ∧
      rec'.owner = pid ∧ rec'.data.size = BidOff.size.toNat ∧
      bidMagic rec'.data = MAGIC_BID ∧ bidCfg rec'.data = cfgKey ∧
      bidEpochAcc rec'.data = epKey ∧ bidEpochId rec'.data = epEpochId e0 ∧
      bidAmount rec'.data = prevAmt + amt ∧ prevAmt.toNat + amt.toNat < 2 ^ 64 ∧
      (∀ src', (runReward c pid ms sg ix).accts srcKey = some src' → src'.data.size = 165) ∧
      (∀ esc', (runReward c pid ms sg ix).accts escKey = some esc' → esc'.data.size = 165) ∧
      (∀ k, k ≠ epKey → k ≠ recKey → k ≠ srcKey → k ≠ escKey →
        (runReward c pid ms sg ix).accts k = c.accts k) ∧
      (ep'.lamports = (c.acctOrEmpty epKey).lamports ∧
       rec'.lamports = (c.acctOrEmpty recKey).lamports ∧
       epEndSlot ep'.data = epEndSlot e0 ∧
       ∀ esc', (runReward c pid ms sg ix).accts escKey = some esc' →
         esc'.owner = (c.acctOrEmpty escKey).owner ∧
         esc'.lamports ≠ 0 ∧
         esc'.executable = (c.acctOrEmpty escKey).executable ∧
         ∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
           byteArrayRead esc'.data off = byteArrayRead (c.acctOrEmpty escKey).data off) := by
  obtain ⟨sPost, hDisp⟩ := rewardOk_iff_ok.mp hOk
  obtain ⟨hLen8, sRec, _, hAmtPos, _, hSz0, hSz1, hSz2, hWr1, hWr2, hNe45,
    _, _, _, hActPos, hActEp, hSet0, _, hEscK, _, _,
    _, hExist, hRecSp, hRecHand, hRecPriv, hFrRec,
    _, _, _, _, _, _, hTail⟩ :=
    submitBid_peel_prefix S hPos hOp hDisp
  have hRecOwnPre := submitBid_rec_owner S hPos hOp hDisp hLen8
  obtain ⟨cfg, ep, rec, bidder, srcTok, escrow, tMint, tTok, rest, hMs⟩ := list_ge8' hLen8
  have hCfgKeyEq : cfg.key = cfgKey := by
    simp only [hMs, List.head?_cons, Option.map_some, Option.some.injEq] at hHead
    exact hHead
  subst hCfgKeyEq
  have hK0 : S.slots.key ⟨0, by omega⟩ = cfg.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK1 : S.slots.key ⟨1, by omega⟩ = ep.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK2 : S.slots.key ⟨2, by omega⟩ = rec.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK4 : S.slots.key ⟨4, by omega⟩ = srcTok.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK5 : S.slots.key ⟨5, by omega⟩ = escrow.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hA0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty cfg.key := by simp [TxSlotBundle.acct, hK0]
  have hA1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty ep.key := by simp [TxSlotBundle.acct, hK1]
  have hA2 : S.slots.acct ⟨2, by omega⟩ = c.acctOrEmpty rec.key := by simp [TxSlotBundle.acct, hK2]
  have hA4 : S.slots.acct ⟨4, by omega⟩ = c.acctOrEmpty srcTok.key := by simp [TxSlotBundle.acct, hK4]
  have hA5 : S.slots.acct ⟨5, by omega⟩ = c.acctOrEmpty escrow.key := by simp [TxSlotBundle.acct, hK5]
  rcases (bind_ok_iff ..).mp hTail with ⟨preBal, _, hLdPre, hTail⟩
  cases hLdPre
  rcases (bind_ok_iff ..).mp hTail with ⟨tDec, _, hLdDec, hTail⟩
  cases hLdDec
  rcases (bind_ok_iff ..).mp hTail with ⟨_, sCpi, hCpi, hTail⟩
  have hSpLo : 376 ≤ sRec.stackSp.toNat := by
    have hSpPre : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
    have hSub40 : (STACK_MEM_HI - 40).toNat = 0x300000000 - 40 := by decide
    rw [hRecSp, hSpPre, hSub40]
    decide
  have hSpHi : sRec.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hSpPre : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
    have hSub40 : (STACK_MEM_HI - 40).toNat = 0x300000000 - 40 := by decide
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    rw [hRecSp, hSpPre, hSub40, hHi]
    decide
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  have hInfo4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  have hInfo5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
  have hInfo6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
  have hInfo7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
  dsimp only at hInfo3 hInfo4 hInfo5 hInfo6 hInfo7
  have hTokSplRec : accKey sRec (S.slots.slotPtr 7) = splTokenProgId :=
    tokenTransferChecked_default_spl hRecHand hSpLo hSpHi hInfo7.1 (by omega) hCpi
  have hRecEqSlot0 : ∀ {j : Nat} (hj : j < ms.length), j ≠ 2 →
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x →
        sRec.mem x = S.slots.sPre.mem x := by
    intro j hj hj2 x hx
    have hIJ := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIJ
    have hStLe : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    unfold inSlotFull inSpanNat at hx
    exact hFrRec x (by
      rintro (hLt | hIn2)
      · omega
      · unfold inSpan at hIn2
        have hI20 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
        dsimp only at hI20
        have hD20 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        have h120 : (120 : UInt64).toNat = 120 := rfl
        exact slot_inSlotFull_disjoint S hj (by omega : 2 < ms.length) hj2 (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hSz2]
            omega))
  have hPkRecPre {j : Nat} (hj : j < ms.length) (hne : j ≠ 2) {p : Ptr}
      (hp1 : (S.slots.slotPtr j).toNat ≤ p.toNat)
      (hp2 : p.toNat + 32 ≤ (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size) :
      readPubkey sRec p = readPubkey S.slots.sPre p := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIj
    exact readPubkey_eq_of_mem_agree (by omega) fun x hx => hRecEqSlot0 hj hne x (by
      unfold inSpanNat at hx
      unfold inSlotFull inSpanNat
      omega)
  have hRdRecPre {j : Nat} (hj : j < ms.length) (hne : j ≠ 2) {p : Ptr}
      (hp1 : (S.slots.slotPtr j).toNat ≤ p.toNat)
      (hp2 : p.toNat + 8 ≤ (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size) :
      sRec.readU64 p = S.slots.sPre.readU64 p := by
    have hIj := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIj
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hRecEqSlot0 hj hne x (by
      unfold inSpan at hx
      have : (8 : UInt64).toNat = 8 := rfl
      unfold inSlotFull inSpanNat
      omega)
  have hK4N : (keyPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hK5N : (keyPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 8 :=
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
  have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDisj45 : spansDisjoint (S.slots.slotPtr 4) 253 (S.slots.slotPtr 5) 253 :=
    S.slotSpanDisjoint (i := ⟨4, by omega⟩) (j := ⟨5, by omega⟩)
      (Fin.ne_of_val_ne (by decide : (4 : Nat) ≠ 5))
      (by
        change 253 ≤ 88 + _ + 10240
        omega)
      (by
        change 253 ≤ 88 + _ + 10240
        omega)
  have hXferSpec := tokenTransferChecked_general_ok
    (defaultCpiHandler_satisfies_cpiPolicyAgave pid) hRecHand hSpLo hSpHi
    hInfo7.1 (by omega) hTokSplRec
    hInfo4.1 (by
      rw [hDL4Eq]
      omega) hInfo5.1 (by
      rw [hDL5Eq]
      omega)
    hInfo6.1 (by omega) hInfo3.1 (by omega) hDist45 hDisj45 hCpi
  rcases hXferSpec with ⟨_, _, _, _, _, _, _, _, _, _, hDL4Post, hDL5Post,
    _, _, _, _, _, _, _, _, _, _, _, _, hWr4Rec, hWr5Rec, _, hCpiFr, _, _, _,
    hDL4Rec165, hDL5Rec165, _, _, _⟩
  have hSz4 : (S.slots.acct ⟨4, by omega⟩).data.size = 165 := by
    rw [← hDL4Eq, hDL4Rec165]
    rfl
  have hSz5 : (S.slots.acct ⟨5, by omega⟩).data.size = 165 := by
    rw [← hDL5Eq, hDL5Rec165]
    rfl
  have hWr4 : metaIsWritable ms (S.slots.key ⟨4, by omega⟩) = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hRecPriv
      (j := 4) (by omega) (S.slots.hNonDup ⟨4, by omega⟩ (S.nonDup ⟨4, by omega⟩))).mp hWr4Rec
  have hWr5 : metaIsWritable ms (S.slots.key ⟨5, by omega⟩) = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hRecPriv
      (j := 5) (by omega) (S.slots.hNonDup ⟨5, by omega⟩ (S.nonDup ⟨5, by omega⟩))).mp hWr5Rec
  rcases (bind_ok_iff ..).mp hTail with ⟨postBal, sP1, hLdPost, hT1⟩
  cases hLdPost
  rcases (bind_ok_iff ..).mp hT1 with ⟨received, sP2, hSub, hT2⟩
  obtain ⟨_, _, _, hSP2⟩ := (checkedSub64_ok_iff ..).mp hSub
  rw [hSP2] at hT2
  rcases (bind_ok_iff ..).mp hT2 with ⟨_, sP3, hRPos, hT3⟩
  obtain ⟨_, hSP3⟩ := (require_ok_iff ..).mp hRPos
  rw [hSP3] at hT3
  rcases (bind_ok_iff ..).mp hT3 with ⟨_, sP4, hLdTb, hT4⟩
  cases hLdTb
  rcases (bind_ok_iff ..).mp hT4 with ⟨newTotBids, sP5, hAddTb, hT5⟩
  obtain ⟨_, _, _, hSP5⟩ := (checkedAdd64_ok_iff ..).mp hAddTb
  rw [hSP5] at hT5
  rcases (bind_ok_iff ..).mp hT5 with ⟨_, sP6, hLdVb, hT6⟩
  cases hLdVb
  rcases (bind_ok_iff ..).mp hT6 with ⟨_, sP7, hAddVb, hT7⟩
  obtain ⟨_, _, _, hSP7⟩ := (checkedAdd64_ok_iff ..).mp hAddVb
  rw [hSP7] at hT7
  rcases (bind_ok_iff ..).mp hT7 with ⟨_, sP8, hLdRa, hT8⟩
  cases hLdRa
  rcases (bind_ok_iff ..).mp hT8 with ⟨newRecAmt, sP9, hAddRa, hT9⟩
  obtain ⟨_, _, _, hSP9⟩ := (checkedAdd64_ok_iff ..).mp hAddRa
  rw [hSP9] at hT9
  rcases (bind_ok_iff ..).mp hT9 with ⟨_, sW1, hW1, hT10⟩
  cases hW1
  rcases (bind_ok_iff ..).mp hT10 with ⟨_, sW2, hW2, hLog⟩
  cases hW2
  have hLogMem : sPost.mem =
      ((sCpi.writeU64 (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) newTotBids).writeU64
        (dataPtr (S.slots.slotPtr 2) + BidOff.amount) newRecAmt).mem := by
    unfold log64 at hLog
    cases hLog
    rfl
  obtain ⟨cfgB, epB, recB, bidderB, srcB, escB, tmB, ttB, restB, ep', rec', hMsB, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEpLk, hRecLk,
    hTotEq, hTotLt, hRM, hRC, hRE, _, hRI, hRA, hRANW, hFrame⟩ :=
    submitBidTransfersEscrowAndCreditsReceipt_proved c pid ms sg ix S hLive hNe2022 hPos hOp hOk
  have hEqMs : cfg = cfgB ∧ ep = epB ∧ rec = recB ∧ srcTok = srcB ∧ escrow = escB := by
    rw [hMs] at hMsB
    simp only [List.cons.injEq] at hMsB
    exact ⟨hMsB.1, hMsB.2.1, hMsB.2.2.1, hMsB.2.2.2.2.1, hMsB.2.2.2.2.2.1⟩
  obtain ⟨hCfgB, hEpB, hRecB, hSrcB, hEscB⟩ := hEqMs
  simp only [← hCfgB, ← hEpB, ← hRecB, ← hSrcB, ← hEscB] at hEpLk hRecLk hTotEq hTotLt hRM hRC hRE hRI hRA hRANW hFrame
  have hCommitEq := runReward_of_ok hDisp
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hI4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  have hI5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
  dsimp only at hI1 hI2 hI4 hI5
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD4 : (dataPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD5 : (dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h120 : (120 : UInt64).toNat = 120 := rfl
  have hCpiSlot : ∀ {j : Nat} (hj : j < ms.length), j ≠ 4 → j ≠ 5 →
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x → sCpi.mem x = sRec.mem x := by
    intro j hj hj4 hj5 x hx
    have hIJ := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIJ
    unfold inSlotFull inSpanNat at hx
    exact hCpiFr x (by omega) fun hFoot => by
      rcases hFoot with h4 | h5 | h4b | h5b
      · unfold inSpan at h4
        have hA : (dataPtr (S.slots.slotPtr 4) + 64).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by
            rw [hSz4] at hI4
            omega)
        exact slot_inSlotFull_disjoint S hj (by omega : 4 < ms.length) hj4 (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hSz4]
            omega)
      · unfold inSpan at h5
        have hA : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by
            rw [hSz5] at hI5
            omega)
        exact slot_inSlotFull_disjoint S hj (by omega : 5 < ms.length) hj5 (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hSz5]
            omega)
      · unfold inSpan at h4b
        have hA : (S.slots.slotPtr 4 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 4).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        exact slot_inSlotFull_disjoint S hj (by omega : 4 < ms.length) hj4 (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hSz4]
            omega)
      · unfold inSpan at h5b
        have hA : (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 5).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        exact slot_inSlotFull_disjoint S hj (by omega : 5 < ms.length) hj5 (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hSz5]
            omega)
  have hRecSlot : ∀ {j : Nat} (hj : j < ms.length), j ≠ 2 →
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x →
        sRec.mem x = S.slots.sPre.mem x := by
    intro j hj hj2 x hx
    have hIJ := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hIJ
    unfold inSlotFull inSpanNat at hx
    exact hFrRec x (by
      rintro (hLt | hIn2)
      · omega
      · unfold inSpan at hIn2
        exact slot_inSlotFull_disjoint S hj (by omega : 2 < ms.length) hj2 (x := x)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            rw [hSz2]
            omega))
  have hOTb : (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids).toNat =
      (dataPtr (S.slots.slotPtr 1)).toNat + 64 :=
    u64_add_toNat_noWrap (by
      rw [hSz1] at hI1
      have : EpochOff.totalBids.toNat = 64 := rfl
      omega)
  have hOAmt : (dataPtr (S.slots.slotPtr 2) + BidOff.amount).toNat =
      (dataPtr (S.slots.slotPtr 2)).toNat + 112 :=
    u64_add_toNat_noWrap (by
      rw [hSz2] at hI2
      have : BidOff.amount.toNat = 112 := rfl
      omega)
  have hPostSlot1Out : ∀ x, inSlotFull (S.slots.slotPtr 1) (S.slots.acct ⟨1, by omega⟩).data.size x →
      ¬ inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) 8 x →
      sPost.mem x = S.slots.sPre.mem x := fun x hx hNotTb => by
    have hNot2 : ¬ inSpan (dataPtr (S.slots.slotPtr 2) + BidOff.amount) 8 x := fun hIn =>
      slot_inSlotFull_disjoint S (i := 1) (j := 2) (by omega) (by omega) (by decide : (1 : Nat) ≠ 2) hx (by
        unfold inSpan at hIn
        unfold inSlotFull inSpanNat
        rw [hSz2]
        omega)
    rw [hLogMem,
      mem_writeU64_outside_span _ _ _ _ (by
        rw [hSz2] at hI2
        omega) hNot2,
      mem_writeU64_outside_span _ _ _ _ (by
        rw [hSz1] at hI1
        omega) hNotTb,
      hCpiSlot (by omega) (by decide) (by decide) x hx,
      hRecSlot (by omega) (by decide) x hx]
  have hHdr1 : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 1) 88 := fun x hx =>
    (hPostSlot1Out x (by
      unfold inSpan at hx
      unfold inSlotFull inSpanNat
      omega) (fun hi => by
      unfold inSpan at hx hi
      omega)).symm
  have hHdr2 : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr 2) 88 := fun x hx => by
    unfold inSpan at hx
    have hxF : inSlotFull (S.slots.slotPtr 2) (S.slots.acct ⟨2, by omega⟩).data.size x := by
      unfold inSlotFull inSpanNat
      omega
    have hNot1 : ¬ inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) 8 x := fun hi =>
      slot_inSlotFull_disjoint S (i := 2) (j := 1) (by omega) (by omega) (by decide : (2 : Nat) ≠ 1) hxF (by
        unfold inSpan at hi
        unfold inSlotFull inSpanNat
        rw [hSz1]
        omega)
    have hNot2 : ¬ inSpan (dataPtr (S.slots.slotPtr 2) + BidOff.amount) 8 x := fun hi => by
      unfold inSpan at hi
      omega
    symm
    rw [hLogMem,
      mem_writeU64_outside_span _ _ _ _ (by
        rw [hSz2] at hI2
        omega) hNot2,
      mem_writeU64_outside_span _ _ _ _ (by
        rw [hSz1] at hI1
        omega) hNot1,
      hCpiSlot (by omega) (by decide) (by decide) x hxF]
    exact hFrRec x (by
      rintro (hLt | hIn2)
      · omega
      · unfold inSpan at hIn2
        omega)
  have hPostSize165 (j : Fin ms.length) (hj : j.val = 4 ∨ j.val = 5)
      (hWrJ : metaIsWritable ms (S.slots.key j) = true)
      (hDLCpi : sCpi.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = 165) :
      ∀ a', (commitTx c ms sg sPost).accts (S.slots.key j) = some a' → a'.data.size = 165 := by
    intro a' hLk
    have hIJ := S.slots.slot_info (S.nonDup j)
    dsimp only at hIJ
    have h80 : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j.val).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have hDLPost : sPost.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = 165 := by
      have hEq : sPost.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
          sCpi.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          have hxF : inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x := by
            unfold inSlotFull inSpanNat
            omega
          have hNot1 : ¬ inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) 8 x := fun hi =>
            slot_inSlotFull_disjoint S j.isLt (by omega : 1 < ms.length) (by omega) hxF (by
              unfold inSpan at hi
              unfold inSlotFull inSpanNat
              rw [hSz1]
              omega)
          have hNot2 : ¬ inSpan (dataPtr (S.slots.slotPtr 2) + BidOff.amount) 8 x := fun hi =>
            slot_inSlotFull_disjoint S j.isLt (by omega : 2 < ms.length) (by omega) hxF (by
              unfold inSpan at hi
              unfold inSlotFull inSpanNat
              rw [hSz2]
              omega)
          rw [hLogMem,
            mem_writeU64_outside_span _ _ _ _ (by
              rw [hSz2] at hI2
              omega) hNot2,
            mem_writeU64_outside_span _ _ _ _ (by
              rw [hSz1] at hI1
              omega) hNot1]
      exact hEq.trans hDLCpi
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
  have rb1 := (readback_of_header (b := S.slots) (i := ⟨1, by omega⟩) ⟨S.nonDup ⟨1, by omega⟩, hWr1⟩
    (live_of_size_ne_zero hLive.1 hWr1 (by
      show (S.slots.acct ⟨1, by omega⟩).data.size ≠ 0
      rw [hSz1]
      decide)) hHdr1).1
  have rb2 := (readback_of_header (b := S.slots) (i := ⟨2, by omega⟩) ⟨S.nonDup ⟨2, by omega⟩, hWr2⟩
    (live_of_size_ne_zero hLive.1 hWr2 (by
      show (S.slots.acct ⟨2, by omega⟩).data.size ≠ 0
      rw [hSz2]
      decide)) hHdr2).1
  have hEpEq : ep' = (commitTx c ms sg sPost).acctOrEmpty ep.key := by
    rw [hCommitEq] at hEpLk
    have hL := rb1.lookup
    rw [hK1] at hL
    exact Option.some.inj (hEpLk.symm.trans hL)
  have hRecEq : rec' = (commitTx c ms sg sPost).acctOrEmpty rec.key := by
    rw [hCommitEq] at hRecLk
    have hL := rb2.lookup
    rw [hK2] at hL
    exact Option.some.inj (hRecLk.symm.trans hL)
  have hEpKeepByte (off : Nat) (hLt : off < 112) (hNot : off < 64 ∨ 72 ≤ off) :
      sPost.mem (dataPtr (S.slots.slotPtr 1) + UInt64.ofNat off) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 1) + UInt64.ofNat off) := by
    have hO := u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (k := off) (by
      rw [hSz1] at hI1
      omega)
    exact hPostSlot1Out _ (by
      unfold inSlotFull inSpanNat
      rw [hSz1]
      omega) (fun hi => by
      unfold inSpan at hi
      omega)
  have hEpKeepU64 (o : UInt64) (ho : o.toNat + 8 ≤ 112) (hNot : o.toNat + 8 ≤ 64 ∨ 72 ≤ o.toNat) :
      byteArrayReadU64 ep'.data o.toNat = byteArrayReadU64 (c.acctOrEmpty ep.key).data o.toNat := by
    have hRb : byteArrayReadU64 ep'.data o.toNat = sPost.readU64 (dataPtr (S.slots.slotPtr 1) + o) := by
      rw [hEpEq, ← hK1]
      exact slot_readU64_of_readback rb1 (by
        rw [hSz1]
        omega)
    have hPre := (S.facts 1 (by omega)).readU64 o (by
      rw [hSz1]
      omega)
    rw [hA1] at hPre
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := o) (by
      rw [hSz1] at hI1
      omega)
    have hEq : sPost.readU64 (dataPtr (S.slots.slotPtr 1) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 1) + o) :=
      readU64_eq_of_memEqRange (by
        rw [hSz1] at hI1
        omega) fun x hx => by
        unfold inSpan at hx
        have hD : x = dataPtr (S.slots.slotPtr 1) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 1)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by
            rw [hSz1] at hI1
            omega)]
          omega
        rw [hD]
        exact hEpKeepByte _ (by omega) (by omega)
    exact hRb.trans (hEq.trans hPre)
  have hSrcNeQV' : srcTok.key ≠ rewQuoteVault (c.acctOrEmpty cfg.key).data := by
    intro hEq
    apply hSrcNeQV
    simp [hMs]
    exact hEq
  refine ⟨ep.key, rec.key, srcTok.key, escrow.key, ep', rec', byteArrayReadU64 ix 1,
    by
      rw [← hK0, ← hK1]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1)),
    by
      rw [← hK0, ← hK2]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 2)),
    by
      rw [← hK0, ← hK4]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 4)),
    by
      rw [← hK0, ← hK5]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 5)),
    by
      rw [← hK1, ← hK2]
      exact S.key_ne (Fin.ne_of_val_ne (by decide : (1 : Nat) ≠ 2)),
    hSrcNeQV',
    by
      rw [← hK5, ← hA0]
      exact hEscK,
    hAmtPos,
    by
      rw [← hA0]
      exact hActPos,
    by
      rw [← hK1, ← hA0]
      exact hActEp,
    by
      rw [← hA1]
      exact hSet0,
    by
      rw [← hA4]
      exact hSz4,
    by
      rw [← hA5]
      exact hSz5,
    by
      by_cases hz : bidMagic (c.acctOrEmpty rec.key).data = 0
      · exact Or.inl hz
      · have hE := hExist (by
          rw [hA2]
          exact hz)
        rw [hA2, hK0, hK1, hA1] at hE
        exact Or.inr ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.2⟩,
    by
      rw [← hA2]
      exact hRecOwnPre,
    by
      rw [← hA2]
      exact hSz2,
    hEpLk, hRecLk,
    by
      rw [hEpEq, ← hK1, rb1.owner_eq]
      rfl,
    by
      rw [hEpEq, ← hK1, rb1.data_size_eq, hSz1]
      rfl,
    ?_, ?_, ?_,
    hEpKeepU64 EpochOff.epochId (by decide) (Or.inl (by decide)),
    hEpKeepU64 EpochOff.quotePot (by decide) (Or.inl (by decide)),
    hEpKeepU64 EpochOff.virtBids (by decide) (Or.inl (by decide)),
    hEpKeepU64 EpochOff.claimedBids (by decide) (Or.inr (by decide)),
    hEpKeepU64 EpochOff.claimedQuote (by decide) (Or.inr (by decide)),
    hTotEq, hTotLt,
    by rw [hRecEq, ← hK2, rb2.owner_eq, hRecOwnPre],
    by
      rw [hRecEq, ← hK2, rb2.data_size_eq, hSz2]
      rfl,
    hRM, hRC, hRE, hRI, hRA, hRANW,
    by
      rw [hCommitEq, ← hK4]
      exact hPostSize165 ⟨4, by omega⟩ (Or.inl rfl) hWr4 hDL4Post,
    by
      rw [hCommitEq, ← hK5]
      exact hPostSize165 ⟨5, by omega⟩ (Or.inr rfl) hWr5 hDL5Post,
    hFrame, ?_, ?_, ?_, ?_⟩
  · have hRb : epMagic ep'.data = sPost.readU32 (dataPtr (S.slots.slotPtr 1) + EpochOff.magic) := by
      rw [hEpEq, ← hK1]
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
          rw [u64_add_ofNat_toNat_noWrap (by
            rw [hSz1] at hI1
            omega)]
          omega
        rw [hD]
        exact hEpKeepByte _ (by omega) (by omega)
    exact hRb.trans (hEq.trans hPre)
  · have hRb : epCfg ep'.data = readPubkey sPost (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) := by
      rw [hEpEq, ← hK1]
      exact slot_readPubkey_of_readback rb1 (by
        rw [hSz1]
        decide)
    have hPre := (S.facts 1 (by omega)).readPubkey EpochOff.cfg (by
      rw [hSz1]
      decide)
    rw [hA1] at hPre
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := EpochOff.cfg) (by
      rw [hSz1] at hI1
      have : EpochOff.cfg.toNat = 8 := rfl
      omega)
    have hEq : readPubkey sPost (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 1) + EpochOff.cfg) :=
      readPubkey_eq_of_memEqRange (by
        rw [hSz1] at hI1
        have : EpochOff.cfg.toNat = 8 := rfl
        omega) fun x hx => by
        unfold inSpan at hx
        have : (32 : UInt64).toNat = 32 := rfl
        have : EpochOff.cfg.toNat = 8 := rfl
        have hD : x = dataPtr (S.slots.slotPtr 1) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 1)).toNat) := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by
            rw [hSz1] at hI1
            omega)]
          omega
        rw [hD]
        exact hEpKeepByte _ (by omega) (by omega)
    exact hRb.trans (hEq.trans hPre)
  · have hRb : epSettled ep'.data = sPost.readU8 (dataPtr (S.slots.slotPtr 1) + EpochOff.settled) := by
      rw [hEpEq, ← hK1]
      exact slot_readU8_of_readback rb1 (by
        rw [hSz1]
        decide)
    have hPre := (S.facts 1 (by omega)).readU8 EpochOff.settled (by
      rw [hSz1]
      decide)
    rw [hA1] at hPre
    exact hRb.trans ((hEpKeepByte 4 (by decide) (Or.inl (by decide))).trans hPre)
  · have hO72 : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hEq : sPost.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        (hHdr1 x (by
          unfold inSpan at hx ⊢
          omega)).symm
    rw [hEpEq, ← hK1]
    exact rb1.lamports_eq_read.trans (hEq.trans ((S.facts 1 (by omega)).lamports.trans (by rw [hA1, hK1])))
  · have hO72 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
    have hEq : sPost.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx =>
        (hHdr2 x (by
          unfold inSpan at hx ⊢
          omega)).symm
    rw [hRecEq, ← hK2]
    exact rb2.lamports_eq_read.trans (hEq.trans ((S.facts 2 (by omega)).lamports.trans (by rw [hA2, hK2])))
  · exact hEpKeepU64 EpochOff.endSlot (by decide) (Or.inr (by decide))
  · intro esc' hEscLk
    rw [hCommitEq, ← hK5] at hEscLk
    by_cases hLam : sPost.readU64 (S.slots.slotPtr 5 + ABI.accLamportsOffset) = 0
    · rw [commitTx_slot_reaped c ms sg sPost hWr5 (by omega) rfl
        (S.slots.hNonDup ⟨5, by omega⟩ (S.nonDup ⟨5, by omega⟩)) hLam] at hEscLk
      cases hEscLk
    · have hLive5 := commitTx_slot_live c ms sg sPost hWr5 (by omega) rfl
        (S.slots.hNonDup ⟨5, by omega⟩ (S.nonDup ⟨5, by omega⟩)) hLam
      rw [hLive5] at hEscLk
      cases hEscLk
      have hEscMem (x : Ptr) (hx : inSlotFull (S.slots.slotPtr 5) 165 x)
          (hNotAmt : ¬ inSpan (dataPtr (S.slots.slotPtr 5) + 64) 8 x)
          (hNotLam : ¬ inSpan (S.slots.slotPtr 5 + ABI.accLamportsOffset) 8 x) :
          sPost.mem x = S.slots.sPre.mem x := by
        have hxF : inSlotFull (S.slots.slotPtr 5) (S.slots.acct ⟨5, by omega⟩).data.size x := hSz5.symm ▸ hx
        have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by
          unfold inSlotFull inSpanNat at hx
          omega
        have hNot1 : ¬ inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.totalBids) 8 x := fun hi =>
          slot_inSlotFull_disjoint S (i := 5) (j := 1) (by omega) (by omega) (by decide) (x := x) hxF (by
            unfold inSpan at hi
            unfold inSlotFull inSpanNat
            rw [hSz1]
            omega)
        have hNot2 : ¬ inSpan (dataPtr (S.slots.slotPtr 2) + BidOff.amount) 8 x := fun hi =>
          slot_inSlotFull_disjoint S (i := 5) (j := 2) (by omega) (by omega) (by decide) (x := x) hxF (by
            unfold inSpan at hi
            unfold inSlotFull inSpanNat
            rw [hSz2]
            omega)
        rw [hLogMem,
          mem_writeU64_outside_span _ _ _ _ (by
            rw [hSz2] at hI2
            omega) hNot2,
          mem_writeU64_outside_span _ _ _ _ (by
            rw [hSz1] at hI1
            omega) hNot1]
        have hC5 : sCpi.mem x = sRec.mem x := hCpiFr x hLo fun hFoot => by
          rcases hFoot with h4 | h5 | h4b | h5b
          · exact slot_inSlotFull_disjoint S (i := 5) (j := 4) (by omega) (by omega) (by decide) (x := x) hxF (by
              have hA : (dataPtr (S.slots.slotPtr 4) + 64).toNat = (dataPtr (S.slots.slotPtr 4)).toNat + 64 :=
                u64_add_ofNat_toNat_noWrap (k := 64) (by
                  rw [hSz4] at hI4
                  omega)
              unfold inSpan at h4
              unfold inSlotFull inSpanNat
              rw [hSz4]
              omega)
          · exact hNotAmt h5
          · exact slot_inSlotFull_disjoint S (i := 5) (j := 4) (by omega) (by omega) (by decide) (x := x) hxF (by
              have hA : (S.slots.slotPtr 4 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 4).toNat + 72 :=
                u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
              unfold inSpan at h4b
              unfold inSlotFull inSpanNat
              rw [hSz4]
              omega)
          · exact hNotLam h5b
        exact hC5.trans (hRecEqSlot0 (j := 5) (by omega) (by decide) x hxF)
      have hO72 : (S.slots.slotPtr 5 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 5).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      have hO64 : (dataPtr (S.slots.slotPtr 5) + 64).toNat = (dataPtr (S.slots.slotPtr 5)).toNat + 64 :=
        u64_add_ofNat_toNat_noWrap (k := 64) (by
          rw [hSz5] at hI5
          omega)
      have hDL5 : sPost.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = 165 := by
        have hO80 : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
          u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
        have hEq : sPost.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) =
            S.slots.sPre.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by omega) fun x hx => hEscMem x (by
            unfold inSpan at hx
            unfold inSlotFull inSpanNat
            omega) (fun hIn => by
            unfold inSpan at hx hIn
            omega) (fun hIn => by
            unfold inSpan at hx hIn
            omega)
        rw [hEq, (S.facts 5 (by omega)).dataLen, hSz5]
        rfl
      refine ⟨?_, hLam, by
        rw [← hK5]
        rfl, ?_⟩
      · change readPubkey sPost (ownerPtr (S.slots.slotPtr 5)) = _
        have hO40 : (ownerPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 40 :=
          u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
        have hEq : readPubkey sPost (ownerPtr (S.slots.slotPtr 5)) =
            readPubkey S.slots.sPre (ownerPtr (S.slots.slotPtr 5)) :=
          readPubkey_eq_of_memEqRange (a := ownerPtr (S.slots.slotPtr 5)) (by omega) fun x hx => hEscMem x (by
            unfold inSpan at hx
            have : (32 : UInt64).toNat = 32 := rfl
            unfold inSlotFull inSpanNat
            omega) (fun hIn => by
            unfold inSpan at hx hIn
            have : (32 : UInt64).toNat = 32 := rfl
            omega) (fun hIn => by
            unfold inSpan at hx hIn
            have : (32 : UInt64).toNat = 32 := rfl
            omega)
        exact hEq.trans ((S.facts 5 (by omega)).owner.trans (by rw [hA5]))
      · intro off hOff hNot
        change byteArrayRead (readByteArray sPost (dataPtr (S.slots.slotPtr 5))
          (sPost.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset)).toNat) off = _
        rw [hDL5]
        have h165 : (165 : UInt64).toNat = 165 := rfl
        rw [h165, byteArrayRead_readByteArray sPost (dataPtr (S.slots.slotPtr 5)) 165 off hOff]
        have hO := u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 5)) (k := off) (by
          rw [hSz5] at hI5
          omega)
        have hM : sPost.mem (dataPtr (S.slots.slotPtr 5) + UInt64.ofNat off) =
            S.slots.sPre.mem (dataPtr (S.slots.slotPtr 5) + UInt64.ofNat off) := hEscMem _ (by
          unfold inSlotFull inSpanNat
          omega) (fun hIn => by
          unfold inSpan at hIn
          omega) (fun hIn => by
          unfold inSpan at hIn
          omega)
        have hPre := (S.facts 5 (by omega)).readU8 (UInt64.ofNat off) (by
          rw [hSz5, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          exact hOff)
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hA5] at hPre
        exact hM.trans hPre

end Percolator.Reward.Proofs
