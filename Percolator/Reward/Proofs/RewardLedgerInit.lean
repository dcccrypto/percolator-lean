import Percolator.Reward.Audit.RewardLiveness
import Percolator.Reward.Proofs.RewardInit

/-!
# Percolator.Reward.Proofs.RewardLedgerInit

Genesis ledger extractor for Op 0 (`InitReward`) directly over REAL compiled
`Percolator.RewardModule.dispatch`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem bind_ok_rw {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s₁ : SvmState} {a : α}
    (hm : m s = .ok a s₁) : (m >>= f) s = f a s₁ := by
  show (match m s with | .ok x st => f x st | .err e st => .err e st) = f a s₁
  rw [hm]

private theorem require_ok_rw (c : Bool) (err : UInt64) (s : SvmState) (hc : c = true) :
    SolanaM.require c err s = .ok () s := by
  unfold SolanaM.require
  simp [hc, SolanaM.pure]

private theorem pubkeyCopy_outside {dst src : Ptr} {s s' : SvmState}
    (hd : dst.toNat + 32 ≤ 2 ^ 64)
    (h : pubkeyCopy dst src s = .ok () s') :
    ∀ x, ¬ inSpan dst 32 x → s'.mem x = s.mem x := by
  intro x hNot
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hd8 := u64_add_toNat_noWrap (a := dst) (b := 8) (by omega)
  have hd16 := u64_add_toNat_noWrap (a := dst) (b := 16) (by omega)
  have hd24 := u64_add_toNat_noWrap (a := dst) (b := 24) (by omega)
  rw [mem_writeU64_outside_span _ _ _ _ (by omega) (fun hi => hNot (by
      unfold inSpan at hi ⊢
      omega)),
    mem_writeU64_outside_span _ _ _ _ (by omega) (fun hi => hNot (by
      unfold inSpan at hi ⊢
      omega)),
    mem_writeU64_outside_span _ _ _ _ (by omega) (fun hi => hNot (by
      unfold inSpan at hi ⊢
      omega)),
    mem_writeU64_outside_span _ _ _ _ (by omega) (fun hi => hNot (by
      unfold inSpan at hi ⊢
      omega))]

private theorem init_tail_outside_cfg {cData : Ptr} {nAccs : Nat}
    {s2 s3 s4 s6 s7 s10 s11 tMint tProg : AccountView}
    {bump burnMode qDec tDec : UInt8} {mktId epSlots minBatch initRate : UInt64}
    {sPda sPost : SvmState} (hCfgHi : cData.toNat + 408 < 2 ^ 64)
    (hRun : (do
      CPI.zeroWords cData 0 (RewOff.size >>> 3)
      storeU32 cData RewOff.magic MAGIC_REWARD
      storeU8 cData RewOff.pdaBump bump
      storeU8 cData RewOff.burnMode burnMode
      storeU8 cData RewOff.quoteDecimals qDec
      storeU8 cData RewOff.targetDecimals tDec
      pubkeyCopy (cData + RewOff.percProg) (keyPtr s2)
      pubkeyCopy (cData + RewOff.dex) (keyPtr s3)
      pubkeyCopy (cData + RewOff.market) (keyPtr s4)
      storeU64 cData RewOff.marketId mktId
      pubkeyCopy (cData + RewOff.quoteMint) (keyPtr s6)
      pubkeyCopy (cData + RewOff.quoteVault) (keyPtr s7)
      pubkeyCopy (cData + RewOff.targetMint) (keyPtr tMint)
      pubkeyCopy (cData + RewOff.targetEscrow) (keyPtr s10)
      pubkeyCopy (cData + RewOff.targetTokProg) (keyPtr tProg)
      if burnMode == 1 then
        SolanaM.require (UInt64.ofNat nAccs >= 13) Err.notEnoughAccountKeys
        let burnSinkTok ← nextCursor s11
        AccountView.requireNonDup burnSinkTok PErr.aliasedAccounts
        checkInitializedTokAcc burnSinkTok tProg tMint s5
        SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr s10))) PErr.aliasedAccounts
        SolanaM.require (!(← pubkeyEq (keyPtr burnSinkTok) (keyPtr s7))) PErr.aliasedAccounts
        pubkeyCopy (cData + RewOff.burnSinkTok) (keyPtr burnSinkTok)
      storeU64 cData RewOff.epochSlots epSlots
      storeU64 cData RewOff.minBatchQuote minBatch
      storeU64 cData RewOff.reserveRateE6 initRate) sPda = .ok () sPost) :
    ∀ x : UInt64, ¬ inSpan cData 408 x → sPost.mem x = sPda.mem x := by
  intro x hNot
  have h408 : (408 : UInt64).toNat = 408 := rfl
  have hNotOff (o w : UInt64) (hFit : o.toNat + w.toNat ≤ 408) : ¬ inSpan (cData + o) w x := fun hIn => by
    have hO := u64_add_toNat_noWrap (a := cData) (b := o) (by omega)
    unfold inSpan at hIn
    exact hNot (by
      unfold inSpan
      omega)
  have hNotPk (o : UInt64) (hFit : o.toNat + 32 ≤ 408) : ¬ inSpanNat (cData + o) 32 x := fun hIn => by
    have hO := u64_add_toNat_noWrap (a := cData) (b := o) (by omega)
    unfold inSpanNat at hIn
    exact hNot (by
      unfold inSpan
      omega)
  have hNe1 (o : UInt64) (hFit : o.toNat < 408) : x ≠ cData + o := fun hEq => by
    have hO := u64_add_toNat_noWrap (a := cData) (b := o) (by omega)
    exact hNot (by
      unfold inSpan
      rw [hEq, hO]
      omega)
  have hTail3 {st : SvmState}
      (hT : (do
        storeU64 cData RewOff.epochSlots epSlots
        storeU64 cData RewOff.minBatchQuote minBatch
        storeU64 cData RewOff.reserveRateE6 initRate) st = .ok () sPost) :
      sPost.mem x = st.mem x := by
    rcases (bind_ok_iff ..).mp hT with ⟨_, _, h1, hT⟩
    cases h1
    rcases (bind_ok_iff ..).mp hT with ⟨_, _, h2, hT⟩
    cases h2
    cases hT
    have hO1 := u64_add_toNat_noWrap (a := cData) (b := RewOff.epochSlots) (by
      have : RewOff.epochSlots.toNat = 328 := rfl
      omega)
    have hO2 := u64_add_toNat_noWrap (a := cData) (b := RewOff.minBatchQuote) (by
      have : RewOff.minBatchQuote.toNat = 336 := rfl
      omega)
    have hO3 := u64_add_toNat_noWrap (a := cData) (b := RewOff.reserveRateE6) (by
      have : RewOff.reserveRateE6.toNat = 344 := rfl
      omega)
    have h328 : RewOff.epochSlots.toNat = 328 := rfl
    have h336 : RewOff.minBatchQuote.toNat = 336 := rfl
    have h344 : RewOff.reserveRateE6.toNat = 344 := rfl
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (hNotOff RewOff.reserveRateE6 8 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotOff RewOff.minBatchQuote 8 (by decide)),
      mem_writeU64_outside_span _ _ _ _ (by omega) (hNotOff RewOff.epochSlots 8 (by decide))]
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sZ, hZw, hRun⟩
  have hZwEq : sZ.mem x = sPda.mem x := by
    have hSpec := CPI.zeroWords_exact cData 0 (RewOff.size >>> 3) sPda sZ
      (show cData.toNat + (0 : UInt64).toNat + (RewOff.size >>> 3).toNat * 8 < 2 ^ 64 by
        change cData.toNat + 0 + 51 * 8 < 2 ^ 64
        omega) hZw
    exact hSpec.2.2 x (by
      unfold inSpan at hNot
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have h51 : (RewOff.size >>> 3).toNat = 51 := rfl
      by_cases hLt : x.toNat < cData.toNat
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h1, hRun⟩
  cases h1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h2, hRun⟩
  cases h2
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h3, hRun⟩
  cases h3
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h4, hRun⟩
  cases h4
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, h5, hRun⟩
  cases h5
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sP1, hP1, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sP2, hP2, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sP3, hP3, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hMkt, hRun⟩
  cases hMkt
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sP4, hP4, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sP5, hP5, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sP6, hP6, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sP7, hP7, hRun⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sP8, hP8, hRun⟩
  have hPostP8 : sPost.mem x = sP8.mem x := by
    by_cases hBm : (burnMode == 1) = true
    · simp only [hBm, ↓reduceIte] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
      rw [(rew_req_elim hR).2] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨sink, _, hNc, hRun⟩
      rw [nextCursor_state_eq hNc] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hNd, hRun⟩
      rw [((AccountView.requireNonDup_ok_iff ..).mp hNd).2] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hTok, hRun⟩
      rw [(checkInitializedTokAcc_spec hTok).1] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk1, hRun⟩
      rw [((pubkeyEq_ok_iff ..).mp hPk1).2] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR1, hRun⟩
      rw [(rew_req_elim hR1).2] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk2, hRun⟩
      rw [((pubkeyEq_ok_iff ..).mp hPk2).2] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR2, hRun⟩
      rw [(rew_req_elim hR2).2] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, sSink, hPS, hTail⟩
      have hOS : (cData + RewOff.burnSinkTok).toNat + 32 ≤ 2 ^ 64 := by
        have hO := u64_add_toNat_noWrap (a := cData) (b := RewOff.burnSinkTok) (by
          have : RewOff.burnSinkTok.toNat = 264 := rfl
          omega)
        have : RewOff.burnSinkTok.toNat = 264 := rfl
        omega
      exact (hTail3 hTail).trans (pubkeyCopy_outside hOS hPS x (hNotOff RewOff.burnSinkTok 32 (by decide)))
    · simp only [hBm, Bool.false_eq_true, ↓reduceIte] at hRun
      exact hTail3 hRun
  have hOMkt := u64_add_toNat_noWrap (a := cData) (b := RewOff.marketId) (by
    have : RewOff.marketId.toNat = 400 := rfl
    omega)
  have h400 : RewOff.marketId.toNat = 400 := rfl
  have hOMag : (cData + RewOff.magic).toNat = cData.toNat := by
    rw [show RewOff.magic = 0 from rfl, UInt64.add_zero]
  have hPkFit (o : UInt64) (ho : o.toNat + 32 ≤ 408) : (cData + o).toNat + 32 ≤ 2 ^ 64 := by
    have hO := u64_add_toNat_noWrap (a := cData) (b := o) (by omega)
    omega
  rw [hPostP8,
    pubkeyCopy_outside (hPkFit RewOff.targetTokProg (by decide)) hP8 x (hNotOff RewOff.targetTokProg 32 (by decide)),
    pubkeyCopy_outside (hPkFit RewOff.targetEscrow (by decide)) hP7 x (hNotOff RewOff.targetEscrow 32 (by decide)),
    pubkeyCopy_outside (hPkFit RewOff.targetMint (by decide)) hP6 x (hNotOff RewOff.targetMint 32 (by decide)),
    pubkeyCopy_outside (hPkFit RewOff.quoteVault (by decide)) hP5 x (hNotOff RewOff.quoteVault 32 (by decide)),
    pubkeyCopy_outside (hPkFit RewOff.quoteMint (by decide)) hP4 x (hNotOff RewOff.quoteMint 32 (by decide)),
    mem_writeU64_outside_span _ _ _ _ (by omega) (hNotOff RewOff.marketId 8 (by decide)),
    pubkeyCopy_outside (hPkFit RewOff.market (by decide)) hP3 x (hNotOff RewOff.market 32 (by decide)),
    pubkeyCopy_outside (hPkFit RewOff.dex (by decide)) hP2 x (hNotOff RewOff.dex 32 (by decide)),
    pubkeyCopy_outside (hPkFit RewOff.percProg (by decide)) hP1 x (hNotOff RewOff.percProg 32 (by decide)),
    mem_writeU8_ne _ _ _ _ (hNe1 RewOff.targetDecimals (by decide)),
    mem_writeU8_ne _ _ _ _ (hNe1 RewOff.quoteDecimals (by decide)),
    mem_writeU8_ne _ _ _ _ (hNe1 RewOff.burnMode (by decide)),
    mem_writeU8_ne _ _ _ _ (hNe1 RewOff.pdaBump (by decide)),
    mem_writeU32_outside_span _ _ _ _ (by omega) (hNotOff RewOff.magic 4 (by decide))]
  exact hZwEq

/-- Passing Op 0 (`InitReward`) establishes all genesis fields required for `RewardLedgerStrong`. -/
theorem initReward_genesis_ledger {c : Chain} {pid cfgKey : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hLive : RewardLive c ms)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 0)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hOk : rewardOk c pid ms sg ix = true) :
    ∃ cfg',
      (runReward c pid ms sg ix).accts cfgKey = some cfg' ∧
      cfg'.owner = pid ∧ cfg'.data.size = RewOff.size.toNat ∧
      rewMagic cfg'.data = MAGIC_REWARD ∧
      rewBurnMode cfg'.data ≤ 1 ∧ 1 ≤ rewMinBatch cfg'.data ∧
      MIN_RATE_E6 ≤ rewReserveRate cfg'.data ∧ rewReserveRate cfg'.data ≤ MAX_RATE_E6 ∧
      rewQuoteVault cfg'.data ≠ rewTargetEscrow cfg'.data ∧
      cfgKey ≠ rewQuoteVault cfg'.data ∧
      165 ≤ ((runReward c pid ms sg ix).acctOrEmpty (rewQuoteVault cfg'.data)).data.size ∧
      rewActiveQuote cfg'.data = 0 ∧ rewRolloverQuote cfg'.data = 0 ∧
      rewPendingClaims cfg'.data = 0 ∧
      (∀ k, k ≠ cfgKey → (runReward c pid ms sg ix).accts k = c.accts k) := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, rest, cfg', hMs, hIx28,
    _, _, _, _, hNe710, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hBmLe, _, _, hMin1, _, hRMin, hRMax, hCfgLk, hMag, _, hBmEq, _, _, _, _, _, hQVEq, _,
    hTEEq, _, _, hMinEq, hREq, _, hAct0, hRoll0, hPend0, _, hFrame⟩ :=
    initRewardBindsConfigAndPda_proved c pid ms sg ix hB hLive hPos hOp hOk
  have hCfgKeyEq : m0.key = cfgKey := by
    simp only [hMs, List.head?_cons, Option.map_some, Option.some.injEq] at hHead
    exact hHead
  subst hCfgKeyEq
  obtain ⟨sPost, hDisp⟩ := rewardOk_iff_ok.mp hOk
  have hv := hB.valid_input pid
  let s0 := serializeTx c ms sg ix pid
  let specs := txAccSpecs c ms sg
  let slot (k : Nat) : AccountView := accPtr ACC_MEM_LO specs k
  let ixPtr : Ptr := afterAccsPtr ACC_MEM_LO specs + 8
  let pidPtr : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
  have hLenS : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hB2 := hB.2.2
  have hIxLt : ix.size < 2 ^ 64 := by omega
  have hOpMem : s0.readU8 (ixPtr + 0) = 0 := (serializeTx_ix_byte c ms sg ix pid hB2 hPos).trans hOp
  have hPre := initReward_peel_prePda (s0 := s0) (nAccs := specs.length) (ixLen := ix.size)
    (slot := slot) (ixPtr := ixPtr) (pidPtr := pidPtr)
    hv.parseIxOnly_valid (fun h12 k k' hk hkk => by
      subst hkk
      exact hv.nextCursor_at (by
        dsimp only [specs] at h12
        omega)) hPos hIxLt hOpMem hDisp
  have hMs12 : 12 ≤ ms.length := by
    rw [hMs]
    simp
  have hNd0 : (specs[0]'(by
      rw [hLenS]
      omega)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk0
  have hNd7 : (specs[7]'(by
      rw [hLenS]
      omega)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by
      rw [hLenS]
      omega) hPre.hMk7
  have hAt0 : ms[0]'(by omega) = m0 := by simp only [hMs, List.getElem_cons_zero]
  have hAt7 : ms[7]'(by omega) = m7 := by simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
  have hNe07 : m0.key ≠ m7.key := fun hEq => by
    have hIdx := txAccSpecs_nonDup_unique c ms sg (by omega : 0 < ms.length) (by omega : 7 < ms.length)
      hNd0 hNd7 (by
        rw [hAt0, hAt7]
        exact hEq)
    omega
  have hI0 := serializeTx_slot_info c ms sg ix pid hB (j := 0) (by omega) hNd0
  have hI7 := serializeTx_slot_info c ms sg ix pid hB (j := 7) (by omega) hNd7
  have hSz0Pre : (c.acctOrEmpty m0.key).data.size = 408 := by
    have hEq := beq_iff_eq.mp hPre.hLen0B
    have hN := congrArg UInt64.toNat (hI0.2.2.2.2.2.2.1.symm.trans hEq)
    have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (hB.2.1 _ (List.getElem_mem (by omega : 0 < ms.length)))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, hAt0] at hN
    exact hN
  have hSz7Pre : 165 ≤ (c.acctOrEmpty m7.key).data.size := by
    have hLe := UInt64.le_iff_toNat_le.mp (hI7.2.2.2.2.2.2.1 ▸ hPre.hQVLen)
    have hLt := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (hB.2.1 _ (List.getElem_mem (by omega : 7 < ms.length)))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, hAt7] at hLe
    exact hLe
  have hOwn0Pre : (c.acctOrEmpty m0.key).owner = pid := by
    have hIxGe1 : UInt64.ofNat ix.size ≥ 1 := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
      exact hPos
    have hRun : handleInitReward ACC_MEM_LO s0 = .ok () sPost := by
      unfold Percolator.RewardModule.dispatch at hDisp
      rw [bind_ok_rw hv.parseIxOnly_valid] at hDisp
      dsimp only at hDisp
      rw [bind_ok_rw (require_ok_rw _ _ _ (decide_eq_true hIxGe1))] at hDisp
      have hLd : loadU8 ixPtr 0 s0 = .ok 0 s0 := by
        change SvmStep.ok (s0.readU8 (ixPtr + 0)) s0 = .ok 0 s0
        rw [hOpMem]
      rw [bind_ok_rw hLd] at hDisp
      exact hDisp
    unfold handleInitReward RewardModule.requireNonDup at hRun
    rw [bind_ok_rw hv.parseIxOnly_valid] at hRun
    dsimp only at hRun
    rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hReq12, hRun⟩
    rw [(rew_req_elim hReq12).2] at hRun
    have hNc : ∀ k, k < 11 → nextCursor (slot k) s0 = .ok (slot (k + 1)) s0 := fun k hk =>
      hv.nextCursor_at (by
        rw [hLenS]
        omega)
    rw [bind_ok_rw (hNc 0 (by decide)), bind_ok_rw (hNc 1 (by decide)),
      bind_ok_rw (hNc 2 (by decide)), bind_ok_rw (hNc 3 (by decide)),
      bind_ok_rw (hNc 4 (by decide)), bind_ok_rw (hNc 5 (by decide)),
      bind_ok_rw (hNc 6 (by decide)), bind_ok_rw (hNc 7 (by decide)),
      bind_ok_rw (hNc 8 (by decide)), bind_ok_rw (hNc 9 (by decide)),
      bind_ok_rw (hNc 10 (by decide))] at hRun
    have peelNd {k : Nat} {f : Unit → SolanaM Unit}
        (h : (AccountView.requireNonDup (slot k) PErr.aliasedAccounts >>= f) s0 = .ok () sPost) :
        f () s0 = .ok () sPost := by
      rcases (bind_ok_iff ..).mp h with ⟨_, _, hNd, hf⟩
      rw [((AccountView.requireNonDup_ok_iff _ _ _ _).mp hNd).2] at hf
      exact hf
    have hRun := peelNd (peelNd (peelNd (peelNd (peelNd (peelNd (peelNd (peelNd hRun)))))))
    rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
    cases hL
    rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
    rw [(rew_req_elim hR).2] at hRun
    rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hL, hRun⟩
    cases hL
    rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, hRun⟩
    rw [(rew_req_elim hR).2] at hRun
    rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hPk, hRun⟩
    obtain ⟨hB0, hSt0⟩ := (pubkeyEq_ok_iff ..).mp hPk
    rw [hSt0] at hRun
    rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hR, _⟩
    have hEq := of_decide_eq_true (hB0.symm.trans (rew_req_elim hR).1)
    have hO0 : readPubkey s0 (ownerPtr (slot 0)) = (c.acctOrEmpty m0.key).owner := by
      have h := hI0.2.2.2.2.1
      rw [hAt0] at h
      exact h
    have hPid : readPubkey s0 pidPtr = pid := serializeTx_progId_eq c ms sg ix pid hB
    rw [hO0, hPid] at hEq
    exact hEq
  have hCommitEq := runReward_of_ok hDisp
  have hWr0 : metaIsWritable ms m0.key = true := by
    have h := (serializeTx_isWritable_iff c ms sg ix pid hB (by omega : 0 < ms.length) hNd0).mp
      (bne_iff_ne.mp hPre.hWr0B)
    rw [hAt0] at h
    exact h
  have hS0Lo : ACC_MEM_LO.toNat ≤ (slot 0).toNat := hI0.1
  have hS0Hi : (slot 0).toNat + 88 + (c.acctOrEmpty (ms[0]'(by omega)).key).data.size < 2 ^ 64 := by
    have h := hI0.2.1
    change (slot 0).toNat + 88 + (c.acctOrEmpty (ms[0]'(by omega)).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at h
    omega
  have hD0 : (dataPtr (slot 0)).toNat = (slot 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hPostOut0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (dataPtr (slot 0)) 408 x → sPost.mem x = s0.mem x := by
    have hNd5 : (specs[5]'(by
        rw [hLenS]
        omega)).isDup = false :=
      nonDup_of_marker_on_validInput hv (by
        rw [hLenS]
        omega) hPre.hMk5
    have hI5 := serializeTx_slot_info c ms sg ix pid hB (j := 5) (by omega) hNd5
    have hS5Bnd : ACC_MEM_LO.toNat ≤ (slot 5).toNat ∧ (slot 5).toNat + 88 < 2 ^ 64 := by
      have h1 := hI5.1
      have h2 := hI5.2.1
      dsimp only [slot, specs]
      omega
    have hPidBounds : ACC_MEM_LO.toNat ≤ pidPtr.toNat ∧ pidPtr.toNat + 32 ≤ 2 ^ 64 := by
      have hAft : (afterAccsPtr ACC_MEM_LO specs).toNat =
          ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := hv.accPtr_toNat (Nat.le_refl _)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hIx8 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat =
          ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
        rw [u64_add_toNat_noWrap (by
          rw [hAft, h8]
          omega), hAft, h8]
      have hP : pidPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size := by
        dsimp only [pidPtr]
        rw [u64_add_ofNat_toNat_noWrap (by omega), hIx8]
      omega
    obtain ⟨qDec, tDec, tMintLen, hRunPda⟩ := hPre.hRunPda
    have h8Eq : (UInt64.ofNat 8 : UInt64) = 8 := rfl
    obtain ⟨sPda, _, _, hPdaAbove, _, _, _, _, hRun⟩ :=
      initReward_peel_postPda (by rfl)
        (by
          have hK := u64_add_ofNat_toNat_noWrap (a := slot 0) (k := 8) (by omega)
          rw [h8Eq] at hK
          change ACC_MEM_LO.toNat ≤ (slot 0 + 8).toNat
          omega)
        (by
          have hK := u64_add_ofNat_toNat_noWrap (a := slot 0) (k := 8) (by omega)
          rw [h8Eq] at hK
          change (slot 0 + 8).toNat + 32 ≤ 2 ^ 64
          omega)
        (by
          have hK := u64_add_ofNat_toNat_noWrap (a := slot 5) (k := 8) (by omega)
          rw [h8Eq] at hK
          change ACC_MEM_LO.toNat ≤ (slot 5 + 8).toNat
          omega)
        (by
          have hK := u64_add_ofNat_toNat_noWrap (a := slot 5) (k := 8) (by omega)
          rw [h8Eq] at hK
          change (slot 5 + 8).toNat + 32 ≤ 2 ^ 64
          omega)
        hPidBounds.1 hPidBounds.2 hRunPda
    have hCfgHi : (dataPtr (slot 0)).toNat + 408 < 2 ^ 64 := by
      rw [hAt0] at hS0Hi
      omega
    have hOut := init_tail_outside_cfg hCfgHi hRun
    intro x hLo hNot
    exact (hOut x hNot).trans (hPdaAbove x hLo)
  have hHdr0 : ∀ x, inSpanNat (slot 0) 88 x → sPost.mem x = s0.mem x := fun x hx => by
    unfold inSpanNat at hx
    exact hPostOut0 x (by omega) fun hIn => by
      unfold inSpan at hIn
      have : (408 : UInt64).toNat = 408 := rfl
      omega
  have hCfgCommit := commitTx_writable_at_slot c ms sg sPost hWr0 (j := 0) (by omega)
    (by simp [hMs]) hNd0
  have hCfgEq : cfg' = readChainAcctFromSlot sPost m0.key (slot 0) (c.acctOrEmpty m0.key).executable := by
    rw [hCommitEq] at hCfgLk
    rw [hCfgLk] at hCfgCommit
    dsimp only at hCfgCommit
    split at hCfgCommit
    · cases hCfgCommit
    · exact Option.some.inj hCfgCommit
  have hCfgOwn : cfg'.owner = pid := by
    rw [hCfgEq]
    change readPubkey sPost (ownerPtr (slot 0)) = pid
    have hO0 : (ownerPtr (slot 0)).toNat = (slot 0).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    have hEq := readPubkey_eq_of_mem_agree (s1 := sPost) (s2 := s0) (p := ownerPtr (slot 0))
      (by omega) fun x hx => hHdr0 x (by
        unfold inSpanNat at hx ⊢
        omega)
    rw [hEq, hI0.2.2.2.2.1, hAt0]
    exact hOwn0Pre
  have hCfgSz : cfg'.data.size = RewOff.size.toNat := by
    rw [hCfgEq]
    change (readByteArray sPost (dataPtr (slot 0))
      (sPost.readU64 (slot 0 + ABI.accDataLenOffset)).toNat).size = RewOff.size.toNat
    rw [readByteArray_size]
    have hDL : (slot 0 + ABI.accDataLenOffset).toNat = (slot 0).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have hEq : sPost.readU64 (slot 0 + ABI.accDataLenOffset) = s0.readU64 (slot 0 + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => hHdr0 x (by
        unfold inSpan at hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        unfold inSpanNat
        omega)
    rw [hEq, hI0.2.2.2.2.2.2.1, hAt0, hSz0Pre]
    decide
  have hQVSzPost : 165 ≤ ((runReward c pid ms sg ix).acctOrEmpty (rewQuoteVault cfg'.data)).data.size := by
    rw [hQVEq]
    unfold Chain.acctOrEmpty
    rw [hFrame m7.key hNe07.symm]
    exact hSz7Pre
  refine ⟨cfg', hCfgLk, hCfgOwn, hCfgSz, hMag, hBmEq ▸ hBmLe, hMinEq ▸ hMin1,
    hREq ▸ hRMin, hREq ▸ hRMax, hQVEq.symm ▸ hTEEq.symm ▸ hNe710, hQVEq.symm ▸ hNe07,
    hQVSzPost, hAct0, hRoll0, hPend0, hFrame⟩

end Percolator.Reward.Proofs
