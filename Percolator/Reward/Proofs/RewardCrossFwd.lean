import Percolator.Reward.Proofs.RewardCrossStep
import Percolator.Reward.Proofs.RewardFwdUtil
import Percolator.Reward.Proofs.RewardLedgerStart
import Percolator.Core.Proofs.BufferAndInsSafety

/-!
# Percolator.Reward.Proofs.RewardCrossFwd

Part 1 of `FeeFundedStartEpochViaCore` (composing `Percolator.Core.Proofs.claimRewardBooksAndAuth_proved`
with `RewardLedger`) plus active-market `startEpochTail` forward liveness (`startEpochTail_active_ok`),
reusing `startEpochTail_terminal_succeeds` and `startEpochTail_ledger_writes`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Verify.TypedRewardModuleSpecs

private theorem acctOrEmpty_some {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  simp [Chain.acctOrEmpty, h]

/-! ### 1. Part 1: Core Audit `ClaimRewardBooksAndAuth` -> `RewardLedger` Funding & Preservation -/

theorem feeFundedStartEpochViaCore_part1 :
    ∀ c rewPid corePid cfgKey tracked cfg0 dex mkt rewAuth qMint dexVault sg ix,
      let qv := rewQuoteVault cfg0.data
      let ms := claimRewardMetas dex mkt rewAuth qMint dexVault qv
      let c1 := runCore c corePid ms sg ix
      RewardLedger c rewPid cfgKey tracked →
      c.accts cfgKey = some cfg0 →
      LocalTxSetup c ms sg ix corePid →
      VaultLive c ms → corePid ≠ splToken2022ProgId →
      0 < ix.size → byteArrayRead ix 0 = IxOp.claimReward →
      coreOk c corePid ms sg ix = true →
      qv ≠ cfgKey → dex ≠ cfgKey → mkt ≠ cfgKey → dexVault ≠ cfgKey →
      dex ∉ tracked.map TrackedEpoch.epKey →
      mkt ∉ tracked.map TrackedEpoch.epKey →
      dexVault ∉ tracked.map TrackedEpoch.epKey →
      (∀ te ∈ tracked, dex ∉ te.liveRecs ∧ mkt ∉ te.liveRecs ∧ dexVault ∉ te.liveRecs) →
      (∀ k a, (k = dex ∨ k = mkt ∨ k = dexVault) → c1.accts k = some a →
        a.owner = rewPid → a.data.size = BidOff.size.toNat → bidMagic a.data = MAGIC_BID →
        bidCfg a.data ≠ cfgKey) →
      (∀ a, c1.accts qv = some a →
        a.owner = rewPid → a.data.size = BidOff.size.toNat → bidMagic a.data = MAGIC_BID →
        bidCfg a.data ≠ cfgKey) →
      let amt :=
        let req := byteArrayReadU64 ix 1
        if req == 0 then (Market.readBytes (c.acctOrEmpty mkt).data).rewardAccrued else req
      let d0 := Dex.readBytes (c.acctOrEmpty dex).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt).data
      0 < amt ∧ m0.rewardRecipient = rewAuth ∧ rewAuth ∈ sg ∧ amt ≤ m0.rewardAccrued ∧
      (∃ d' m' dv' qv',
        c1.accts dex = some d' ∧
        Dex.readBytes d'.data =
          { d0 with vaultBalance := d0.vaultBalance - amt, totalRewards := d0.totalRewards - amt } ∧
        (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
        c1.accts mkt = some m' ∧
        Market.readBytes m'.data = { m0 with rewardAccrued := m0.rewardAccrued - amt } ∧
        c1.accts dexVault = some dv' ∧
        dv'.splAmount = (c.acctOrEmpty dexVault).splAmount - amt ∧
        c1.accts qv = some qv' ∧
        (c.acctOrEmpty qv).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
        qv'.splAmount = (c.acctOrEmpty qv).splAmount + amt) ∧
      RewardLedger c1 rewPid cfgKey tracked ∧
      (rewActiveQuote cfg0.data).toNat + (rewRolloverQuote cfg0.data).toNat +
        (rewPendingClaims cfg0.data).toNat + amt.toNat ≤ (c1.acctOrEmpty qv).splAmount.toNat := by
  intro c rewPid corePid cfgKey tracked cfg0 dex mkt rewAuth qMint dexVault sg ix qv ms c1
    hLed hCfg0 S hLive hNe22 hPos hOp hOk hQvNe hDexNe hMktNe hDvNe
    hDexEp hMktEp hDvEp hNotRec hNoBidCore hNoBidQv amt d0 m0
  obtain ⟨mDex, mMkt, mAuth, mDst, mMint, mVlt, mTok, rest, d', m', hMsEq,
    hAmtPos, ⟨_, _, hRecEq, hAmtLeM⟩, hAuthSg, _, _, _, hDexLk', hDexRd', hSolv',
    hMktLk', hMktRd', hFr4, hV1⟩ :=
    Percolator.Core.Proofs.claimRewardBooksAndAuth_proved.1 c corePid ms sg ix S hLive hNe22 hPos hOp hOk
  simp only [ms, claimRewardMetas, rewardVaultMs, List.cons.injEq] at hMsEq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMsEq
  obtain ⟨_, ⟨⟨dv', hDvLk', _, hDvSpl'⟩, ⟨qv', hQvLk', hQvNw, hQvSpl'⟩⟩, hFrExact⟩ := hV1 rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hDvLk' hDvSpl' hQvLk' hQvNw hQvSpl' hFrExact
  rcases hLed with ⟨cfg0', hCfg0', hCfgOwn, hCfgSz, hMag, hBm, hMin, hRLo, hRHi, hQVNeTE, hSolv0,
    hNdEp, hCfgNotEp, hQVNotEp, hNotRec0, hEpOk, hActEx, hPendSum, hCov⟩
  cases hCfg0.symm.trans hCfg0'
  have hCfg1 : c1.accts cfgKey = some cfg0 :=
    hFrExact cfgKey cfg0 hDexNe.symm hMktNe.symm hDvNe.symm hQvNe.symm hCfg0
  have hQvSplNat : (c1.acctOrEmpty qv).splAmount.toNat =
      (c.acctOrEmpty qv).splAmount.toNat + amt.toNat := by
    rw [acctOrEmpty_some hQvLk', hQvSpl', u64_add_toNat_noWrap hQvNw]
  have hEpAcEq (te : TrackedEpoch) (hTe : te ∈ tracked) :
      c1.accts te.epKey = c.accts te.epKey := by
    obtain ⟨ep0, hEpLk, _⟩ := hEpOk te hTe
    have hMem : te.epKey ∈ tracked.map TrackedEpoch.epKey := List.mem_map.mpr ⟨te, hTe, rfl⟩
    have h1 : te.epKey ≠ dex := fun h => hDexEp (by
      rw [← h]
      exact hMem)
    have h2 : te.epKey ≠ mkt := fun h => hMktEp (by
      rw [← h]
      exact hMem)
    have h3 : te.epKey ≠ dexVault := fun h => hDvEp (by
      rw [← h]
      exact hMem)
    have h4 : te.epKey ≠ qv := fun h => hQVNotEp (by
      change te.epKey = rewQuoteVault cfg0.data at h
      rw [← h]
      exact hMem)
    rw [hEpLk]
    exact hFrExact te.epKey ep0 h1 h2 h3 h4 hEpLk
  have hRecAcEq (te : TrackedEpoch) (hTe : te ∈ tracked) (rk : Pubkey) (hRk : rk ∈ te.liveRecs) :
      c1.accts rk = c.accts rk := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hRecs, _⟩ := hEpOk te hTe
    obtain ⟨r0, hRLk, _⟩ := hRecs rk hRk
    obtain ⟨h1, h2, h3⟩ := hNotRec te hTe
    obtain ⟨_, h4⟩ := hNotRec0 te hTe
    have hn1 : rk ≠ dex := fun h => h1 (by
      rw [← h]
      exact hRk)
    have hn2 : rk ≠ mkt := fun h => h2 (by
      rw [← h]
      exact hRk)
    have hn3 : rk ≠ dexVault := fun h => h3 (by
      rw [← h]
      exact hRk)
    have hn4 : rk ≠ qv := fun h => h4 (by
      change rk = rewQuoteVault cfg0.data at h
      rw [← h]
      exact hRk)
    rw [hRLk]
    exact hFrExact rk r0 hn1 hn2 hn3 hn4 hRLk
  have hLed1 : RewardLedger c1 rewPid cfgKey tracked := by
    refine ⟨cfg0, hCfg1, hCfgOwn, hCfgSz, hMag, hBm, hMin, hRLo, hRHi, hQVNeTE, ?_,
      hNdEp, hCfgNotEp, hQVNotEp, hNotRec0, ?_, ?_, ?_, ?_⟩
    · change (rewActiveQuote cfg0.data).toNat + (rewRolloverQuote cfg0.data).toNat +
        (rewPendingClaims cfg0.data).toNat ≤ (c1.acctOrEmpty qv).splAmount.toNat
      rw [hQvSplNat]
      change (rewActiveQuote cfg0.data).toNat + (rewRolloverQuote cfg0.data).toNat +
        (rewPendingClaims cfg0.data).toNat ≤ (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount.toNat + amt.toNat
      omega
    · intro te hTe
      obtain ⟨ep0, hEpLk, hEpOwn, hEpSz, hEpMag, hEpCfg, hEpSet, hEpCb, hEpTbVb, hNdR,
        hRecs, hRSum, hSet1, hSet0⟩ := hEpOk te hTe
      have hRecOrEq : ∀ rk ∈ te.liveRecs, c1.acctOrEmpty rk = c.acctOrEmpty rk := fun rk hRk => by
        simp [Chain.acctOrEmpty, hRecAcEq te hTe rk hRk]
      refine ⟨ep0, (hEpAcEq te hTe).trans hEpLk, hEpOwn, hEpSz, hEpMag, hEpCfg, hEpSet, hEpCb,
        hEpTbVb, hNdR, ?_, ?_, ?_, hSet0⟩
      · intro rk hRk
        obtain ⟨r0, hRLk, hRest⟩ := hRecs rk hRk
        exact ⟨r0, (hRecAcEq te hTe rk hRk).trans hRLk, hRest⟩
      · have hMap : te.liveRecs.map (fun rk => (bidAmount (c1.acctOrEmpty rk).data).toNat) =
            te.liveRecs.map (fun rk => (bidAmount (c.acctOrEmpty rk).data).toNat) :=
          List.map_congr_left fun rk hRk => by rw [hRecOrEq rk hRk]
        rw [hMap]
        exact hRSum
      · intro hS1
        have hMap : te.liveRecs.map (fun rk =>
            batchPayoutNat (epQuotePot ep0.data).toNat (bidAmount (c1.acctOrEmpty rk).data).toNat
              (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat) =
          te.liveRecs.map (fun rk =>
            batchPayoutNat (epQuotePot ep0.data).toNat (bidAmount (c.acctOrEmpty rk).data).toNat
              (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat) :=
          List.map_congr_left fun rk hRk => by rw [hRecOrEq rk hRk]
        rw [hMap]
        exact hSet1 hS1
    · intro hPosA
      obtain ⟨te, hTe, hEqEp, hS0⟩ := hActEx hPosA
      exact ⟨te, hTe, hEqEp, by
        have hOr : c1.acctOrEmpty te.epKey = c.acctOrEmpty te.epKey := by
          simp [Chain.acctOrEmpty, hEpAcEq te hTe]
        rw [hOr]
        exact hS0⟩
    · have hMap : tracked.map (fun te =>
          let e0 := (c1.acctOrEmpty te.epKey).data
          if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) =
        tracked.map (fun te =>
          let e0 := (c.acctOrEmpty te.epKey).data
          if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) :=
        List.map_congr_left fun te hTe => by
          have hOr : c1.acctOrEmpty te.epKey = c.acctOrEmpty te.epKey := by
            simp [Chain.acctOrEmpty, hEpAcEq te hTe]
          rw [hOr]
      rw [hMap]
      exact hPendSum
    · intro k r0 hLk1 hOwn hSz hBMag hBCfg
      by_cases hCore : k = dex ∨ k = mkt ∨ k = dexVault
      · exact absurd hBCfg (hNoBidCore k r0 hCore hLk1 hOwn hSz hBMag)
      · by_cases hQv : k = qv
        · subst hQv
          exact absurd hBCfg (hNoBidQv r0 hLk1 hOwn hSz hBMag)
        · have hk1 : k ≠ dex := fun h => hCore (Or.inl h)
          have hk2 : k ≠ mkt := fun h => hCore (Or.inr (Or.inl h))
          have hk3 : k ≠ dexVault := fun h => hCore (Or.inr (Or.inr h))
          cases hLk0 : c.accts k with
          | none =>
            have hZero := (hFr4.2 k hk1 hk2 hk3 hQv hLk0 r0 hLk1).2
            rw [hZero] at hSz
            exact absurd hSz (by decide)
          | some a0 =>
            have hEqA : c1.accts k = some a0 := hFrExact k a0 hk1 hk2 hk3 hQv hLk0
            cases hLk1.symm.trans hEqA
            exact hCov k r0 hLk0 hOwn hSz hBMag hBCfg
  exact ⟨hAmtPos, hRecEq, hAuthSg, hAmtLeM,
    ⟨d', m', dv', qv', hDexLk', hDexRd', hSolv', hMktLk', hMktRd', hDvLk', hDvSpl',
      hQvLk', hQvNw, hQvSpl'⟩,
    hLed1, by
      rw [hQvSplNat]
      change (rewActiveQuote cfg0.data).toNat + (rewRolloverQuote cfg0.data).toNat +
        (rewPendingClaims cfg0.data).toNat + amt.toNat ≤
        (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount.toNat + amt.toNat
      omega⟩

/-! ### 2. Active-Market `startEpochTail` Forward Liveness (`totalPot ≠ 1` + `totalPot = 1`) -/

private theorem zeroWords_ok (base : Ptr) :
    ∀ (n : Nat) (off nw : UInt64) (s : SvmState), nw.toNat = n →
      ∃ s', CPI.zeroWords base off nw s = .ok () s'
  | 0, off, nw, s, hn => by
    have h0 : nw = 0 := UInt64.toNat_inj.mp hn
    subst h0
    refine ⟨s, ?_⟩
    unfold CPI.zeroWords
    rfl
  | n + 1, off, nw, s, hn => by
    have hNe : (nw == 0) = false := beq_false_of_ne (fun h => by
      subst h
      exact Nat.succ_ne_zero n hn.symm)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (nw - 1).toNat = n := by
      rw [UInt64.toNat_sub_of_le nw 1 (UInt64.le_iff_toNat_le.mpr (by omega)), hn, h1]
      omega
    obtain ⟨s', hRec⟩ := zeroWords_ok base n (off + 8) (nw - 1) (s.writeU64 (base + off) 0) hSub
    refine ⟨s', ?_⟩
    rw [CPI.zeroWords]
    simp only [hNe, Bool.false_eq_true]
    exact hRec

private theorem pubkeyCopy_ok (dst src : Ptr) (s : SvmState) :
    ∃ s', pubkeyCopy dst src s = .ok () s' := by
  unfold pubkeyCopy
  exact ⟨_, rfl⟩

/-- Constructive active-market (`mktTerminal = false`) forward liveness for `startEpochTail`. -/
theorem startEpochTail_active_ok (cfg ep : AccountView) (pulled : UInt64) (s0 : SvmState)
    (hF : StartEpochFrame cfg ep s0)
    (hPotNW : (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + pulled.toNat < 2 ^ 64)
    (hMin1 : 1 ≤ s0.readU64 (dataPtr cfg + RewOff.minBatchQuote))
    (hGeMin : s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ≤
      s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled)
    (hRLo : MIN_RATE_E6 ≤ s0.readU64 (dataPtr cfg + RewOff.reserveRateE6))
    (hRHi : s0.readU64 (dataPtr cfg + RewOff.reserveRateE6) ≤ MAX_RATE_E6) :
    ∃ s', startEpochTail cfg ep false pulled s0 = .ok () s' := by
  let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
  let resRate := s0.readU64 (dataPtr cfg + RewOff.reserveRateE6)
  have hMin1N : 1 ≤ (s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)).toNat :=
    UInt64.le_iff_toNat_le.mp hMin1
  have hGeMinN : (s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)).toNat ≤ totalPot.toNat :=
    UInt64.le_iff_toNat_le.mp hGeMin
  have h0V : (0 : UInt64).toNat = 0 := rfl
  have hTotPos : 0 < totalPot := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have hRLoN : MIN_RATE_E6.toNat ≤ resRate.toNat := UInt64.le_iff_toNat_le.mp hRLo
  have hRHiN : resRate.toNat ≤ MAX_RATE_E6.toNat := UInt64.le_iff_toNat_le.mp hRHi
  have hMinRateN : MIN_RATE_E6.toNat = 1000 := rfl
  have hMaxRateN : MAX_RATE_E6.toNat = 1_000_000_000_000 := rfl
  have hPosScaleN : POS_SCALE.toNat = 1_000_000 := rfl
  have hMaxVbN : MAX_VIRT_BIDS.toNat = 0x3FFFFFFFFFFFFFFF := rfl
  by_cases hNe1 : totalPot ≠ 1
  · obtain ⟨s', hTerm, _⟩ := startEpochTail_terminal_succeeds cfg ep pulled s0 hF hPotNW hTotPos
      (fun _ => ⟨by
        change 1 ≤ resRate.toNat
        omega, hRHi⟩)
    refine ⟨s', ?_⟩
    have hNotLt : decide (totalPot < s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)) = false :=
      decide_eq_false (UInt64.not_lt.mpr hGeMin)
    have hNe1B : (totalPot == 1) = false := beq_false_of_ne hNe1
    have hEq : startEpochTail cfg ep false pulled s0 = startEpochTail cfg ep true pulled s0 := by
      unfold startEpochTail
      have hAdd := checkedAdd64_succeeds (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)) pulled s0 hPotNW
      have hReq1 : SolanaM.require (decide (s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ≤ totalPot) ||
          (false && decide (0 < totalPot))) RErr.belowMinBatch s0 = .ok () s0 :=
        require_succeeds _ _ _ (by simp [totalPot, hGeMin])
      have hReq2 : SolanaM.require (decide (s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ≤ totalPot) ||
          (true && decide (0 < totalPot))) RErr.belowMinBatch s0 = .ok () s0 :=
        require_succeeds _ _ _ (by simp [totalPot, hGeMin])
      change (loadU64 (dataPtr cfg) RewOff.rolloverQuote >>= _) s0 =
        (loadU64 (dataPtr cfg) RewOff.rolloverQuote >>= _) s0
      rw [bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.rolloverQuote s0 = .ok _ s0),
        bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.rolloverQuote s0 = .ok _ s0),
        bind_ok hAdd, bind_ok hAdd,
        bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.minBatchQuote s0 = .ok _ s0),
        bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.minBatchQuote s0 = .ok _ s0),
        bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.reserveRateE6 s0 = .ok _ s0),
        bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.reserveRateE6 s0 = .ok _ s0),
        bind_ok hReq1, bind_ok hReq2]
      dsimp only [totalPot] at hNotLt hNe1B
      simp only [hNotLt, hNe1B, Bool.false_or, Bool.and_false]
    rw [hEq]
    exact hTerm
  · have hEq1 : totalPot = 1 := Classical.byContradiction hNe1
    have hRNe0 : resRate ≠ 0 := fun h => by
      rw [h] at hRLoN
      exact absurd hRLoN (by decide)
    have hQ : (MAX_VIRT_BIDS / resRate).toNat = MAX_VIRT_BIDS.toNat / resRate.toNat :=
      UInt64.toNat_div ..
    have hQGe : 1000 ≤ (MAX_VIRT_BIDS / resRate).toNat := by
      rw [hQ, hMaxVbN]
      have h1 : 1000 * resRate.toNat ≤ 0x3FFFFFFFFFFFFFFF := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have hMaxPot : ∃ maxPot, maxEpochPotU64 resRate s0 = .ok maxPot s0 ∧ 1 ≤ maxPot := by
      unfold maxEpochPotU64
      have hR0F : (resRate == 0) = false := beq_false_of_ne hRNe0
      simp only [hR0F, Bool.false_eq_true, ↓reduceIte]
      by_cases hGt : (0xFFFFFFFFFFFFFFFF : UInt64) / POS_SCALE < MAX_VIRT_BIDS / resRate
      · rw [ite_eq_left hGt]
        exact ⟨0xFFFFFFFFFFFFFFFF, rfl, by decide⟩
      · rw [ite_eq_right hGt]
        have hQLe : (MAX_VIRT_BIDS / resRate).toNat ≤ ((0xFFFFFFFFFFFFFFFF : UInt64) / POS_SCALE).toNat :=
          Nat.le_of_not_lt fun h => hGt (UInt64.lt_iff_toNat_lt.mpr h)
        have hDivC : ((0xFFFFFFFFFFFFFFFF : UInt64) / POS_SCALE).toNat = 18446744073709 := by decide
        have hRemLt : (MAX_VIRT_BIDS % resRate).toNat < resRate.toNat := by
          rw [UInt64.toNat_mod]
          exact Nat.mod_lt _ (by omega)
        have hFlLt : floorMulDiv (MAX_VIRT_BIDS % resRate).toNat POS_SCALE.toNat resRate.toNat < 1_000_000 := by
          unfold floorMulDiv
          rw [hPosScaleN, Nat.div_lt_iff_lt_mul (by omega)]
          have h1 := Nat.mul_lt_mul_of_pos_right hRemLt (by omega : 0 < 1_000_000)
          omega
        obtain ⟨frac, sF, hMdOk, hFrEq, _, _, _, _⟩ :=
          mulDiv64_succeeds_full (MAX_VIRT_BIDS % resRate) POS_SCALE resRate s0 hRNe0 (by omega)
            (hF.hSp.mono (by decide))
        have hSF : sF = s0 := ((Math.mulDiv64_ok_iff ..).mp hMdOk).2.2
        subst hSF
        have hQMul : (MAX_VIRT_BIDS / resRate * POS_SCALE).toNat =
            (MAX_VIRT_BIDS / resRate).toNat * 1_000_000 := by
          rw [UInt64.toNat_mul, hPosScaleN, Nat.mod_eq_of_lt (by omega)]
        have hAddNW : (MAX_VIRT_BIDS / resRate * POS_SCALE).toNat + frac.toNat < 2 ^ 64 := by
          rw [hQMul]
          by_cases hR250 : resRate.toNat ≤ 250_000
          · have hRGe : 250_000 ≤ resRate.toNat := Classical.byContradiction fun hLt => by
              have hLe249 : resRate.toNat ≤ 249_999 := by omega
              have hBig : 18_446_744_073_710 * resRate.toNat ≤ MAX_VIRT_BIDS.toNat := by omega
              have hDivBig := (Nat.le_div_iff_mul_le (by omega)).mpr hBig
              rw [hQ] at hQLe
              omega
            have hREq : resRate = 250_000 := UInt64.toNat_inj.mp (by
              change resRate.toNat = 250_000
              omega)
            rw [hREq] at hFrEq ⊢
            have hModV : (MAX_VIRT_BIDS % (250_000 : UInt64)).toNat = 137_903 := by decide
            have hDivV : (MAX_VIRT_BIDS / (250_000 : UInt64)).toNat = 18_446_744_073_709 := by decide
            rw [hModV, hPosScaleN] at hFrEq
            rw [hDivV, hFrEq]
            decide
          · have hRGe : 250_001 ≤ resRate.toNat := by omega
            have hQSmall : (MAX_VIRT_BIDS / resRate).toNat ≤ 18_446_744_073_708 := by
              rw [hQ]
              exact Nat.div_le_of_le_mul (by omega)
            omega
        refine ⟨MAX_VIRT_BIDS / resRate * POS_SCALE + frac, ?_, ?_⟩
        · rw [bind_ok hMdOk]
          exact checkedAdd64_succeeds _ _ _ hAddNW
        · exact UInt64.le_iff_toNat_le.mpr (by
            rw [u64_add_toNat_noWrap hAddNW, hQMul]
            change 1 ≤ _
            omega)
    obtain ⟨maxPot, hMaxOk, hMp1⟩ := hMaxPot
    have hCeilLe : ceilMulDiv (1 : UInt64).toNat resRate.toNat POS_SCALE.toNat ≤ MAX_VIRT_BIDS.toNat := by
      unfold ceilMulDiv MathSpecs.ceilDiv
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.one_mul, hPosScaleN, hMaxVbN]
      omega
    obtain ⟨vb, sVB, hCeilOk, hVbEq, _, hStVB, hMemVB, hSlVB⟩ :=
      mulDiv64Ceil_succeeds_full 1 resRate POS_SCALE s0 (by decide) (by omega) (hF.hSp.mono (by decide))
    have ⟨_, _, hSpEqVB, _⟩ :=
      Math.mulDiv64Ceil_ok_spec 1 resRate POS_SCALE vb s0 sVB (hF.hSp.mono (by decide)).1 hCeilOk
    have hVbOk : computeVirtBidsU64 1 resRate s0 = .ok vb sVB := by
      unfold computeVirtBidsU64
      have hVbLe : vb ≤ MAX_VIRT_BIDS := UInt64.le_iff_toNat_le.mpr (by omega)
      by_cases hGt : POS_SCALE < resRate
      · rw [ite_eq_left hGt]
        have hDiv0 : (1 : UInt64) / POS_SCALE = 0 := by decide
        rw [hDiv0, bind_ok (require_succeeds _ _ _ (by
          simp only [decide_eq_true_eq]
          exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)))]
        dsimp only
        rw [bind_ok hCeilOk, bind_ok (require_succeeds _ _ _ (by simp [hVbLe]))]
        rfl
      · rw [ite_eq_right hGt]
        dsimp only
        rw [bind_ok hCeilOk, bind_ok (require_succeeds _ _ _ (by simp [hVbLe]))]
        rfl
    have hVBSp : StackRoom sVB 41 := ⟨by
      have h1 := hF.hSp.1
      have h2 := hStVB.1
      omega, by
      have h1 := hF.hSp.2
      have h2 := hStVB.2
      omega⟩
    have hVBAl : sVB.stackSp.toNat % 8 = 0 := by
      rcases hSpEqVB with hEq | hSub
      · rw [hEq]
        exact hF.hAlign
      · rw [hSub]
        have h1 := hF.hSp.1
        have hAl := hF.hAlign
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
        omega
    obtain ⟨sSlot, hSlotOk, hSlotF, -⟩ :=
      SlotFrameAuto.getClockSlot_succeeds sVB hVBSp hVBAl
    replace hSlotOk : getSlot sVB = .ok s0.slot sSlot := by
      simpa only [getSlot, getClockSlot, getClock, loadU64, UInt64.add_zero, bind_ok_iff,
        require_ok_iff, hSlVB] using hSlotOk
    have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have rd (st : SvmState) (hm : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s0.mem x)
        (off : UInt64) (ho : off.toNat + 8 ≤ 408) :
        st.readU64 (dataPtr cfg + off) = s0.readU64 (dataPtr cfg + off) := by
      have hC' := hF.hC
      have hAccC' := hF.hAccC
      have hNw := u64_add_toNat_noWrap (a := dataPtr cfg) (b := off) (by omega)
      exact readU64_eq_of_mem_agree (by omega) fun x hx => hm x (by
        have hx1 := hx.1
        omega)
    obtain ⟨sz, hZero⟩ := zeroWords_ok (dataPtr ep) (EpochOff.size >>> 3).toNat 0 (EpochOff.size >>> 3)
      sSlot rfl
    obtain ⟨sPk1, hPk1⟩ := pubkeyCopy_ok (dataPtr ep + EpochOff.cfg) (keyPtr cfg)
      ((sz.writeU32 (dataPtr ep + EpochOff.magic) MAGIC_EPOCH).writeU8 (dataPtr ep + EpochOff.settled) 0)
    obtain ⟨sPk2, hPk2⟩ := pubkeyCopy_ok (dataPtr cfg + RewOff.activeEpochAcc) (keyPtr ep)
      (((((sPk1.writeU64 (dataPtr ep + EpochOff.epochId)
        (s0.readU64 (dataPtr cfg + RewOff.activeEpochId) + 1)).writeU64 (dataPtr ep + EpochOff.quotePot)
        1).writeU64 (dataPtr ep + EpochOff.virtBids) vb).writeU64 (dataPtr ep + EpochOff.startSlot)
        s0.slot).writeU64 (dataPtr ep + EpochOff.endSlot)
        (s0.slot + s0.readU64 (dataPtr cfg + RewOff.epochSlots)))
    have u64 (st : SvmState) (o : UInt64) : loadU64 (dataPtr cfg) o st = .ok (st.readU64 (dataPtr cfg + o)) st := rfl
    have hTail : startEpochTail cfg ep false pulled s0 =
        log64 EVT_EPOCH_START (s0.readU64 (dataPtr cfg + RewOff.activeEpochId) + 1) 1 vb
          (s0.slot + s0.readU64 (dataPtr cfg + RewOff.epochSlots))
          (((sPk2.writeU64 (dataPtr cfg + RewOff.activeEpochId)
            (s0.readU64 (dataPtr cfg + RewOff.activeEpochId) + 1)).writeU64
            (dataPtr cfg + RewOff.activeQuote) 1).writeU64 (dataPtr cfg + RewOff.rolloverQuote) (1 - 1)) := by
      unfold startEpochTail
      rw [bind_ok (u64 _ _), bind_ok (checkedAdd64_succeeds _ _ _ hPotNW),
        bind_ok (u64 _ _), bind_ok (u64 _ _),
        bind_ok (require_succeeds _ _ _ (by simp [hGeMin])),
        bind_ok hMaxOk]
      have hTot1 : s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled = 1 := hEq1
      simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hTot1,
        decide_eq_true hMp1]
      rw [bind_ok hVbOk]
      rw [bind_ok (u64 _ _), rd _ (fun x hx => hMemVB x (by omega)) _ (by decide), bind_ok hSlotOk,
        bind_ok (checkedAdd64_succeeds _ _ _ hF.hSlotNW),
        bind_ok (u64 _ _), rd _ (fun x hx => (hSlotF.memEq x hx id).trans (hMemVB x (by omega))) _ (by decide),
        bind_ok (checkedAdd64_succeeds _ _ _ hF.hEpNW),
        bind_ok hZero,
        bind_ok (rfl : storeU32 (dataPtr ep) EpochOff.magic MAGIC_EPOCH sz = .ok () _),
        bind_ok (rfl : storeU8 (dataPtr ep) EpochOff.settled 0 _ = .ok () _),
        bind_ok hPk1,
        bind_ok (rfl : storeU64 (dataPtr ep) EpochOff.epochId _ sPk1 = .ok () _),
        bind_ok (rfl : storeU64 (dataPtr ep) EpochOff.quotePot _ _ = .ok () _),
        bind_ok (rfl : storeU64 (dataPtr ep) EpochOff.virtBids _ _ = .ok () _),
        bind_ok (rfl : storeU64 (dataPtr ep) EpochOff.startSlot _ _ = .ok () _),
        bind_ok (rfl : storeU64 (dataPtr ep) EpochOff.endSlot _ _ = .ok () _),
        bind_ok hPk2]
      rfl
    exact ⟨_, hTail⟩

end Percolator.Reward.Proofs
