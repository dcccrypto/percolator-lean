import Percolator.Reward.Proofs.RewardCrossReadback

/-!
# Percolator.Reward.Proofs.RewardCrossStart

`RewardLedger` preservation, Part 2 of `FeeFundedStartEpochViaCore` (`feeFundedStartEpochViaCore_part2`),
and master bundle `feeFundedStartEpochViaCore_proved` over REAL compiled `RewardModule.dispatch` Op 1.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Verify.TypedRewardModuleSpecs

private theorem acctOrEmpty_some' {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  simp [Chain.acctOrEmpty, h]

theorem startEpoch_linked_ledger {c c' : Chain} {rewPid corePid cfgKey epKey dex mkt
    rewAuth qMint dexVault qVault : Pubkey} {cfg0 ep0 dex0 mkt0 dv0 qv0 cfg' ep' dex' mkt' dv' qv' : ChainAcct}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid)
      [] startEpochIx rewPid)
    (hPre : FeeFundedStartPreReady c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0)
    (rb : StartLinkedReadback c c' rewPid cfgKey epKey dex mkt dexVault qVault cfg0 dex0 mkt0 dv0 qv0
      cfg' ep' dex' mkt' dv' qv')
    {tracked : List TrackedEpoch}
    (hLed : RewardLedger c rewPid cfgKey tracked)
    (hEpNot : epKey ∉ tracked.map TrackedEpoch.epKey)
    (hDexNot : dex ∉ tracked.map TrackedEpoch.epKey)
    (hMktNot : mkt ∉ tracked.map TrackedEpoch.epKey)
    (hDvNot : dexVault ∉ tracked.map TrackedEpoch.epKey)
    (hRecNot : ∀ te ∈ tracked, epKey ∉ te.liveRecs ∧ dex ∉ te.liveRecs ∧
      mkt ∉ te.liveRecs ∧ dexVault ∉ te.liveRecs) :
    RewardLedger c' rewPid cfgKey (⟨epKey, []⟩ :: tracked) := by
  have hLen10 : (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      splTokenProgId corePid).length = 10 := rfl
  obtain ⟨_, hLkCfg, _, _, _, _, hLkQv, _, _, _, _, _, _, _, hCfgQv, _, hAct0, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hQvNw, _, _, _⟩ := hPre
  rcases hLed with ⟨cfg0', hCfg0', _, _, hMag0, hBm0, hMin0, hRLo0, hRHi0, hQVNeTE0, hSolv0,
    hNdEp, hCfgNotEp, hQVNotEp, hNotRec0, hEpOk, _, hPendSum, hCov⟩
  cases hLkCfg.symm.trans hCfg0'
  have hQvEq' : rewQuoteVault cfg'.data = qVault := rb.hCfgQv.trans hCfgQv
  have hNeCfgEp : cfgKey ≠ epKey :=
    S.key_ne (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (fun h => by cases h)
  have hNeQvEp : qVault ≠ epKey :=
    S.key_ne (i := ⟨7, by omega⟩) (j := ⟨1, by omega⟩) (fun h => by cases h)
  have hAcTrEq (te : TrackedEpoch) (hTe : te ∈ tracked) : c'.accts te.epKey = c.accts te.epKey := by
    have hM : te.epKey ∈ tracked.map TrackedEpoch.epKey := List.mem_map.mpr ⟨te, hTe, rfl⟩
    exact rb.hFrame6 te.epKey
      (fun h => hCfgNotEp (h ▸ hM)) (fun h => hEpNot (h ▸ hM)) (fun h => hDexNot (h ▸ hM))
      (fun h => hMktNot (h ▸ hM)) (fun h => hDvNot (h ▸ hM))
      (fun h => hQVNotEp (by
        rw [hCfgQv, ← h]
        exact hM))
  have hAcRecEq (te : TrackedEpoch) (hTe : te ∈ tracked) (rk : Pubkey) (hRk : rk ∈ te.liveRecs) :
      c'.accts rk = c.accts rk := by
    obtain ⟨hR1, hR2, hR3, hR4⟩ := hRecNot te hTe
    obtain ⟨hRC, hRQ⟩ := hNotRec0 te hTe
    exact rb.hFrame6 rk
      (fun h => hRC (h ▸ hRk)) (fun h => hR1 (h ▸ hRk)) (fun h => hR2 (h ▸ hRk))
      (fun h => hR3 (h ▸ hRk)) (fun h => hR4 (h ▸ hRk))
      (fun h => hRQ (by
        rw [hCfgQv, ← h]
        exact hRk))
  refine ⟨cfg', rb.hCfgLk, rb.hCfgOwn, rb.hCfgSz,
    rb.hCfgMag.trans hMag0,
    by
      rw [rb.hCfgBm]
      exact hBm0,
    by
      rw [rb.hCfgMin]
      exact hMin0,
    by
      rw [rb.hCfgRes]
      exact hRLo0,
    by
      rw [rb.hCfgRes]
      exact hRHi0,
    by
      rw [rb.hCfgQv, rb.hCfgTe]
      exact hQVNeTE0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQvEq', acctOrEmpty_some' rb.hQvLk, rb.hQvSpl, u64_add_toNat_noWrap hQvNw, rb.hCfgPend]
    rw [hCfgQv, acctOrEmpty_some' hLkQv, hAct0] at hSolv0
    have h0V : (0 : UInt64).toNat = 0 := rfl
    have hSum := rb.hSumEq
    omega
  · simp only [List.map_cons, List.nodup_cons]
    exact ⟨hEpNot, hNdEp⟩
  · simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨hNeCfgEp, hCfgNotEp⟩
  · rw [hQvEq']
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨hNeQvEp, hCfgQv ▸ hQVNotEp⟩
  · intro te hTe
    rcases List.mem_cons.mp hTe with rfl | hTl
    · simp
    · rw [rb.hCfgQv]
      exact hNotRec0 te hTl
  · intro te hTe
    rcases List.mem_cons.mp hTe with rfl | hTl
    · refine ⟨ep', rb.hEpLk, rb.hEpOwn, rb.hEpSz, rb.hEpMag, rb.hEpCfg,
        by
          rw [rb.hEpSet]
          decide,
        by
          rw [rb.hEpCb, rb.hEpTb]
          exact UInt64.le_refl _,
        by
          rw [rb.hEpTb]
          change 0 + (epVirtBids ep'.data).toNat < 2 ^ 64
          have := UInt64.toNat_lt (epVirtBids ep'.data)
          omega,
        List.nodup_nil, (fun _ h => by cases h),
        by
          rw [rb.hEpTb, rb.hEpCb]
          rfl,
        fun hS1 => by
          rw [rb.hEpSet] at hS1
          exact absurd hS1 (by decide),
        fun _ => ⟨rb.hCfgActEp.symm, rb.hActPos, rb.hEpQp, rb.hEpCb, rb.hEpCq⟩⟩
    · obtain ⟨e0, hELk, hEOwn, hESz, hEMag, hECfg, hESet, hECb, hETbVb, hNdR, hRecs, hRSum, hS1, hS0⟩ :=
        hEpOk te hTl
      have hROr : ∀ rk ∈ te.liveRecs, c'.acctOrEmpty rk = c.acctOrEmpty rk :=
        fun rk hRk => by simp [Chain.acctOrEmpty, hAcRecEq te hTl rk hRk]
      refine ⟨e0, (hAcTrEq te hTl).trans hELk, hEOwn, hESz, hEMag, hECfg, hESet, hECb, hETbVb, hNdR,
        fun rk hRk => by
          obtain ⟨r0, hRL, hRRest⟩ := hRecs rk hRk
          exact ⟨r0, (hAcRecEq te hTl rk hRk).trans hRL, hRRest⟩,
        by
          rw [List.map_congr_left fun rk hRk => by rw [hROr rk hRk]]
          exact hRSum,
        fun h1 => by
          rw [List.map_congr_left fun rk hRk => by rw [hROr rk hRk]]
          exact hS1 h1,
        fun h0 => by
          have hPos := (hS0 h0).2.1
          rw [hAct0] at hPos
          exact absurd hPos (by decide)⟩
  · intro _
    refine ⟨⟨epKey, []⟩, List.mem_cons_self .., rb.hCfgActEp.symm, ?_⟩
    rw [acctOrEmpty_some' rb.hEpLk]
    exact rb.hEpSet
  · simp only [List.map_cons, List.sum_cons, acctOrEmpty_some' rb.hEpLk, rb.hEpSet]
    have h0Eq1 : ((0 : UInt8) == 1) = false := by decide
    simp only [h0Eq1, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, rb.hCfgPend]
    have hMap : tracked.map (fun te =>
        let e0 := (c'.acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) =
      tracked.map (fun te =>
        let e0 := (c.acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) :=
      List.map_congr_left fun te hTe => by
        have hOr : c'.acctOrEmpty te.epKey = c.acctOrEmpty te.epKey := by
          simp [Chain.acctOrEmpty, hAcTrEq te hTe]
        rw [hOr]
    rw [hMap]
    exact hPendSum
  · intro k r0 hLk' hOwn hSz hBMag hBCfg
    by_cases hk0 : k = cfgKey
    · subst hk0
      cases hLk'.symm.trans rb.hCfgLk
      rw [rb.hCfgSz] at hSz
      exact absurd hSz (by decide)
    · by_cases hk1 : k = epKey
      · subst hk1
        cases hLk'.symm.trans rb.hEpLk
        rw [rb.hEpSz] at hSz
        exact absurd hSz (by decide)
      · by_cases hk2 : k = dex
        · subst hk2
          cases hLk'.symm.trans rb.hDexLk
          rw [rb.hDexSz] at hSz
          exact absurd hSz (by decide)
        · by_cases hk3 : k = mkt
          · subst hk3
            cases hLk'.symm.trans rb.hMktLk
            rw [rb.hMktSz] at hSz
            exact absurd hSz (by decide)
          · by_cases hk6 : k = dexVault
            · subst hk6
              cases hLk'.symm.trans rb.hDvLk
              rw [rb.hDvSz] at hSz
              exact absurd hSz (by decide)
            · by_cases hk7 : k = qVault
              · subst hk7
                cases hLk'.symm.trans rb.hQvLk
                rw [rb.hQvSz] at hSz
                exact absurd hSz (by decide)
              · rw [rb.hFrame6 k hk0 hk1 hk2 hk3 hk6 hk7] at hLk'
                obtain ⟨te, hTe, hRest⟩ := hCov k r0 hLk' hOwn hSz hBMag hBCfg
                exact ⟨te, List.mem_cons_of_mem _ hTe, hRest⟩

theorem feeFundedStartEpochViaCore_part2 :
    ∀ c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0 cpi,
      let ms := startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid
      let avail := (Market.readBytes mkt0.data).rewardAccrued
      let c' := runRewardWithCpi c rewPid ms [] startEpochIx cpi [pubkeyToBytes corePid]
      LocalTxSetup c ms [] startEpochIx rewPid →
      RewardLive c ms →
      FeeFundedStartPreReady c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
        cfg0 ep0 dex0 mkt0 dv0 qv0 →
      CoreClaimRewardCpi c cpi rewPid corePid dex mkt rewAuth qMint dexVault qVault avail →
      rewardWithCpiOk c rewPid ms [] startEpochIx cpi [pubkeyToBytes corePid] = true ∧
      (∃ cfg' ep' dex' mkt' dv' qv',
        c'.accts cfgKey = some cfg' ∧ c'.accts epKey = some ep' ∧
        c'.accts dex = some dex' ∧ c'.accts mkt = some mkt' ∧
        c'.accts dexVault = some dv' ∧ c'.accts qVault = some qv' ∧
        0 < rewActiveQuote cfg'.data ∧
        (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat =
          (rewRolloverQuote cfg0.data).toNat + avail.toNat ∧
        epMagic ep'.data = MAGIC_EPOCH ∧ epSettled ep'.data = 0 ∧
        epQuotePot ep'.data = rewActiveQuote cfg'.data ∧
        epTotalBids ep'.data = 0 ∧ epClaimedBids ep'.data = 0 ∧ epClaimedQuote ep'.data = 0 ∧
        (Dex.readBytes dex'.data).vaultBalance = (Dex.readBytes dex0.data).vaultBalance - avail ∧
        (Dex.readBytes dex'.data).totalRewards = (Dex.readBytes dex0.data).totalRewards - avail ∧
        (Market.readBytes mkt'.data).rewardAccrued = 0 ∧
        dv'.splAmount = dv0.splAmount - avail ∧
        qv'.splAmount = qv0.splAmount + avail) ∧
      (∀ tracked, RewardLedger c rewPid cfgKey tracked →
        epKey ∉ tracked.map TrackedEpoch.epKey →
        dex ∉ tracked.map TrackedEpoch.epKey →
        mkt ∉ tracked.map TrackedEpoch.epKey →
        dexVault ∉ tracked.map TrackedEpoch.epKey →
        (∀ te ∈ tracked, epKey ∉ te.liveRecs ∧ dex ∉ te.liveRecs ∧
          mkt ∉ te.liveRecs ∧ dexVault ∉ te.liveRecs) →
        RewardLedger c' rewPid cfgKey (⟨epKey, []⟩ :: tracked)) := by
  intro c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
    cfg0 ep0 dex0 mkt0 dv0 qv0 cpi ms avail c' S hLive hPre hCoreCpi
  let s0 := { serializeTxWithCpi c ms [] startEpochIx rewPid cpi with
    linkedCalleeProgs := [pubkeyToBytes corePid] }
  have hPref := startEpoch_linked_prefix (s0 := s0) S hPre rfl
  obtain ⟨sFinal, sPostCpi, prop, hPullRun, hTailOk, hMemProp, hOutProp, hDexVb, hDexTr, hDexOut,
    hMktRew, hDvSpl, hQvOut, hQvSpl, hRoom64, _, hSlotPost⟩ :=
    startEpoch_pull_tail_linked (s0 := s0) S hPre hCoreCpi rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hDispOk : Percolator.RewardModule.dispatch ACC_MEM_LO s0 = .ok () sFinal :=
    hPref.trans hPullRun
  have hOkTrue :
      rewardWithCpiOk c rewPid ms [] startEpochIx cpi [pubkeyToBytes corePid] = true := by
    simp [rewardWithCpiOk, s0, hDispOk, Contract.succeeded]
  have hC'Eq : c' = commitTx c ms [] sFinal := by
    simp [c', runRewardWithCpi, s0, hDispOk]
  obtain ⟨cfg', ep', dex', mkt', dv', qv', rb⟩ := startEpoch_linked_readback S hLive hPre hTailOk
    hMemProp hOutProp hDexVb hDexTr hDexOut hMktRew hDvSpl hQvOut hQvSpl hRoom64 hSlotPost
  rw [hC'Eq]
  exact ⟨hOkTrue,
    ⟨cfg', ep', dex', mkt', dv', qv',
      rb.hCfgLk, rb.hEpLk, rb.hDexLk, rb.hMktLk, rb.hDvLk, rb.hQvLk,
      rb.hActPos, rb.hSumEq, rb.hEpMag, rb.hEpSet, rb.hEpQp, rb.hEpTb, rb.hEpCb, rb.hEpCq,
      rb.hDexVb, rb.hDexTr, rb.hMktRew, rb.hDvSpl, rb.hQvSpl⟩,
    fun tracked hLed hEpNot hDexNot hMktNot hDvNot hRecNot =>
      startEpoch_linked_ledger S hPre rb hLed hEpNot hDexNot hMktNot hDvNot hRecNot⟩

/-- Master universal Core <-> Reward fee-funded `StartEpoch` composition theorem. -/
theorem feeFundedStartEpochViaCore_proved : FeeFundedStartEpochViaCore :=
  ⟨feeFundedStartEpochViaCore_part1, feeFundedStartEpochViaCore_part2⟩

end Percolator.Reward.Proofs
