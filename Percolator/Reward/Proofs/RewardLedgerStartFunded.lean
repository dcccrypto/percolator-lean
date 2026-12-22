import Percolator.Reward.Proofs.RewardStartFundedStep

/-!
# Percolator.Reward.Proofs.RewardLedgerStartFunded

Preserves `RewardLedgerStrong` across `RewardFundedStartStep` (fee-funded Op 1 `StartEpoch`
under ANY `VerifyCpiHandler`). ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward.Audit

/-- `RewardLedgerStrong` is preserved across ANY `RewardFundedStartStep`. -/
theorem ledgerStrong_step_startFunded {c c' : Chain} {pid cfgKey : Pubkey}
    {tracked : List TrackedEpoch}
    (hInv : RewardLedgerStrong c pid cfgKey tracked)
    (hStep : RewardFundedStartStep pid cfgKey c c') :
    ∃ tracked', RewardLedgerStrong c' pid cfgKey tracked' := by
  rcases hStep with ⟨ms, ix, cpi, linked, hLen, S, hLive, hPos, hOp, hHead, hWr7, hOwnNe, hQvPost, hOk, hC'⟩
  subst hC'
  rcases hInv with ⟨⟨cfg0, hCfg0, hCfgOwn, hCfgSz, hMag0, hBm0, hMin0, hRLo, hRHi, hQVNeTE, hSolv0,
    hNdEp, hCfgNotEp, hQVNotEp, hNotRec, hEpOk, hActEx, hPendSum, hCov⟩,
    ⟨cfg0', hCfg0', hCfgNeQV, hQVSz⟩⟩
  cases hCfg0.symm.trans hCfg0'
  obtain ⟨epKey, cfg', ep', qv', pulled, hNeCfgEp, hNeEpQV, hK7Eq, hMag1Zero, hAct0,
    hCfgLk', hEpLk', hQvLk', hCfgOwn', hCfgSz', hMag', hBm', hMin', hRate', hQV', hTE', hPend',
    hActEp', hActPos', hSumEq, hQvSpl', hQvSz',
    hEpOwn', hEpSz', hEpMag', hEpCfg', hEpSet', hEpQp', hEpTb', hEpCb', hEpCq', hFrame6⟩ :=
    startEpoch_funded_ledger_step S hLive hLen hPos hOp hHead hWr7 hQvPost hOk hCfg0 hCfgOwn hCfgSz hMin0 hRHi
  have hEpNotTracked : epKey ∉ tracked.map TrackedEpoch.epKey := by
    intro hIn
    obtain ⟨te, hTeIn, hTeKey⟩ := List.mem_map.mp hIn
    obtain ⟨e0, hELk, _, _, hEMag, _⟩ := hEpOk te hTeIn
    rw [← hTeKey, acctOrEmpty_of_some hELk, hEMag] at hMag1Zero
    exact absurd hMag1Zero (by decide)
  have hRecNeEp : ∀ te ∈ tracked, ∀ rk ∈ te.liveRecs, rk ≠ epKey := by
    intro te hTeIn rk hRkIn hEq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hRecs, _⟩ := hEpOk te hTeIn
    obtain ⟨r0, hRLk, _, _, hRMag, _⟩ := hRecs rk hRkIn
    rw [← hEq, acctOrEmpty_of_some hRLk] at hMag1Zero
    change byteArrayReadU32 r0.data 0 = 0 at hMag1Zero
    change byteArrayReadU32 r0.data 0 = MAGIC_BID at hRMag
    rw [hRMag] at hMag1Zero
    exact absurd hMag1Zero (by decide)
  have hPidNeCallee {k : Pubkey} {a : ChainAcct} (hLk : c.accts k = some a) (hOwn : a.owner = pid) :
      k ≠ (ms[2]'(by omega)).key ∧ k ≠ (ms[3]'(by omega)).key ∧ k ≠ (ms[6]'(by omega)).key := by
    refine ⟨fun h => (hOwnNe 2 (by simp) (by omega)).1 ?_,
      fun h => (hOwnNe 3 (by simp) (by omega)).1 ?_,
      fun h => (hOwnNe 6 (by simp) (by omega)).1 ?_⟩
    · rw [← h, acctOrEmpty_of_some hLk]
      exact hOwn
    · rw [← h, acctOrEmpty_of_some hLk]
      exact hOwn
    · rw [← h, acctOrEmpty_of_some hLk]
      exact hOwn
  let c' := runRewardWithCpi c pid ms [] ix cpi linked
  let newTe : TrackedEpoch := ⟨epKey, []⟩
  refine ⟨newTe :: tracked, ⟨⟨cfg', hCfgLk', hCfgOwn', hCfgSz', hMag'.trans hMag0,
    hBm' ▸ hBm0, hMin' ▸ hMin0, hRate' ▸ hRLo, hRate' ▸ hRHi,
    by
      rw [hQV', hTE']
      exact hQVNeTE,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨cfg', hCfgLk', hQV' ▸ hCfgNeQV, by
      rw [hQV', acctOrEmpty_of_some hQvLk', hQvSz']
      exact Nat.le_refl _⟩⟩⟩
  · rw [hQV', acctOrEmpty_of_some hQvLk', hPend', hQvSpl']
    rw [hAct0] at hSolv0
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega
  · simp only [List.map_cons]
    exact List.nodup_cons.mpr ⟨hEpNotTracked, hNdEp⟩
  · simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨hNeCfgEp.symm, hCfgNotEp⟩
  · rw [hQV']
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨hNeEpQV.symm, hQVNotEp⟩
  · intro te hTe
    rcases List.mem_cons.mp hTe with rfl | hIn
    · simp [newTe]
    · rw [hQV']
      exact hNotRec te hIn
  · intro te hTe
    rcases List.mem_cons.mp hTe with rfl | hIn
    · refine ⟨ep', hEpLk', hEpOwn', hEpSz', hEpMag', hEpCfg',
        (by
          rw [hEpSet']
          exact (by decide : (0 : UInt8) ≤ 1)),
        (by
          rw [hEpCb', hEpTb']
          exact (by decide : (0 : UInt64) ≤ 0)), ?_, List.nodup_nil,
        (fun _ h => False.elim (List.not_mem_nil h)), (by simp [newTe, hEpTb', hEpCb']),
        (fun h1 => by
          rw [hEpSet'] at h1
          cases h1),
        fun _ => ⟨hActEp'.symm, hActPos', hEpQp', hEpCb', hEpCq'⟩⟩
      rw [hEpTb']
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hLt := (epVirtBids ep'.data).toNat_lt
      omega
    · have hTeNeCfg : te.epKey ≠ cfgKey := fun he => hCfgNotEp (List.mem_map.mpr ⟨te, hIn, he⟩)
      have hTeNeEp : te.epKey ≠ epKey := fun he => hEpNotTracked (List.mem_map.mpr ⟨te, hIn, he⟩)
      have hTeNeQV : te.epKey ≠ rewQuoteVault cfg0.data := fun he => hQVNotEp (List.mem_map.mpr ⟨te, hIn, he⟩)
      obtain ⟨e0, hELk, hEOwn, hESz, hEMag, hECfg, hESetLe, hECbLe, hETbVb, hRNd, hRecs, hRSum, hSet1, hSet0⟩ :=
        hEpOk te hIn
      have ⟨hTeNe2, hTeNe3, hTeNe6⟩ := hPidNeCallee hELk hEOwn
      have hTeUnch := hFrame6 te.epKey hTeNeCfg hTeNeEp hTeNe2 hTeNe3 hTeNe6 hTeNeQV
      have hRkUnch : ∀ rk ∈ te.liveRecs, c'.accts rk = c.accts rk := fun rk hRk => by
        obtain ⟨r0, hRLk, hROwn, _⟩ := hRecs rk hRk
        have ⟨hR2, hR3, hR6⟩ := hPidNeCallee hRLk hROwn
        exact hFrame6 rk (fun he => (hNotRec te hIn).1 (he ▸ hRk)) (hRecNeEp te hIn rk hRk)
          hR2 hR3 hR6 (fun he => (hNotRec te hIn).2 (he ▸ hRk))
      refine ⟨e0, hTeUnch.trans hELk, hEOwn, hESz, hEMag, hECfg, hESetLe, hECbLe, hETbVb, hRNd,
        fun rk hRk => by
          obtain ⟨r0, hRLk, hRest⟩ := hRecs rk hRk
          exact ⟨r0, (hRkUnch rk hRk).trans hRLk, hRest⟩,
        by
          rw [list_sum_map_eq_of_forall fun rk hRk => by rw [acctOrEmpty_eq_of_accts_eq (hRkUnch rk hRk)]]
          exact hRSum,
        fun h1 => by
          obtain ⟨hCqLe, hPaySum⟩ := hSet1 h1
          refine ⟨hCqLe, ?_⟩
          rw [list_sum_map_eq_of_forall fun rk hRk => by rw [acctOrEmpty_eq_of_accts_eq (hRkUnch rk hRk)]]
          exact hPaySum,
        fun h0 => absurd (hAct0 ▸ (hSet0 h0).2.1) (by decide)⟩
  · intro _
    refine ⟨newTe, List.mem_cons_self, hActEp'.symm, ?_⟩
    rw [acctOrEmpty_of_some hEpLk']
    exact hEpSet'
  · simp only [List.map_cons, List.sum_cons, newTe, acctOrEmpty_of_some hEpLk', hEpSet',
      show ((0 : UInt8) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [hPend']
    have hEq : (tracked.map (fun te =>
        let e0 := (c'.acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)).sum =
      (tracked.map (fun te =>
        let e0 := (c.acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)).sum :=
      list_sum_map_eq_of_forall fun te hIn => by
        have hTeNeCfg : te.epKey ≠ cfgKey := fun he => hCfgNotEp (List.mem_map.mpr ⟨te, hIn, he⟩)
        have hTeNeEp : te.epKey ≠ epKey := fun he => hEpNotTracked (List.mem_map.mpr ⟨te, hIn, he⟩)
        have hTeNeQV : te.epKey ≠ rewQuoteVault cfg0.data := fun he => hQVNotEp (List.mem_map.mpr ⟨te, hIn, he⟩)
        obtain ⟨e0, hELk, hEOwn, _⟩ := hEpOk te hIn
        have ⟨hTeNe2, hTeNe3, hTeNe6⟩ := hPidNeCallee hELk hEOwn
        rw [acctOrEmpty_eq_of_accts_eq (hFrame6 te.epKey hTeNeCfg hTeNeEp hTeNe2 hTeNe3 hTeNe6 hTeNeQV)]
    rw [hEq]
    exact hPendSum
  · intro k r0 hLk hOwn hSz hRMag hRCfg
    have hkNeCfg : k ≠ cfgKey := fun he => by
      rw [he, hCfgLk'] at hLk
      cases hLk
      rw [hCfgSz'] at hSz
      exact absurd hSz (by decide)
    have hkNeEp : k ≠ epKey := fun he => by
      rw [he, hEpLk'] at hLk
      cases hLk
      rw [hEpSz'] at hSz
      exact absurd hSz (by decide)
    have hkNeQV : k ≠ rewQuoteVault cfg0.data := fun he => by
      rw [he, hQvLk'] at hLk
      cases hLk
      rw [hQvSz'] at hSz
      exact absurd hSz (by decide)
    have hkNe2 : k ≠ (ms[2]'(by omega)).key := fun he =>
      (hOwnNe 2 (by simp) (by omega)).2 (by
        rw [← he, acctOrEmpty_of_some hLk]
        exact hOwn)
    have hkNe3 : k ≠ (ms[3]'(by omega)).key := fun he =>
      (hOwnNe 3 (by simp) (by omega)).2 (by
        rw [← he, acctOrEmpty_of_some hLk]
        exact hOwn)
    have hkNe6 : k ≠ (ms[6]'(by omega)).key := fun he =>
      (hOwnNe 6 (by simp) (by omega)).2 (by
        rw [← he, acctOrEmpty_of_some hLk]
        exact hOwn)
    rw [hFrame6 k hkNeCfg hkNeEp hkNe2 hkNe3 hkNe6 hkNeQV] at hLk
    obtain ⟨te, hTeIn, hEpEq, hRkIn⟩ := hCov k r0 hLk hOwn hSz hRMag hRCfg
    exact ⟨te, List.mem_cons_of_mem _ hTeIn, hEpEq, hRkIn⟩

end Percolator.Reward.Proofs
