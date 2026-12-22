import Percolator.Reward.Audit.RewardLiveness
import Percolator.Reward.Proofs.RewardLedgerSteps
import Percolator.Reward.Proofs.RewardLedgerClaim
import Percolator.Reward.Proofs.RewardLedgerStartFunded
import Percolator.Reward.Proofs.RewardClaimLiveness

/-!
# Percolator.Reward.Proofs.RewardLedger

Op 4 (`ClaimQuote`) preservation, reachable-state ledger induction (`RewardLedgerReachable`),
and composed reachable-state bidder exit liveness (`ReachableClaimQuoteForwardLiveness`) directly
over REAL compiled `Percolator.RewardModule.dispatch`. ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem ledgerStrong_step_claim {c c' : Chain} {pid cfgKey : Pubkey}
    {tracked : List TrackedEpoch} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hInv : RewardLedgerStrong c pid cfgKey tracked)
    (S : LocalTxSetup c ms sg ix pid) (hLive : RewardSplLive c ms) (hNe2022 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 4)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hOk : rewardOk c pid ms sg ix = true) (hC' : c' = runReward c pid ms sg ix) :
    ∃ tracked', RewardLedgerStrong c' pid cfgKey tracked' := by
  subst hC'
  rcases hInv with ⟨⟨cfg0, hCfg0, hCfgOwn, hCfgSz, hMag0, hBm0, hMin0, hRLo, hRHi, hQVNeTE, hSolv0,
    hNdEp, hCfgNotEp, hQVNotEp, hNotRec, hEpOk, hActEx, hPendSum, hCov⟩,
    ⟨cfg0', hCfg0', hCfgNeQV, hQVSz⟩⟩
  cases hCfg0.symm.trans hCfg0'
  obtain ⟨epKey, recKey, bidderKey, dstKey, cfg', ep', bid',
    hNeCfgEp, hNeCfgRec, hNeEpRec, hNeRecBid, _, hQVNeCfg, hQVNeEp, hQVNeRec, hQVNeDst,
    hEpSet1, hRecOwn0, hRecSz0, hRMag0, hRCfg0, hREp0, hRId0,
    hRecNone', hBidLk', hBidOwn', hBidData', hCfgLk', hEpLk',
    hCfgOwn', hCfgSz', hMag', hBm', hMin', hRate', hQV', hTE', hActEp', hActQ',
    hEpOwn', hEpSz', hEpMag', hEpCfg', hEpSet', hEpId', hEpQp', hEpVb', hEpTb', hEpQpPaid',
    hEpCb', hCbNw, hCbLe, hCqMono, hRollEq, hAllClaimed, hNotAllClaimed, hConsEq,
    hPayPos, hPayZero⟩ :=
    claimQuote_ledger_step S hLive hNe2022 hPos hOp hHead hOk hCfg0 hCfgOwn hCfgSz
  let qv := rewQuoteVault cfg0.data
  let pay : UInt64 := UInt64.ofNat
    (batchPayoutNat (epQuotePot (c.acctOrEmpty epKey).data).toNat
      (bidAmount (c.acctOrEmpty recKey).data).toNat
      (epTotalBids (c.acctOrEmpty epKey).data).toNat
      (epVirtBids (c.acctOrEmpty epKey).data).toNat)
  have hRecSome0 : c.accts recKey = some (c.acctOrEmpty recKey) := by
    cases hL : c.accts recKey with
    | none =>
      have hEmp : (c.acctOrEmpty recKey).data = ByteArray.empty := by simp [Chain.acctOrEmpty, hL]
      rw [hEmp] at hRMag0
      exact absurd hRMag0 (by decide)
    | some a => simp [Chain.acctOrEmpty, hL]
  obtain ⟨teEp, hTeEpIn, hTeEpKey, hRecInTe⟩ :=
    hCov recKey (c.acctOrEmpty recKey) hRecSome0 hRecOwn0 hRecSz0 hRMag0 hRCfg0
  have hTeEpEq : teEp.epKey = epKey := hTeEpKey.trans hREp0
  obtain ⟨eEp, hEEpLk, hEEpOwn, hEEpSz, hEEpMag, hEEpCfg, _, hEEpCbLe, hEEpTbVb,
    hEEpRNd, hEEpRecs, hEEpRSum, hEEpSet1, _⟩ := hEpOk teEp hTeEpIn
  have hEEp0 : c.acctOrEmpty epKey = eEp := by
    rw [← hTeEpEq]
    exact acctOrEmpty_of_some hEEpLk
  have hEEpSet1' : epSettled eEp.data = 1 := hEEp0 ▸ hEpSet1
  obtain ⟨hEEpCqLe, hEEpPaySum⟩ := hEEpSet1 hEEpSet1'
  -- Any tracked epoch/receipt account outside `{cfgKey, epKey, recKey, qv}` with size `≠ 165`
  -- keeps its exact `owner` and `data` (even if it aliases `bidderKey`).
  have hDataOwnPres (k : Pubkey) (a0 : ChainAcct) (hLk0 : c.accts k = some a0)
      (hNeC : k ≠ cfgKey) (hNeE : k ≠ epKey) (hNeR : k ≠ recKey) (hNeQV : k ≠ qv)
      (hSzNot165 : a0.data.size ≠ 165) :
      ∃ a', (runReward c pid ms sg ix).accts k = some a' ∧ a'.owner = a0.owner ∧ a'.data = a0.data := by
    by_cases hkBid : k = bidderKey
    · subst hkBid
      refine ⟨bid', hBidLk', ?_, ?_⟩
      · rw [hBidOwn', acctOrEmpty_of_some hLk0]
      · rw [hBidData', acctOrEmpty_of_some hLk0]
    · by_cases hp : 0 < pay
      · obtain ⟨_, hDst165, _, hFr6⟩ := hPayPos hp
        have hkNeDst : k ≠ dstKey := fun he => by
          rw [← he, acctOrEmpty_of_some hLk0] at hDst165
          exact hSzNot165 hDst165
        exact ⟨a0, (hFr6 k hNeC hNeE hNeR hkBid hNeQV hkNeDst).trans hLk0, rfl, rfl⟩
      · have hp0 : pay = 0 := UInt64.toNat_inj.mp
          (Nat.eq_zero_of_not_pos fun h => hp (UInt64.lt_iff_toNat_lt.mpr h))
        exact ⟨a0, ((hPayZero hp0).2 k hNeC hNeE hNeR hkBid).trans hLk0, rfl, rfl⟩
  have hDataPres (k : Pubkey) (a0 : ChainAcct) (hLk0 : c.accts k = some a0)
      (hNeC : k ≠ cfgKey) (hNeE : k ≠ epKey) (hNeR : k ≠ recKey) (hNeQV : k ≠ qv)
      (hSzNot165 : a0.data.size ≠ 165) :
      ((runReward c pid ms sg ix).acctOrEmpty k).data = a0.data := by
    obtain ⟨a', hLk', _, hD'⟩ := hDataOwnPres k a0 hLk0 hNeC hNeE hNeR hNeQV hSzNot165
    rw [acctOrEmpty_of_some hLk', hD']
  -- `pay.toNat = batchPayoutNat ...` since `bidAmount recKey ≤ totalBids`, hence `batchPayoutNat ≤ quotePot < 2^64`
  have hBidLeTb : (bidAmount (c.acctOrEmpty recKey).data).toNat ≤ (epTotalBids eEp.data).toNat := by
    have h1 := list_le_sum_of_mem (f := fun rk => (bidAmount (c.acctOrEmpty rk).data).toNat) hRecInTe
    rw [hEEpRSum] at h1
    omega
  have hPayNatEq : pay.toNat =
      batchPayoutNat (epQuotePot eEp.data).toNat (bidAmount (c.acctOrEmpty recKey).data).toNat
        (epTotalBids eEp.data).toNat (epVirtBids eEp.data).toNat := by
    dsimp only [pay]
    rw [hEEp0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have hLeQ := batchPayoutNat_le_quotePot (Q := (epQuotePot eEp.data).toNat)
      (Bv := (epVirtBids eEp.data).toNat) hBidLeTb
    have hQLt := (epQuotePot eEp.data).toNat_lt
    omega
  -- `epClaimedQuote ep'.data ≤ epQuotePaid eEp.data` holds in BOTH branches!
  have hCqLePaid' : (epClaimedQuote ep'.data).toNat ≤ (epQuotePaid eEp.data).toNat := by
    by_cases hAll : 0 < epTotalBids eEp.data ∧ epClaimedBids ep'.data = epTotalBids eEp.data
    · rw [(hAllClaimed (hEEp0 ▸ hAll)).1, hEEp0]
      exact Nat.le_refl _
    · have hNotAll : epTotalBids (c.acctOrEmpty epKey).data = 0 ∨
          epClaimedBids ep'.data ≠ epTotalBids (c.acctOrEmpty epKey).data := by
        rw [hEEp0]
        by_cases ht : epTotalBids eEp.data = 0
        · exact Or.inl ht
        · right
          intro he
          exact hAll ⟨UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => ht (UInt64.toNat_inj.mp hz)), he⟩
      have hCqAdd : epClaimedQuote ep'.data = epClaimedQuote eEp.data + pay := by
        have h := (hNotAllClaimed hNotAll).1
        dsimp only [pay]
        rw [hEEp0] at h ⊢
        exact h
      have hPayLeSum := list_le_sum_of_mem
        (f := fun rk => batchPayoutNat (epQuotePot eEp.data).toNat (bidAmount (c.acctOrEmpty rk).data).toNat
          (epTotalBids eEp.data).toNat (epVirtBids eEp.data).toNat) hRecInTe
      have hCqNw : (epClaimedQuote eEp.data).toNat + pay.toNat < 2 ^ 64 := by
        have hLt := (epQuotePaid eEp.data).toNat_lt
        omega
      rw [hCqAdd, u64_add_toNat_noWrap hCqNw]
      omega
  -- Update tracked list by erasing `recKey` from `teEp.liveRecs`
  let updTe : TrackedEpoch → TrackedEpoch := fun te =>
    if te.epKey = epKey then ⟨te.epKey, te.liveRecs.erase recKey⟩ else te
  let tracked' := tracked.map updTe
  have hMapEp : tracked'.map TrackedEpoch.epKey = tracked.map TrackedEpoch.epKey := by
    dsimp only [tracked']
    rw [List.map_map]
    congr 1
    funext te
    dsimp only [Function.comp, updTe]
    split
    · rfl
    · rfl
  have hQVSolvAndSz :
      ((rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat +
        (rewPendingClaims cfg'.data).toNat ≤
        ((runReward c pid ms sg ix).acctOrEmpty qv).splAmount.toNat) ∧
      165 ≤ ((runReward c pid ms sg ix).acctOrEmpty qv).data.size := by
    by_cases hp : 0 < pay
    · obtain ⟨⟨v', hVLk', hVSz', hPayLeV, hVSpl'⟩, _⟩ := hPayPos hp
      rw [acctOrEmpty_of_some hVLk', hVSz', hVSpl', hActQ']
      refine ⟨?_, by decide⟩
      rw [u64_sub_toNat_noWrap hPayLeV]
      omega
    · have hp0 : pay = 0 := UInt64.toNat_inj.mp
        (Nat.eq_zero_of_not_pos fun h => hp (UInt64.lt_iff_toNat_lt.mpr h))
      have hQVUnch := (hPayZero hp0).1
      rw [acctOrEmpty_eq_of_accts_eq hQVUnch, hActQ']
      refine ⟨?_, hQVSz⟩
      have hP0N : pay.toNat = 0 := by
        rw [hp0]
        rfl
      omega
  refine ⟨tracked', ⟨⟨cfg', hCfgLk', hCfgOwn', hCfgSz', hMag'.trans hMag0,
    hBm' ▸ hBm0, hMin' ▸ hMin0, hRate' ▸ hRLo, hRate' ▸ hRHi,
    by
      rw [hQV', hTE']
      exact hQVNeTE,
    hQV' ▸ hQVSolvAndSz.1, hMapEp ▸ hNdEp, hMapEp ▸ hCfgNotEp, hMapEp ▸ (hQV' ▸ hQVNotEp),
    ?_, ?_, ?_, ?_, ?_⟩,
    ⟨cfg', hCfgLk', hQV' ▸ hCfgNeQV, hQV' ▸ hQVSolvAndSz.2⟩⟩⟩
  · intro te' hTe'In
    obtain ⟨te, hTeIn, rfl⟩ := List.mem_map.mp hTe'In
    dsimp only [updTe]
    rw [hQV']
    split
    · exact ⟨fun h => (hNotRec te hTeIn).1 (List.mem_of_mem_erase h),
        fun h => (hNotRec te hTeIn).2 (List.mem_of_mem_erase h)⟩
    · exact hNotRec te hTeIn
  · intro te' hTe'In
    obtain ⟨te, hTeIn, rfl⟩ := List.mem_map.mp hTe'In
    dsimp only [updTe]
    by_cases hIsEp : te.epKey = epKey
    · rw [ite_eq_left hIsEp]
      have hTeEq : te = teEp := tracked_mem_unique hNdEp hTeIn hTeEpIn (hIsEp.trans hTeEpEq.symm)
      rcases hTeEq with rfl
      rw [hEEp0] at hEpOwn' hEpMag' hEpCfg' hEpId' hEpQp' hEpVb' hEpTb' hEpQpPaid' hEpCb' hCbNw hCbLe
      have hRecPres : ∀ rk ∈ te.liveRecs.erase recKey,
          ∃ r0 r', c.accts rk = some r0 ∧ (runReward c pid ms sg ix).accts rk = some r' ∧
            r'.owner = r0.owner ∧ r'.data = r0.data ∧
            r0.owner = pid ∧ r0.data.size = BidOff.size.toNat ∧
            bidMagic r0.data = MAGIC_BID ∧ bidCfg r0.data = cfgKey ∧
            bidEpochAcc r0.data = te.epKey ∧ bidEpochId r0.data = epEpochId eEp.data := by
        intro rk hRkEr
        have hRkIn := List.mem_of_mem_erase hRkEr
        have hRkNeRec : rk ≠ recKey := fun he => by
          rw [he] at hRkEr
          exact not_mem_erase_of_nodup hEEpRNd hRkEr
        obtain ⟨r0, hRLk, hROwn, hRSz, hRMag, hRCfg, hREp, hRId⟩ := hEEpRecs rk hRkIn
        have hRkNeCfg : rk ≠ cfgKey := fun he => (hNotRec te hTeEpIn).1 (by
          rw [← he]
          exact hRkIn)
        have hRkNeQV : rk ≠ qv := fun he => (hNotRec te hTeEpIn).2 (by
          dsimp only [qv] at he
          rw [← he]
          exact hRkIn)
        have hRkNeEp : rk ≠ epKey := fun he => by
          rw [he, ← hTeEpEq, hEEpLk] at hRLk
          cases hRLk
          rw [hEEpSz] at hRSz
          exact absurd hRSz (by decide)
        obtain ⟨r', hRLk', hROwn', hRData'⟩ :=
          hDataOwnPres rk r0 hRLk hRkNeCfg hRkNeEp hRkNeRec hRkNeQV (by
            rw [hRSz]
            decide)
        exact ⟨r0, r', hRLk, hRLk', hROwn', hRData', hROwn, hRSz, hRMag, hRCfg, hREp, hRId⟩
      have hErBidSum : ((te.liveRecs.erase recKey).map (fun rk =>
          (bidAmount ((runReward c pid ms sg ix).acctOrEmpty rk).data).toNat)).sum =
          (epTotalBids ep'.data).toNat - (epClaimedBids ep'.data).toNat := by
        have hEqPre : ((te.liveRecs.erase recKey).map (fun rk =>
            (bidAmount ((runReward c pid ms sg ix).acctOrEmpty rk).data).toNat)).sum =
          ((te.liveRecs.erase recKey).map (fun rk =>
            (bidAmount (c.acctOrEmpty rk).data).toNat)).sum :=
          list_sum_map_eq_of_forall fun rk hRk => by
            obtain ⟨r0, r', hRLk, hRLk', _, hRD', _⟩ := hRecPres rk hRk
            rw [acctOrEmpty_of_some hRLk', acctOrEmpty_of_some hRLk, hRD']
        rw [hEqPre, hEpTb', hEpCb', u64_add_toNat_noWrap hCbNw]
        have hEr := list_sum_erase_eq (f := fun rk => (bidAmount (c.acctOrEmpty rk).data).toNat) hRecInTe
        rw [hEEpRSum] at hEr
        rw [← Nat.sub_sub, hEr]
        omega
      refine ⟨ep', hTeEpEq ▸ hEpLk', hEpOwn'.trans hEEpOwn, hEpSz', hEpMag'.trans hEEpMag,
        hEpCfg'.trans hEEpCfg,
        (by
          rw [hEpSet']
          exact (by decide : (1 : UInt8) ≤ 1)),
        hEpTb' ▸ hCbLe,
        (by
          rw [hEpTb', hEpVb']
          exact hEEpTbVb),
        nodup_erase_of_nodup (a := recKey) hEEpRNd,
        fun rk hRk => by
          obtain ⟨r0, r', _, hRLk', hROwn', hRD', hROwn, hRSz, hRMag, hRCfg, hREp, hRId⟩ := hRecPres rk hRk
          exact ⟨r', hRLk', hROwn'.trans hROwn, hRD' ▸ hRSz, hRD' ▸ hRMag, hRD' ▸ hRCfg,
            hRD' ▸ hREp, hRD' ▸ (hRId.trans hEpId'.symm)⟩,
        hErBidSum,
        fun _ => ?_,
        (fun h0 => by
          rw [hEpSet'] at h0
          cases h0)⟩
      refine ⟨hEpQpPaid' ▸ hCqLePaid', ?_⟩
      rw [hEpQp', hEpTb', hEpVb', hEpQpPaid']
      have hPaySumEqPre : ((te.liveRecs.erase recKey).map (fun rk =>
          batchPayoutNat (epQuotePot eEp.data).toNat
            (bidAmount ((runReward c pid ms sg ix).acctOrEmpty rk).data).toNat
            (epTotalBids eEp.data).toNat (epVirtBids eEp.data).toNat)).sum =
        ((te.liveRecs.erase recKey).map (fun rk =>
          batchPayoutNat (epQuotePot eEp.data).toNat (bidAmount (c.acctOrEmpty rk).data).toNat
            (epTotalBids eEp.data).toNat (epVirtBids eEp.data).toNat)).sum :=
        list_sum_map_eq_of_forall fun rk hRk => by
          obtain ⟨r0, r', hRLk, hRLk', _, hRD', _⟩ := hRecPres rk hRk
          rw [acctOrEmpty_of_some hRLk', acctOrEmpty_of_some hRLk, hRD']
      rw [hPaySumEqPre]
      by_cases hAll : 0 < epTotalBids eEp.data ∧ epClaimedBids ep'.data = epTotalBids eEp.data
      · have hAllB0 : ((te.liveRecs.erase recKey).map (fun rk =>
            (bidAmount ((runReward c pid ms sg ix).acctOrEmpty rk).data).toNat)).sum = 0 := by
          rw [hErBidSum, hEpTb', hAll.2]
          omega
        have hZeroPay : ((te.liveRecs.erase recKey).map (fun rk =>
            batchPayoutNat (epQuotePot eEp.data).toNat (bidAmount (c.acctOrEmpty rk).data).toNat
              (epTotalBids eEp.data).toNat (epVirtBids eEp.data).toNat)).sum = 0 :=
          list_sum_zero_of_forall_zero fun rk hRk => by
            have hBk0 := list_map_zero_of_sum_zero hAllB0 rk hRk
            obtain ⟨r0, r', hRLk, hRLk', _, hRD', _⟩ := hRecPres rk hRk
            rw [acctOrEmpty_of_some hRLk', hRD', ← acctOrEmpty_of_some hRLk] at hBk0
            rw [hBk0]
            simp [batchPayoutNat]
        rw [hZeroPay]
        omega
      · have hNotAll : epTotalBids (c.acctOrEmpty epKey).data = 0 ∨
            epClaimedBids ep'.data ≠ epTotalBids (c.acctOrEmpty epKey).data := by
          rw [hEEp0]
          by_cases ht : epTotalBids eEp.data = 0
          · exact Or.inl ht
          · right
            intro he
            exact hAll ⟨UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => ht (UInt64.toNat_inj.mp hz)), he⟩
        have hCqAdd : epClaimedQuote ep'.data = epClaimedQuote eEp.data + pay := by
          have h := (hNotAllClaimed hNotAll).1
          dsimp only [pay]
          rw [hEEp0] at h ⊢
          exact h
        have hErP := list_sum_erase_eq
          (f := fun rk => batchPayoutNat (epQuotePot eEp.data).toNat (bidAmount (c.acctOrEmpty rk).data).toNat
            (epTotalBids eEp.data).toNat (epVirtBids eEp.data).toNat) hRecInTe
        have hCqNw : (epClaimedQuote eEp.data).toNat + pay.toNat < 2 ^ 64 := by
          have hLt := (epQuotePaid eEp.data).toNat_lt
          omega
        rw [hCqAdd, u64_add_toNat_noWrap hCqNw]
        omega
    · rw [ite_eq_right hIsEp]
      obtain ⟨e0, hELk, hEOwn, hESz, hEMag, hECfg, hESetLe, hECbLe, hETbVb, hRNd, hRecs, hRSum, hSet1, hSet0⟩ :=
        hEpOk te hTeIn
      have hTeNeCfg : te.epKey ≠ cfgKey := fun he => hCfgNotEp (List.mem_map.mpr ⟨te, hTeIn, he⟩)
      have hTeNeQV : te.epKey ≠ qv := fun he => hQVNotEp (List.mem_map.mpr ⟨te, hTeIn, he⟩)
      have hTeNeRec : te.epKey ≠ recKey := fun he => by
        rw [← he, acctOrEmpty_of_some hELk, hESz] at hRecSz0
        exact absurd hRecSz0 (by decide)
      obtain ⟨e', hELk', hEOwn', hED'⟩ :=
        hDataOwnPres te.epKey e0 hELk hTeNeCfg hIsEp hTeNeRec hTeNeQV (by
          rw [hESz]
          decide)
      have hRkPres : ∀ rk ∈ te.liveRecs,
          ∃ r0 r', c.accts rk = some r0 ∧ (runReward c pid ms sg ix).accts rk = some r' ∧
            r'.owner = r0.owner ∧ r'.data = r0.data := by
        intro rk hRk
        obtain ⟨r0, hRLk, _, hRSz, _, _, hREp, _⟩ := hRecs rk hRk
        have hRkNeCfg : rk ≠ cfgKey := fun he => (hNotRec te hTeIn).1 (by
          rw [← he]
          exact hRk)
        have hRkNeQV : rk ≠ qv := fun he => (hNotRec te hTeIn).2 (by
          dsimp only [qv] at he
          rw [← he]
          exact hRk)
        have hRkNeEp : rk ≠ epKey := fun he => by
          rw [he, ← hTeEpEq, hEEpLk] at hRLk
          cases hRLk
          rw [hEEpSz] at hRSz
          exact absurd hRSz (by decide)
        have hRkNeRec : rk ≠ recKey := fun he => by
          rw [he] at hRLk
          rw [acctOrEmpty_of_some hRLk] at hREp0
          exact hIsEp (hREp.symm.trans hREp0)
        obtain ⟨r', hRLk', hROwn', hRD'⟩ :=
          hDataOwnPres rk r0 hRLk hRkNeCfg hRkNeEp hRkNeRec hRkNeQV (by
            rw [hRSz]
            decide)
        exact ⟨r0, r', hRLk, hRLk', hROwn', hRD'⟩
      refine ⟨e', hELk', hEOwn'.trans hEOwn, hED' ▸ hESz, hED' ▸ hEMag, hED' ▸ hECfg,
        hED' ▸ hESetLe, hED' ▸ hECbLe, hED' ▸ hETbVb, hRNd,
        fun rk hRk => by
          obtain ⟨r0, hRLk, hRest⟩ := hRecs rk hRk
          obtain ⟨r0', r', hRLk0, hRLk', hROwn', hRD'⟩ := hRkPres rk hRk
          cases hRLk.symm.trans hRLk0
          exact ⟨r', hRLk', hROwn'.trans hRest.1, hRD' ▸ hRest.2.1, hRD' ▸ hRest.2.2.1,
            hRD' ▸ hRest.2.2.2.1, hRD' ▸ hRest.2.2.2.2.1, hRD' ▸ (hED' ▸ hRest.2.2.2.2.2)⟩,
        (by
          rw [hED']
          rw [list_sum_map_eq_of_forall
            (f := fun rk => (bidAmount ((runReward c pid ms sg ix).acctOrEmpty rk).data).toNat)
            (g := fun rk => (bidAmount (c.acctOrEmpty rk).data).toNat) fun rk hRk => by
              obtain ⟨r0, r', hRLk, hRLk', _, hRD'⟩ := hRkPres rk hRk
              rw [acctOrEmpty_of_some hRLk', acctOrEmpty_of_some hRLk, hRD']]
          exact hRSum),
        (fun h1 => by
          obtain ⟨hCqLe, hPaySum⟩ := hSet1 (hED' ▸ h1)
          refine ⟨hED' ▸ hCqLe, ?_⟩
          rw [hED']
          rw [list_sum_map_eq_of_forall
            (f := fun rk => batchPayoutNat (epQuotePot e0.data).toNat
              (bidAmount ((runReward c pid ms sg ix).acctOrEmpty rk).data).toNat
              (epTotalBids e0.data).toNat (epVirtBids e0.data).toNat)
            (g := fun rk => batchPayoutNat (epQuotePot e0.data).toNat
              (bidAmount (c.acctOrEmpty rk).data).toNat
              (epTotalBids e0.data).toNat (epVirtBids e0.data).toNat) fun rk hRk => by
              obtain ⟨r0, r', hRLk, hRLk', _, hRD'⟩ := hRkPres rk hRk
              rw [acctOrEmpty_of_some hRLk', acctOrEmpty_of_some hRLk, hRD']]
          exact hPaySum),
        fun h0 => by
          obtain ⟨hK, hAP, hQP, hCB, hCQ⟩ := hSet0 (hED' ▸ h0)
          exact ⟨hActEp' ▸ hK, hActQ' ▸ hAP, hActQ' ▸ (hED' ▸ hQP), hED' ▸ hCB, hED' ▸ hCQ⟩⟩
  · intro hActPos'
    obtain ⟨te, hTeIn, hTeKey, hTeSet0⟩ := hActEx (hActQ' ▸ hActPos')
    have hTeNeEp : te.epKey ≠ epKey := fun he => by
      rw [he, hEEp0, hEEpSet1'] at hTeSet0
      cases hTeSet0
    obtain ⟨e0, hELk, _, hESz, _⟩ := hEpOk te hTeIn
    have hTeNeCfg : te.epKey ≠ cfgKey := fun he => hCfgNotEp (List.mem_map.mpr ⟨te, hTeIn, he⟩)
    have hTeNeQV : te.epKey ≠ qv := fun he => hQVNotEp (List.mem_map.mpr ⟨te, hTeIn, he⟩)
    have hTeNeRec : te.epKey ≠ recKey := fun he => by
      rw [← he, acctOrEmpty_of_some hELk, hESz] at hRecSz0
      exact absurd hRecSz0 (by decide)
    have hD := hDataPres te.epKey e0 hELk hTeNeCfg hTeNeEp hTeNeRec hTeNeQV (by
      rw [hESz]
      decide)
    refine ⟨updTe te, List.mem_map.mpr ⟨te, hTeIn, rfl⟩, ?_, ?_⟩
    · dsimp only [updTe]
      rw [ite_eq_right hTeNeEp, hActEp']
      exact hTeKey
    · dsimp only [updTe]
      rw [ite_eq_right hTeNeEp, hD, ← acctOrEmpty_of_some hELk]
      exact hTeSet0
  · dsimp only [tracked']
    rw [List.map_map]
    have hUpdKey : ∀ te, (updTe te).epKey = te.epKey := fun te => by
      dsimp only [updTe]
      split
      · rfl
      · rfl
    have hSumUpd := list_sum_update_nodup
      (f := fun te =>
        let e0 := (c.acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)
      (g := fun te =>
        let e0 := ((runReward c pid ms sg ix).acctOrEmpty (updTe te).epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)
      (nodup_of_nodup_map TrackedEpoch.epKey hNdEp) hTeEpIn
      (fun te hTeIn hNe => by
        have hKeyNe : te.epKey ≠ epKey := fun he =>
          hNe (tracked_mem_unique hNdEp hTeIn hTeEpIn (he.trans hTeEpEq.symm))
        obtain ⟨e0, hELk, _, hESz, _⟩ := hEpOk te hTeIn
        have hTeNeCfg : te.epKey ≠ cfgKey := fun he => hCfgNotEp (List.mem_map.mpr ⟨te, hTeIn, he⟩)
        have hTeNeQV : te.epKey ≠ qv := fun he => hQVNotEp (List.mem_map.mpr ⟨te, hTeIn, he⟩)
        have hTeNeRec : te.epKey ≠ recKey := fun he => by
          rw [← he, acctOrEmpty_of_some hELk, hESz] at hRecSz0
          exact absurd hRecSz0 (by decide)
        have hD := hDataPres te.epKey e0 hELk hTeNeCfg hKeyNe hTeNeRec hTeNeQV (by
          rw [hESz]
          decide)
        show (let e0 := ((runReward c pid ms sg ix).acctOrEmpty (updTe te).epKey).data
          if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) =
          (let e0 := (c.acctOrEmpty te.epKey).data
          if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)
        rw [hUpdKey, hD, acctOrEmpty_of_some hELk])
    have hPreEp : (let e0 := (c.acctOrEmpty teEp.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) =
        (epQuotePaid eEp.data).toNat - (epClaimedQuote eEp.data).toNat := by
      dsimp only
      rw [hTeEpEq, hEEp0, hEEpSet1']
      rfl
    have hPostEp : (let e0 := ((runReward c pid ms sg ix).acctOrEmpty (updTe teEp).epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) =
        (epQuotePaid eEp.data).toNat - (epClaimedQuote ep'.data).toNat := by
      dsimp only
      rw [hUpdKey, hTeEpEq, acctOrEmpty_of_some hEpLk', hEpSet', hEpQpPaid', hEEp0]
      rfl
    dsimp only at hSumUpd hPendSum
    rw [hPreEp, hPostEp] at hSumUpd
    rw [hEEp0] at hCqMono hRollEq hConsEq
    change (tracked.map (fun te =>
      let e0 := ((runReward c pid ms sg ix).acctOrEmpty (updTe te).epKey).data
      if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0)).sum ≤ _
    dsimp only
    omega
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
    have hkNeRec : k ≠ recKey := fun he => by
      rw [he, hRecNone'] at hLk
      cases hLk
    have hPreSome : c.accts k = some (c.acctOrEmpty k) ∧
        (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data = r0.data := by
      by_cases hkBid : k = bidderKey
      · rcases hkBid with rfl
        rw [hBidLk'] at hLk
        cases hLk
        have hD : (c.acctOrEmpty k).data = bid'.data := hBidData'.symm
        have hO : (c.acctOrEmpty k).owner = pid := hBidOwn'.symm.trans hOwn
        have hSome : c.accts k = some (c.acctOrEmpty k) := by
          cases hL : c.accts k with
          | none =>
            have hEmp : (c.acctOrEmpty k).data = ByteArray.empty := by simp [Chain.acctOrEmpty, hL]
            rw [hEmp] at hD
            rw [← hD] at hRMag
            exact absurd hRMag (by decide)
          | some a => simp [Chain.acctOrEmpty, hL]
        exact ⟨hSome, hO, hD⟩
      · by_cases hp : 0 < pay
        · obtain ⟨⟨v', hVLk', hVSz', _⟩, _, hDstPost, hFr6⟩ := hPayPos hp
          have hkNeQV : k ≠ qv := fun he => by
            rw [he, hVLk'] at hLk
            cases hLk
            rw [hVSz'] at hSz
            exact absurd hSz (by decide)
          have hkNeDst : k ≠ dstKey := fun he => by
            have h165 := hDstPost r0 (he ▸ hLk)
            rw [h165] at hSz
            exact absurd hSz (by decide)
          rw [hFr6 k hkNeCfg hkNeEp hkNeRec hkBid hkNeQV hkNeDst] at hLk
          exact ⟨by
              rw [acctOrEmpty_of_some hLk]
              exact hLk,
            by
              rw [acctOrEmpty_of_some hLk]
              exact hOwn,
            by rw [acctOrEmpty_of_some hLk]⟩
        · have hp0 : pay = 0 := UInt64.toNat_inj.mp
            (Nat.eq_zero_of_not_pos fun h => hp (UInt64.lt_iff_toNat_lt.mpr h))
          rw [(hPayZero hp0).2 k hkNeCfg hkNeEp hkNeRec hkBid] at hLk
          exact ⟨by
              rw [acctOrEmpty_of_some hLk]
              exact hLk,
            by
              rw [acctOrEmpty_of_some hLk]
              exact hOwn,
            by rw [acctOrEmpty_of_some hLk]⟩
    obtain ⟨te, hTeIn, hEpEq, hRkIn⟩ :=
      hCov k (c.acctOrEmpty k) hPreSome.1 hPreSome.2.1 (hPreSome.2.2 ▸ hSz)
        (hPreSome.2.2 ▸ hRMag) (hPreSome.2.2 ▸ hRCfg)
    refine ⟨updTe te, List.mem_map.mpr ⟨te, hTeIn, rfl⟩, ?_, ?_⟩
    · dsimp only [updTe]
      rw [hPreSome.2.2] at hEpEq
      split
      · exact hEpEq
      · exact hEpEq
    · dsimp only [updTe]
      split
      · dsimp only
        exact mem_erase_of_ne hRkIn hkNeRec
      · exact hRkIn

/-! ### Reachability Induction & Promise 13 Proof -/

private theorem rewardReachable_ledgerStrong {pid cfgKey : Pubkey} {c : Chain}
    (hR : RewardReachable pid cfgKey c) :
    ∃ tracked, RewardLedgerStrong c pid cfgKey tracked := by
  induction hR with
  | genesis c0 ms sg ix hB hLive hPos hOp hHead hFresh hOk =>
    obtain ⟨cfg', hCfgLk', hCfgOwn', hCfgSz', hMag', hBm', hMin', hRLo', hRHi', hQVNeTE',
      hCfgNeQV', hQVSz', hAct0', hRoll0', hPend0', hFrame'⟩ :=
      initReward_genesis_ledger hB hLive hPos hOp hHead hOk
    refine ⟨[], ⟨⟨cfg', hCfgLk', hCfgOwn', hCfgSz', hMag', hBm', hMin', hRLo', hRHi', hQVNeTE',
      (by
        rw [hAct0', hRoll0', hPend0']
        exact Nat.zero_le _),
      List.nodup_nil, List.not_mem_nil, List.not_mem_nil,
      (fun _ h => False.elim (List.not_mem_nil h)),
      (fun _ h => False.elim (List.not_mem_nil h)),
      (fun hPos0 => by
        rw [hAct0'] at hPos0
        exact absurd hPos0 (by decide)),
      (by simp),
      (fun k r0 hLk hOwn hSz hRMag hRCfg => by
        have hkNeCfg : k ≠ cfgKey := fun he => by
          rw [he, hCfgLk'] at hLk
          cases hLk
          rw [hCfgSz'] at hSz
          exact absurd hSz (by decide)
        rw [hFrame' k hkNeCfg] at hLk
        exact absurd hRCfg (hFresh k r0 hLk hOwn hSz hRMag))⟩,
      ⟨cfg', hCfgLk', hCfgNeQV', hQVSz'⟩⟩⟩
  | advanceSlot _ _ _ ih => exact ih
  | startEpochFunded _ hStep ih =>
    obtain ⟨tracked, hInv⟩ := ih
    exact ledgerStrong_step_startFunded hInv hStep
  | step _ hStep ih =>
    obtain ⟨tracked, hInv⟩ := ih
    rcases hStep with ⟨ms, sg, ix, S, hLive, hNe2022, hPos, hHead, hOps, hOp2, hOp3, hOk, hC'⟩
    rcases hOps with h1 | h2 | h3 | h4
    · exact ledgerStrong_step_start hInv S hLive hPos h1 hHead hOk hC'
    · exact ledgerStrong_step_bid hInv S hLive hNe2022 hPos h2 hHead (hOp2 h2) hOk hC'
    · exact ledgerStrong_step_settle hInv S hLive hNe2022 hPos h3 hHead (hOp3 h3).1 (hOp3 h3).2 hOk hC'
    · exact ledgerStrong_step_claim hInv S hLive hNe2022 hPos h4 hHead hOk hC'

theorem rewardLedgerReachable_proved : RewardLedgerReachable := by
  constructor
  · intro pid cfgKey c hR
    obtain ⟨tracked, hLed, _⟩ := rewardReachable_ledgerStrong hR
    exact ⟨tracked, hLed⟩
  · intro pid cfgKey c tracked te rk cfg0 ep0 rec0 hLed hTeIn hRkIn hCfg0 hEp0 hRec0 hSet1
    rcases hLed with ⟨cfg0', hCfg0', _, _, _, _, _, _, _, _, hSolv, _, _, _, _, hEpOk, _, hPendSum, _⟩
    cases hCfg0.symm.trans hCfg0'
    obtain ⟨ep0', hEp0', _, _, _, _, _, hCbLe, hTbVb, _, hRecs, hRSum, hSet1Ok, _⟩ := hEpOk te hTeIn
    cases hEp0.symm.trans hEp0'
    obtain ⟨hCqLe, hPaySum⟩ := hSet1Ok hSet1
    have hBidLeSum := list_le_sum_of_mem
      (f := fun k => (bidAmount (c.acctOrEmpty k).data).toNat) hRkIn
    rw [acctOrEmpty_of_some hRec0, hRSum] at hBidLeSum
    have hCbLeN := UInt64.le_iff_toNat_le.mp hCbLe
    have hPayLeSum := list_le_sum_of_mem
      (f := fun k => batchPayoutNat (epQuotePot ep0.data).toNat (bidAmount (c.acctOrEmpty k).data).toNat
        (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat) hRkIn
    rw [acctOrEmpty_of_some hRec0] at hPayLeSum
    have hPayEq : (claimPayU64 ep0 rec0).toNat =
        batchPayoutNat (epQuotePot ep0.data).toNat (bidAmount rec0.data).toNat
          (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat := by
      unfold claimPayU64
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
      have hLeQ := batchPayoutNat_le_quotePot (Q := (epQuotePot ep0.data).toNat)
        (b := (bidAmount rec0.data).toNat) (B := (epTotalBids ep0.data).toNat)
        (Bv := (epVirtBids ep0.data).toNat) (by omega)
      have hQLt := (epQuotePot ep0.data).toNat_lt
      change batchPayoutNat (epQuotePot ep0.data).toNat (bidAmount rec0.data).toNat
        (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat < 2 ^ 64
      omega
    have hPendLe := list_le_sum_of_mem
      (f := fun te =>
        let e0 := (c.acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) hTeIn
    have hPendAtTe : (let e0 := (c.acctOrEmpty te.epKey).data
        if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat else 0) =
        (epQuotePaid ep0.data).toNat - (epClaimedQuote ep0.data).toNat := by
      dsimp only
      rw [acctOrEmpty_of_some hEp0, hSet1]
      rfl
    rw [hPendAtTe] at hPendLe
    exact ⟨hSolv, by omega, by omega, by omega, hTbVb⟩

/-! ### Composed Reachable-State Forward `ClaimQuote` Liveness -/

theorem reachableClaimQuoteForwardLiveness_proved : ReachableClaimQuoteForwardLiveness := by
  intro c pid cfg ep rec bidder auth qVault dstTok qMint cfg0 ep0 rec0 bid0 v0 dst0 m0
  intro ms pay dust hReach S hLive hAc hPre hHeadroom hPosPre
  rcases hAc with ⟨hCfg0, hEp0, hRec0, hBid0, hV0, hDst0, hM0⟩
  rcases hPre with ⟨hCfgLam, hEpLam, hBidLam, hRecOwn, hRecSz, hRMag, hRCfg, hREp, hRBid,
    hSet1, hQV, hQM, hM0Own, hV0Own⟩
  obtain ⟨tracked, hLed⟩ := rewardLedgerReachable_proved.1 pid cfg c hReach
  rcases hLed with ⟨cfg0', hCfg0', hCfgOwn, hCfgSz, hMag0, hBm0, hMin0, hRLo, hRHi, hQVNeTE,
    hSolv0, hNdEp, hCfgNotEp, hQVNotEp, hNotRec, hEpOk, hActEx, hPendSum, hCov⟩
  cases hCfg0.symm.trans hCfg0'
  obtain ⟨te, hTeIn, hTeEp, hRecIn⟩ := hCov rec rec0 hRec0 hRecOwn hRecSz hRMag hRCfg
  have hTeEpEq : te.epKey = ep := hTeEp.trans hREp
  obtain ⟨ep0', hEp0', hEpOwn, hEpSz, hEpMag, hEpCfg, _, _, _, _, hRecs, _⟩ := hEpOk te hTeIn
  have hEp0Te : c.accts te.epKey = some ep0 := hTeEpEq.symm ▸ hEp0
  cases hEp0'.symm.trans hEp0Te
  obtain ⟨rec0', hRec0', _, _, _, _, _, hRId⟩ := hRecs rec hRecIn
  cases hRec0'.symm.trans hRec0
  have hLedFull : RewardLedger c pid cfg tracked :=
    ⟨cfg0, hCfg0, hCfgOwn, hCfgSz, hMag0, hBm0, hMin0, hRLo, hRHi, hQVNeTE,
      hSolv0, hNdEp, hCfgNotEp, hQVNotEp, hNotRec, hEpOk, hActEx, hPendSum, hCov⟩
  obtain ⟨hSolv, hCbLe, hCqLe, hPendGe, hTbVb⟩ :=
    rewardLedgerReachable_proved.2 pid cfg c tracked te rec cfg0 ep0 rec0
      hLedFull hTeIn hRecIn hCfg0 hEp0Te hRec0 hSet1
  rw [← hQV, acctOrEmpty_of_some hV0] at hSolv
  exact claimQuoteForwardLiveness_proved c pid cfg ep rec bidder auth qVault dstTok qMint
    cfg0 ep0 rec0 bid0 v0 dst0 m0 S hLive
    ⟨hCfg0, hEp0, hRec0, hBid0, hV0, hDst0, hM0⟩
    ⟨hCfgOwn, hCfgSz, hCfgLam, hEpOwn, hEpSz, hEpLam, hRecOwn, hRecSz, hBidLam⟩
    ⟨hMag0, hEpMag, hEpCfg, hSet1, hRMag, hRCfg, hREp, hRBid, hRId, hQV, hQM⟩
    ⟨hM0Own, hV0Own⟩
    ⟨⟨hSolv, hCbLe, hCqLe, hPendGe, hTbVb⟩, hHeadroom.1, hHeadroom.2⟩
    hPosPre

end Percolator.Reward.Proofs
