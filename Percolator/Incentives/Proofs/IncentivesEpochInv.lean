import Percolator.Incentives.Proofs.IncentivesEpochInvSteps
import Percolator.Incentives.Proofs.IncentivesEpochInvOp68

/-!
# Percolator.Incentives.Proofs.IncentivesEpochInv

Complete inductive proof of `EpochCapSumInv` (Item 4):
1. Genesis (`Op 0`, both `ix.size = 113` and multi-target `ix.size > 113`) establishes
   `EpochCapState` with `pools = []`.
2. Monotonic slot advance preserves `EpochCapState`.
3. Every `Percolator.IncentivesModule.dispatch` transaction (ALL opcodes `0..8` and unknown/empty)
   preserves `EpochCapState` and monotonically extends `pools`.
4. Soundness: every `EpochCapState` implies
   `Σ p.epochMintCap ≤ base ≤ cfg.terminalEpochMint` and
   `Σ p.totalMinted ≤ base ≤ cfg.terminalEpochMint`.
-/

namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractIncentivesSpecs

/-! ### Part 1: Genesis (`Op 0`, both `ix.size = 113` and `ix.size > 113`) -/

private theorem epochCapSumInv_genesis :
    ∀ c pid cfg mint tokProg rest sg ix epoch,
      let ms := cfg :: mint :: tokProg :: rest
      pid ≠ systemProgId → LocalTxSetup c ms sg ix pid → IncLive c ms →
      113 ≤ ix.size → byteArrayRead ix 0 = 0 → incOk c pid ms sg ix = true →
      (∀ tk, (c.acctOrEmpty tk).owner = pid → (c.acctOrEmpty tk).data.size = IncentiveTarget.size.toNat →
        (tgtOf c tk).magic = INC_TARGET_MAGIC → (tgtOf c tk).cfg ≠ cfg.key) →
      (∀ pk, (c.acctOrEmpty pk).owner = pid → (c.acctOrEmpty pk).data.size = EpochPool.size.toNat →
        (poolOf c pk).magic = INC_POOL_MAGIC → (poolOf c pk).cfg ≠ cfg.key) →
      ∃ targets, EpochCapState (runInc c pid ms sg ix) pid cfg.key epoch targets [] := by
  intro c pid cfg mint tokProg rest sg ix epoch ms hNeSys S hLive hLen hTag hOk hNoT hNoP
  obtain ⟨cfg', _, _, _, targets, hMsEq, _, _, _, _,
    hCfgSome, hCfgOwn, hCfgSz, hCfgMag, hEpPos, hInitLe, _, hResLe,
    hTNd, _, hTAll, hTSum, hFr⟩ :=
    op0_epoch_inv_spec S hLive (by omega) hTag hOk
  have hCfgEq : cfg' = cfg := (List.cons.inj hMsEq).1.symm
  subst hCfgEq
  refine ⟨targets, hNeSys, hCfgSome, hCfgOwn, hCfgSz, hCfgMag, hEpPos, hInitLe, hResLe,
    hTNd, fun tk htk => (hTAll tk htk).2, ?_, hTSum, List.nodup_nil, List.nodup_nil,
    fun _ h => False.elim (List.not_mem_nil h), ?_, fun _ => rfl,
    fun _ _ _ h => False.elim (List.not_mem_nil h), Nat.zero_le _⟩
  · intro tk hO hSz hM hC
    by_cases hIn : tk ∈ targets
    · exact hIn
    · by_cases h0 : tk = cfg'.key
      · subst h0
        rw [hCfgSz] at hSz
        exact absurd hSz (by decide)
      · have hEq := hFr tk h0 hIn
        have hA : (runInc c pid ms sg ix).acctOrEmpty tk = c.acctOrEmpty tk := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hTEq : tgtOf (runInc c pid ms sg ix) tk = tgtOf c tk := by
          unfold tgtOf
          rw [hA]
        exact absurd (hTEq ▸ hC) (hNoT tk (hA ▸ hO) (hA ▸ hSz) (hTEq ▸ hM))
  · intro pk hO hSz hM hC _
    by_cases h0 : pk = cfg'.key
    · subst h0
      rw [hCfgSz] at hSz
      exact absurd hSz (by decide)
    · by_cases hIn : pk ∈ targets
      · have hSzT := (hTAll pk hIn).2.2.2.1
        rw [hSzT] at hSz
        exact absurd hSz (by decide)
      · have hEq := hFr pk h0 hIn
        have hA : (runInc c pid ms sg ix).acctOrEmpty pk = c.acctOrEmpty pk := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hPEq : poolOf (runInc c pid ms sg ix) pk = poolOf c pk := by
          unfold poolOf
          rw [hA]
        exact absurd (hPEq ▸ hC) (hNoP pk (hA ▸ hO) (hA ▸ hSz) (hPEq ▸ hM))

/-! ### Part 2: Monotonic Slot Advance -/

private theorem epochCapSumInv_slot :
    ∀ c pid cfgKey epoch targets pools slot',
      EpochCapState c pid cfgKey epoch targets pools → c.slot.toNat ≤ slot'.toNat →
      EpochCapState { c with slot := slot' } pid cfgKey epoch targets pools := by
  intro c pid cfgKey epoch targets pools slot' hSt hLe
  obtain ⟨hNeSys, hCS, hCO, hCSz, hCM, hEpPos, hILe, hRLe, hTNd, hTAll, hTCl, hTSum,
    hPFNd, hPSNd, hPAll, hPCl, hFut, hCur, hSum⟩ := hSt
  refine ⟨hNeSys, hCS, hCO, hCSz, hCM, hEpPos, hILe, hRLe, hTNd, hTAll, hTCl, hTSum,
    hPFNd, hPSNd, hPAll, hPCl, ?_, ?_, hSum⟩
  · intro hF'
    apply hFut
    rcases hF' with hLt | hDivLt
    · exact Or.inl (Nat.lt_of_le_of_lt hLe hLt)
    · by_cases hGen : c.slot.toNat < (cfgOf c cfgKey).genesisSlot.toNat
      · exact Or.inl hGen
      · exact Or.inr (Nat.lt_of_le_of_lt
          (Nat.div_le_div_right (Nat.sub_le_sub_right hLe _)) hDivLt)
  · intro hGe' hEq' tp htp
    by_cases hLt : c.slot.toNat < (cfgOf c cfgKey).genesisSlot.toNat ∨
        (c.slot.toNat - (cfgOf c cfgKey).genesisSlot.toNat) /
          (cfgOf c cfgKey).epochLenSlots.toNat < epoch.toNat
    · have hNil := hFut hLt
      rw [hNil] at htp
      exact False.elim (List.not_mem_nil htp)
    · obtain ⟨hNotGen, hNotDiv⟩ := not_or.mp hLt
      have hGe : (cfgOf c cfgKey).genesisSlot.toNat ≤ c.slot.toNat := Nat.le_of_not_lt hNotGen
      have hGeEp : epoch.toNat ≤ (c.slot.toNat - (cfgOf c cfgKey).genesisSlot.toNat) /
          (cfgOf c cfgKey).epochLenSlots.toNat := Nat.le_of_not_lt hNotDiv
      have hMono : (c.slot.toNat - (cfgOf c cfgKey).genesisSlot.toNat) /
          (cfgOf c cfgKey).epochLenSlots.toNat ≤
          (slot'.toNat - (cfgOf c cfgKey).genesisSlot.toNat) /
          (cfgOf c cfgKey).epochLenSlots.toNat :=
        Nat.div_le_div_right (Nat.sub_le_sub_right hLe _)
      have hEq : (c.slot.toNat - (cfgOf c cfgKey).genesisSlot.toNat) /
          (cfgOf c cfgKey).epochLenSlots.toNat = epoch.toNat := by
        change (slot'.toNat - (cfgOf c cfgKey).genesisSlot.toNat) /
            (cfgOf c cfgKey).epochLenSlots.toNat = epoch.toNat at hEq'
        omega
      exact hCur hGe hEq tp htp

/-! ### Op 8 (`VetoPendingActivation`) Step -/

private theorem step_op8 {c : Chain} {pid cfgKey : Pubkey} {epoch : UInt64}
    {targets : List Pubkey} {pools : List (Pubkey × Pubkey)}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSt : EpochCapState c pid cfgKey epoch targets pools)
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 8) (hOk : incOk c pid ms sg ix = true) :
    ∃ targets' pools',
      EpochCapState (runInc c pid ms sg ix) pid cfgKey epoch targets' pools' ∧
      (∀ tp ∈ pools, tp ∈ pools') := by
  obtain ⟨cfg, origProp, target, rest, _, _, hCfgSz, _, hEpPos, _,
    hCfgSome', hCfgOwn', hCfgSz', hFrz, hKinds, hK0, hK1, hK2, hFr⟩ :=
    op8_epoch_inv_spec S hLive hLen hTag hOk
  let c' := runInc c pid ms sg ix
  have hSlot : c'.slot = c.slot := runInc_slot c pid ms sg ix
  have hCfgNotTgt : ∀ tk ∈ targets, tk ≠ cfg.key := fun tk htk hE => by
    have hSz := (hSt.2.2.2.2.2.2.2.2.2.1 tk htk).2.2.1
    rw [hE, hCfgSz] at hSz
    exact absurd hSz (by decide)
  have hCfgNotPool : ∀ tp ∈ pools, tp.2 ≠ cfg.key := fun tp htp hE => by
    have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.1
    rw [hE, hCfgSz] at hSz
    exact absurd hSz (by decide)
  rcases hKinds with hk2 | hk0 | hk1
  · obtain ⟨hResEq, hTgtFr⟩ := hK2 hk2
    have hFr1 : ∀ k, k ≠ cfg.key → c'.accts k = c.accts k := fun k hk1' => by
      by_cases hk2' : k = target.key
      · exact hk2' ▸ hTgtFr
      · exact hFr k hk1' hk2'
    by_cases hSame : cfg.key = cfgKey
    · subst hSame
      refine ⟨targets, pools, epochCapState_of_preserved hSt hSlot
        ⟨hCfgSome', hCfgOwn', hCfgSz', hFrz, hResEq⟩
        (fun tk htk => by
          have hEq := hFr1 tk (hCfgNotTgt tk htk)
          have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hPre := hSt.2.2.2.2.2.2.2.2.2.1 tk htk
          refine ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1, ?_⟩
          unfold tgtOf
          rw [hA])
        (fun tk hO hSz hM hC => by
          have hEq := hFr1 tk fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide)
          have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hTEq : tgtOf c' tk = tgtOf c tk := by
            unfold tgtOf
            rw [hA]
          exact hSt.2.2.2.2.2.2.2.2.2.2.1 tk (hA ▸ hO) (hA ▸ hSz) (hTEq ▸ hM) (hTEq ▸ hC))
        (fun tp htp => by
          have hEq := hFr1 tp.2 (hCfgNotPool tp htp)
          have hA : c'.acctOrEmpty tp.2 = c.acctOrEmpty tp.2 := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hPEq : poolOf c' tp.2 = poolOf c tp.2 := by
            unfold poolOf
            rw [hA]
          have hPre := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp
          exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
            hPEq ▸ hPre.2.2.2.1, hPEq ▸ hPre.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.1,
            hPEq ▸ hPre.2.2.2.2.2.2.1, congrArg EpochPool.epochMintCap hPEq,
            hPEq ▸ hPre.2.2.2.2.2.2.2.2⟩)
        (fun pk hO hSz hM hC hE => by
          have hEq := hFr1 pk fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide)
          have hA : c'.acctOrEmpty pk = c.acctOrEmpty pk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hPEq : poolOf c' pk = poolOf c pk := by
            unfold poolOf
            rw [hA]
          rw [hPEq]
          exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hA ▸ hO) (hA ▸ hSz)
            (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hE)),
        fun _ h => h⟩
    · refine ⟨targets, pools, epochCapState_of_unchanged hSt hSlot
        (hFr1 cfgKey (Ne.symm hSame))
        (fun tk htk => hFr1 tk (hCfgNotTgt tk htk))
        (fun tp htp => hFr1 tp.2 (hCfgNotPool tp htp))
        (fun tk _ hSz _ _ => hFr1 tk fun h => by
          rw [h, hCfgSz'] at hSz
          exact absurd hSz (by decide))
        (fun pk _ hSz _ _ _ => hFr1 pk fun h => by
          rw [h, hCfgSz'] at hSz
          exact absurd hSz (by decide)),
        fun _ h => h⟩
  · obtain ⟨hTgtOwn, hTgtSz, hTgtMag, hTgtCfg, hTgtAct0, hCurLt, hTgtSz', hTgtMag0',
      _, hResCons⟩ := hK0 hk0
    have hTgtNeCfg : target.key ≠ cfgKey := fun hE => by
      have hCSz := hSt.2.2.2.1
      rw [← hE, hTgtSz] at hCSz
      exact absurd hCSz (by decide)
    have hTgtNotPool : ∀ tp ∈ pools, tp.2 ≠ target.key := fun tp htp hE => by
      have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.1
      rw [hE, hTgtSz] at hSz
      exact absurd hSz (by decide)
    by_cases hSame : cfg.key = cfgKey
    · subst hSame
      obtain ⟨hNeSys, _, _, _, hCM, _, hILe, hRLe, hTNd, hTAll, hTCl, hTSum,
        hPFNd, hPSNd, hPAll, hPCl, hFut, hCur, hCapSum⟩ := hSt
      obtain ⟨hMag', _, _, _, _, _, hInit', hRamp', hTerm', hEp', hGen', _, _⟩ := hFrz
      have hTgtIn : target.key ∈ targets := hTCl target.key hTgtOwn hTgtSz hTgtMag hTgtCfg
      have hBaseEq : incBaseMint (cfgOf c' cfg.key).initEpochMint.toNat
          (cfgOf c' cfg.key).rampStep.toNat (cfgOf c' cfg.key).terminalEpochMint.toNat epoch.toNat =
          incBaseMint (cfgOf c cfg.key).initEpochMint.toNat
            (cfgOf c cfg.key).rampStep.toNat (cfgOf c cfg.key).terminalEpochMint.toNat epoch.toNat := by
        rw [hInit', hRamp', hTerm']
      refine ⟨targets.erase target.key, pools,
        ⟨hNeSys, hCfgSome', hCfgOwn', hCfgSz', hMag'.trans hCM, hEp'.symm ▸ hEpPos,
          ?_, by omega, List.Nodup.erase target.key hTNd, ?_, ?_, ?_,
          hPFNd, hPSNd, ?_, ?_, ?_, ?_, hBaseEq.symm ▸ ?_⟩,
        fun _ h => h⟩
      · rw [hInit', hTerm']
        exact hILe
      · intro tk htk
        have hNeT : tk ≠ target.key := fun hE => by
          subst hE
          exact (List.Nodup.not_mem_erase hTNd) htk
        have hInT := List.mem_of_mem_erase htk
        have hEq := hFr tk (hCfgNotTgt tk hInT) hNeT
        have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hTEq : tgtOf c' tk = tgtOf c tk := by
          unfold tgtOf
          rw [hA]
        have hPre := hTAll tk hInT
        exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
          hTEq ▸ hPre.2.2.2.1, hTEq ▸ hPre.2.2.2.2⟩
      · intro tk hO hSz hM hC
        have hNeT : tk ≠ target.key := fun hE => by
          subst hE
          rw [hTgtMag0'] at hM
          exact absurd hM (by decide)
        have hNeC : tk ≠ cfg.key := fun h => by
          rw [h, hCfgSz'] at hSz
          exact absurd hSz (by decide)
        have hEq := hFr tk hNeC hNeT
        have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hTEq : tgtOf c' tk = tgtOf c tk := by
          unfold tgtOf
          rw [hA]
        have hIn := hTCl tk (hA ▸ hO) (hA ▸ hSz) (hTEq ▸ hM) (hTEq ▸ hC)
        exact (List.mem_erase_of_ne hNeT).mpr hIn
      · have hErOld := sum_map_erase_add (fun tk => tgtBound (tgtOf c tk)) targets target.key hTNd hTgtIn
        have hRestEq : ((targets.erase target.key).map fun tk => tgtBound (tgtOf c' tk)) =
            ((targets.erase target.key).map fun tk => tgtBound (tgtOf c tk)) :=
          List.map_congr_left fun tk htk => by
            have hNeT : tk ≠ target.key := fun hE => by
              subst hE
              exact (List.Nodup.not_mem_erase hTNd) htk
            have hInT := List.mem_of_mem_erase htk
            have hEq := hFr tk (hCfgNotTgt tk hInT) hNeT
            unfold tgtOf Chain.acctOrEmpty
            rw [hEq]
        rw [hRestEq]
        omega
      · intro tp htp
        have hEq := hFr tp.2 (hCfgNotPool tp htp) (hTgtNotPool tp htp)
        have hA : c'.acctOrEmpty tp.2 = c.acctOrEmpty tp.2 := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hPEq : poolOf c' tp.2 = poolOf c tp.2 := by
          unfold poolOf
          rw [hA]
        have hPre := hPAll tp htp
        exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
          hPEq ▸ hPre.2.2.2.1, hPEq ▸ hPre.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.1,
          hPEq ▸ hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.2.2.2⟩
      · intro pk hO hSz hM hC hE
        have hNeC : pk ≠ cfg.key := fun h => by
          rw [h, hCfgSz'] at hSz
          exact absurd hSz (by decide)
        have hNeT : pk ≠ target.key := fun h => by
          rw [h, hTgtSz'] at hSz
          exact absurd hSz (by decide)
        have hEq := hFr pk hNeC hNeT
        have hA : c'.acctOrEmpty pk = c.acctOrEmpty pk := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hPEq : poolOf c' pk = poolOf c pk := by
          unfold poolOf
          rw [hA]
        rw [hPEq]
        exact hPCl pk (hA ▸ hO) (hA ▸ hSz) (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hE)
      · intro hF
        rw [hSlot, hGen', hEp'] at hF
        exact hFut hF
      · intro hGe hEq tp htp
        rw [hSlot, hGen'] at hGe
        rw [hSlot, hGen', hEp'] at hEq
        have hPre := hCur hGe hEq tp htp
        have hPEq : poolOf c' tp.2 = poolOf c tp.2 := by
          unfold poolOf Chain.acctOrEmpty
          rw [hFr tp.2 (hCfgNotPool tp htp) (hTgtNotPool tp htp)]
        rw [hPEq, hBaseEq]
        by_cases hEqT : tp.1 = target.key
        · rw [hEqT] at hPre
          have hEff0 : effValue (tgtOf c target.key).activeWeight (tgtOf c target.key).pendingWeight
              (tgtOf c target.key).pendingActivateEpoch epoch = 0 := by
            rw [effValue_before_activate _ _ _ _ (by omega), hTgtAct0]
          have hCap0 : (poolOf c tp.2).epochMintCap.toNat = 0 := by
            have hLe := hPre.2
            rw [hEff0] at hLe
            change _ ≤ _ * 0 / 10_000 at hLe
            omega
          refine ⟨fun h => absurd h (by omega), ?_⟩
          rw [hCap0]
          exact Nat.zero_le _
        · by_cases hPos : 0 < (poolOf c tp.2).epochMintCap.toNat
          · have hMem := hPre.1 hPos
            have hTEq : tgtOf c' tp.1 = tgtOf c tp.1 := by
              unfold tgtOf Chain.acctOrEmpty
              rw [hFr tp.1 (hCfgNotTgt tp.1 hMem) hEqT]
            exact ⟨fun _ => (List.mem_erase_of_ne hEqT).mpr hMem, hTEq ▸ hPre.2⟩
          · have hZ : (poolOf c tp.2).epochMintCap.toNat = 0 := by omega
            refine ⟨fun h => absurd h hPos, ?_⟩
            rw [hZ]
            exact Nat.zero_le _
      · have hMap : pools.map (fun tp => (poolOf c' tp.2).epochMintCap.toNat) =
            pools.map (fun tp => (poolOf c tp.2).epochMintCap.toNat) :=
          List.map_congr_left fun tp htp => by
            unfold poolOf Chain.acctOrEmpty
            rw [hFr tp.2 (hCfgNotPool tp htp) (hTgtNotPool tp htp)]
        rw [hMap]
        exact hCapSum
    · have hTgtNotIn : target.key ∉ targets := fun hMem =>
        hSame (hTgtCfg.symm.trans (hSt.2.2.2.2.2.2.2.2.2.1 target.key hMem).2.2.2.2)
      refine ⟨targets, pools, epochCapState_of_unchanged hSt hSlot
        (hFr cfgKey (Ne.symm hSame) hTgtNeCfg.symm)
        (fun tk htk => hFr tk (hCfgNotTgt tk htk) fun hE => hTgtNotIn (hE ▸ htk))
        (fun tp htp => hFr tp.2 (hCfgNotPool tp htp) (hTgtNotPool tp htp))
        (fun tk _ hSz hM _ => hFr tk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun h => by
            subst h
            rw [hTgtMag0'] at hM
            exact absurd hM (by decide)))
        (fun pk _ hSz _ _ _ => hFr pk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun h => by
            rw [h, hTgtSz'] at hSz
            exact absurd hSz (by decide))),
        fun _ h => h⟩
  · obtain ⟨hTgtOwn, hTgtSz, hTgtMag, hTgtCfg, hCurLt, hTgtSome', hTgtOwn', hTgtSz',
      hTgtMag', hTgtCfg', hActEq, _, hPA0, _, hBnd', hResCons⟩ := hK1 hk1
    have hTgtNeCfg : target.key ≠ cfgKey := fun hE => by
      have hCSz := hSt.2.2.2.1
      rw [← hE, hTgtSz] at hCSz
      exact absurd hCSz (by decide)
    have hTgtNotPool : ∀ tp ∈ pools, tp.2 ≠ target.key := fun tp htp hE => by
      have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.1
      rw [hE, hTgtSz] at hSz
      exact absurd hSz (by decide)
    by_cases hSame : cfg.key = cfgKey
    · subst hSame
      obtain ⟨hNeSys, _, _, _, hCM, _, hILe, hRLe, hTNd, hTAll, hTCl, hTSum,
        hPFNd, hPSNd, hPAll, hPCl, hFut, hCur, hCapSum⟩ := hSt
      obtain ⟨hMag', _, _, _, _, _, hInit', hRamp', hTerm', hEp', hGen', _, _⟩ := hFrz
      have hTgtIn : target.key ∈ targets := hTCl target.key hTgtOwn hTgtSz hTgtMag hTgtCfg
      have hBaseEq : incBaseMint (cfgOf c' cfg.key).initEpochMint.toNat
          (cfgOf c' cfg.key).rampStep.toNat (cfgOf c' cfg.key).terminalEpochMint.toNat epoch.toNat =
          incBaseMint (cfgOf c cfg.key).initEpochMint.toNat
            (cfgOf c cfg.key).rampStep.toNat (cfgOf c cfg.key).terminalEpochMint.toNat epoch.toNat := by
        rw [hInit', hRamp', hTerm']
      have hActLeBnd : (tgtOf c target.key).activeWeight.toNat ≤ tgtBound (tgtOf c target.key) := by
        have hEff := effValue_le_tgtBound (tgtOf c target.key) 0
        have hZ : (0 : UInt64).toNat < (tgtOf c target.key).pendingActivateEpoch.toNat :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) hCurLt
        rw [effValue_before_activate _ _ _ _ hZ] at hEff
        exact hEff
      have hBndLeOld : tgtBound (tgtOf c' target.key) ≤ tgtBound (tgtOf c target.key) := by
        rw [hBnd']
        exact hActLeBnd
      refine ⟨targets, pools,
        ⟨hNeSys, hCfgSome', hCfgOwn', hCfgSz', hMag'.trans hCM, hEp'.symm ▸ hEpPos,
          ?_, by omega, hTNd, ?_, ?_, ?_, hPFNd, hPSNd, ?_, ?_, ?_, ?_, hBaseEq.symm ▸ ?_⟩,
        fun _ h => h⟩
      · rw [hInit', hTerm']
        exact hILe
      · intro tk htk
        by_cases hEqT : tk = target.key
        · subst hEqT
          exact ⟨hTgtSome', hTgtOwn', hTgtSz', hTgtMag', hTgtCfg'⟩
        · have hEq := hFr tk (hCfgNotTgt tk htk) hEqT
          have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hTEq : tgtOf c' tk = tgtOf c tk := by
            unfold tgtOf
            rw [hA]
          have hPre := hTAll tk htk
          exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
            hTEq ▸ hPre.2.2.2.1, hTEq ▸ hPre.2.2.2.2⟩
      · intro tk hO hSz hM hC
        by_cases hEqT : tk = target.key
        · subst hEqT
          exact hTgtIn
        · have hNeC : tk ≠ cfg.key := fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide)
          have hEq := hFr tk hNeC hEqT
          have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hTEq : tgtOf c' tk = tgtOf c tk := by
            unfold tgtOf
            rw [hA]
          exact hTCl tk (hA ▸ hO) (hA ▸ hSz) (hTEq ▸ hM) (hTEq ▸ hC)
      · have hErOld := sum_map_erase_add (fun tk => tgtBound (tgtOf c tk)) targets target.key hTNd hTgtIn
        have hErNew := sum_map_erase_add (fun tk => tgtBound (tgtOf c' tk)) targets target.key hTNd hTgtIn
        have hRestEq : ((targets.erase target.key).map fun tk => tgtBound (tgtOf c' tk)) =
            ((targets.erase target.key).map fun tk => tgtBound (tgtOf c tk)) :=
          List.map_congr_left fun tk htk => by
            have hNeT : tk ≠ target.key := fun hE => by
              subst hE
              exact (List.Nodup.not_mem_erase hTNd) htk
            have hInT := List.mem_of_mem_erase htk
            have hEq := hFr tk (hCfgNotTgt tk hInT) hNeT
            unfold tgtOf Chain.acctOrEmpty
            rw [hEq]
        rw [hRestEq] at hErNew
        dsimp only [c'] at hErNew
        omega
      · intro tp htp
        have hEq := hFr tp.2 (hCfgNotPool tp htp) (hTgtNotPool tp htp)
        have hA : c'.acctOrEmpty tp.2 = c.acctOrEmpty tp.2 := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hPEq : poolOf c' tp.2 = poolOf c tp.2 := by
          unfold poolOf
          rw [hA]
        have hPre := hPAll tp htp
        exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
          hPEq ▸ hPre.2.2.2.1, hPEq ▸ hPre.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.1,
          hPEq ▸ hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.2.2.2⟩
      · intro pk hO hSz hM hC hE
        have hNeC : pk ≠ cfg.key := fun h => by
          rw [h, hCfgSz'] at hSz
          exact absurd hSz (by decide)
        have hNeT : pk ≠ target.key := fun h => by
          rw [h, hTgtSz'] at hSz
          exact absurd hSz (by decide)
        have hEq := hFr pk hNeC hNeT
        have hA : c'.acctOrEmpty pk = c.acctOrEmpty pk := by
          unfold Chain.acctOrEmpty
          rw [hEq]
        have hPEq : poolOf c' pk = poolOf c pk := by
          unfold poolOf
          rw [hA]
        rw [hPEq]
        exact hPCl pk (hA ▸ hO) (hA ▸ hSz) (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hE)
      · intro hF
        rw [hSlot, hGen', hEp'] at hF
        exact hFut hF
      · intro hGe hEq tp htp
        rw [hSlot, hGen'] at hGe
        rw [hSlot, hGen', hEp'] at hEq
        have hPre := hCur hGe hEq tp htp
        have hPEq : poolOf c' tp.2 = poolOf c tp.2 := by
          unfold poolOf Chain.acctOrEmpty
          rw [hFr tp.2 (hCfgNotPool tp htp) (hTgtNotPool tp htp)]
        rw [hPEq, hBaseEq]
        by_cases hEqT : tp.1 = target.key
        · rw [hEqT]
          have hEffEq : effValue (tgtOf c' target.key).activeWeight (tgtOf c' target.key).pendingWeight
              (tgtOf c' target.key).pendingActivateEpoch epoch =
              effValue (tgtOf c target.key).activeWeight (tgtOf c target.key).pendingWeight
                (tgtOf c target.key).pendingActivateEpoch epoch := by
            have hLt : epoch.toNat < (tgtOf c target.key).pendingActivateEpoch.toNat := by omega
            rw [effValue_before_activate _ _ _ _ hLt]
            unfold effValue
            have hPA0' : (tgtOf c' target.key).pendingActivateEpoch = 0 := hPA0
            have hActEq' : (tgtOf c' target.key).activeWeight = (tgtOf c target.key).activeWeight := hActEq
            rw [hPA0', hActEq']
            simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          dsimp only
          change (0 < (poolOf c tp.2).epochMintCap.toNat → target.key ∈ targets) ∧
            (poolOf c tp.2).epochMintCap.toNat ≤
              incBaseMint (cfgOf c cfg.key).initEpochMint.toNat (cfgOf c cfg.key).rampStep.toNat
                (cfgOf c cfg.key).terminalEpochMint.toNat epoch.toNat *
                (effValue (tgtOf c' target.key).activeWeight (tgtOf c' target.key).pendingWeight
                  (tgtOf c' target.key).pendingActivateEpoch epoch).toNat / 10000
          rw [hEffEq]
          exact ⟨fun _ => hTgtIn, hEqT ▸ hPre.2⟩
        · by_cases hPos : 0 < (poolOf c tp.2).epochMintCap.toNat
          · have hMem := hPre.1 hPos
            have hTEq : tgtOf c' tp.1 = tgtOf c tp.1 := by
              unfold tgtOf Chain.acctOrEmpty
              rw [hFr tp.1 (hCfgNotTgt tp.1 hMem) hEqT]
            exact ⟨fun _ => hMem, hTEq ▸ hPre.2⟩
          · have hZ : (poolOf c tp.2).epochMintCap.toNat = 0 := by omega
            refine ⟨fun h => absurd h hPos, ?_⟩
            rw [hZ]
            exact Nat.zero_le _
      · have hMap : pools.map (fun tp => (poolOf c' tp.2).epochMintCap.toNat) =
            pools.map (fun tp => (poolOf c tp.2).epochMintCap.toNat) :=
          List.map_congr_left fun tp htp => by
            unfold poolOf Chain.acctOrEmpty
            rw [hFr tp.2 (hCfgNotPool tp htp) (hTgtNotPool tp htp)]
        rw [hMap]
        exact hCapSum
    · have hTgtNotIn : target.key ∉ targets := fun hMem =>
        hSame (hTgtCfg.symm.trans (hSt.2.2.2.2.2.2.2.2.2.1 target.key hMem).2.2.2.2)
      refine ⟨targets, pools, epochCapState_of_unchanged hSt hSlot
        (hFr cfgKey (Ne.symm hSame) hTgtNeCfg.symm)
        (fun tk htk => hFr tk (hCfgNotTgt tk htk) fun hE => hTgtNotIn (hE ▸ htk))
        (fun tp htp => hFr tp.2 (hCfgNotPool tp htp) (hTgtNotPool tp htp))
        (fun tk _ hSz _ hC => hFr tk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun h => by
            subst h
            rw [hTgtCfg'] at hC
            exact hSame hC))
        (fun pk _ hSz _ _ _ => hFr pk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun h => by
            rw [h, hTgtSz'] at hSz
            exact absurd hSz (by decide))),
        fun _ h => h⟩

/-! ### Part 3: Universal Dispatch Step (ALL Opcodes `0..8` and Unknown/Empty) -/

private theorem epochCapSumInv_step :
    ∀ c pid cfgKey epoch targets pools ms sg ix,
      EpochCapState c pid cfgKey epoch targets pools →
      LocalTxSetup c ms sg ix pid → IncLive c ms →
      ∃ targets' pools',
        EpochCapState (runInc c pid ms sg ix) pid cfgKey epoch targets' pools' ∧
        (∀ tp ∈ pools, tp ∈ pools') := by
  intro c pid cfgKey epoch targets pools ms sg ix hSt S hLive
  cases hOk : incOk c pid ms sg ix with
  | false =>
    rw [incOk_false_runInc hOk]
    exact ⟨targets, pools, hSt, fun _ h => h⟩
  | true =>
    have hLen : 1 ≤ ix.size := by
      by_cases hZ : ix.size = 0
      · have hRej := unknownOpcodeRejects_proved c pid ms sg ix S.bounds (Or.inl hZ)
        rw [hRej.1] at hOk
        cases hOk
      · omega
    have hOpLt : (byteArrayRead ix 0).toNat < 9 := by
      by_cases hGe : 9 ≤ (byteArrayRead ix 0).toNat
      · have hRej := unknownOpcodeRejects_proved c pid ms sg ix S.bounds (Or.inr hGe)
        rw [hRej.1] at hOk
        cases hOk
      · omega
    have hSlot : (runInc c pid ms sg ix).slot = c.slot := runInc_slot c pid ms sg ix
    have hCfgSzSt : (c.acctOrEmpty cfgKey).data.size = 208 := hSt.2.2.2.1
    match hOp : (byteArrayRead ix 0).toNat with
    | 0 =>
      have hTag : byteArrayRead ix 0 = 0 := UInt8.toNat_inj.mp hOp
      obtain ⟨cfg, _, _, _, gTgts, _, _, _, hCfgSz, hCfgMag0, _, _, hCfgSz', _, _, _, _, _,
        _, _, hGTAll, _, hFr⟩ := op0_epoch_inv_spec S hLive hLen hTag hOk
      have hCfgNe : cfg.key ≠ cfgKey := fun hE => by
        have hM := hSt.2.2.2.2.1
        rw [← hE, hCfgMag0] at hM
        exact absurd hM (by decide)
      have hGTNotIn : ∀ tk ∈ gTgts, tk ∉ targets := fun tk htk hMem => by
        have hM := (hSt.2.2.2.2.2.2.2.2.2.1 tk hMem).2.2.2.1
        rw [(hGTAll tk htk).1] at hM
        exact absurd hM (by decide)
      refine ⟨targets, pools, epochCapState_of_unchanged hSt hSlot
        (hFr cfgKey hCfgNe.symm fun hM => by
          have hM0 := (hGTAll cfgKey hM).1
          have hCM := hSt.2.2.2.2.1
          have h0 : (cfgOf c cfgKey).magic = 0 := hM0
          rw [h0] at hCM
          exact absurd hCM (by decide))
        (fun tk htk => hFr tk
          (fun h => by
            have hSz := (hSt.2.2.2.2.2.2.2.2.2.1 tk htk).2.2.1
            rw [h, hCfgSz] at hSz
            exact absurd hSz (by decide))
          (fun hM => hGTNotIn tk hM htk))
        (fun tp htp => hFr tp.2
          (fun h => by
            have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.1
            rw [h, hCfgSz] at hSz
            exact absurd hSz (by decide))
          (fun hM => by
            have hPreMag := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.2.1
            have hM0' : (poolOf c tp.2).magic = 0 := (hGTAll tp.2 hM).1
            rw [hM0'] at hPreMag
            exact absurd hPreMag (by decide)))
        (fun tk _ hSz _ hC => hFr tk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun hM => hCfgNe ((hGTAll tk hM).2.2.2.2.2.symm.trans hC)))
        (fun pk _ hSz _ _ _ => hFr pk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun hM => by
            rw [(hGTAll pk hM).2.2.2.1] at hSz
            exact absurd hSz (by decide))),
        fun _ h => h⟩
    | 1 => exact step_op1 hSt S hLive hLen (UInt8.toNat_inj.mp hOp) hOk
    | 2 =>
      have hTag : byteArrayRead ix 0 = 2 := UInt8.toNat_inj.mp hOp
      obtain ⟨_, _, pool, chk, _, _, _, _, _, hPoolOwn, hPoolSz, _, hChkSz,
        hPSome', hPOwn', hPSz', hPMag', hPCfg', hPEp', hPTgt', hPCap', hPMint', hChkSz', hFr⟩ :=
        op2_epoch_inv_spec S hLive hLen hTag hOk
      refine ⟨targets, pools, epochCapState_of_preserved hSt hSlot
        (by
          have hEq := hFr cfgKey
            (fun h => by
              rw [h, hPoolSz] at hCfgSzSt
              exact absurd hCfgSzSt (by decide))
            (fun h => by
              rw [h, hChkSz] at hCfgSzSt
              exact absurd hCfgSzSt (by decide))
          have hA : (runInc c pid ms sg ix).acctOrEmpty cfgKey = c.acctOrEmpty cfgKey := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hCEq : cfgOf (runInc c pid ms sg ix) cfgKey = cfgOf c cfgKey := by
            unfold cfgOf
            rw [hA]
          refine ⟨hEq ▸ hSt.2.1, hA ▸ hSt.2.2.1, hA ▸ hSt.2.2.2.1, ?_, by rw [hCEq]⟩
          rw [hCEq]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun tk htk => by
          have hPre := hSt.2.2.2.2.2.2.2.2.2.1 tk htk
          have hSzT := hPre.2.2.1
          have hEq := hFr tk
            (fun h => by
              rw [h, hPoolSz] at hSzT
              exact absurd hSzT (by decide))
            (fun h => by
              rw [h, hChkSz] at hSzT
              exact absurd hSzT (by decide))
          have hA : (runInc c pid ms sg ix).acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          refine ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1, ?_⟩
          unfold tgtOf
          rw [hA])
        (fun tk hO hSz hM hC => by
          have hEq := hFr tk
            (fun h => by
              rw [h, hPSz'] at hSz
              exact absurd hSz (by decide))
            (fun h => by
              rw [h, hChkSz'] at hSz
              exact absurd hSz (by decide))
          have hA : (runInc c pid ms sg ix).acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hTEq : tgtOf (runInc c pid ms sg ix) tk = tgtOf c tk := by
            unfold tgtOf
            rw [hA]
          exact hSt.2.2.2.2.2.2.2.2.2.2.1 tk (hA ▸ hO) (hA ▸ hSz) (hTEq ▸ hM) (hTEq ▸ hC))
        (fun tp htp => by
          have hPre := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp
          by_cases hEqP : tp.2 = pool.key
          · rw [hEqP]
            refine ⟨hPSome', hPOwn', hPSz', hPMag'.trans (hEqP ▸ hPre.2.2.2.1),
              hPCfg'.trans (hEqP ▸ hPre.2.2.2.2.1), hPEp'.trans (hEqP ▸ hPre.2.2.2.2.2.1),
              hPTgt'.trans (hEqP ▸ hPre.2.2.2.2.2.2.1), hPCap', ?_⟩
            rw [hPMint', hPCap']
            exact hEqP ▸ hPre.2.2.2.2.2.2.2.2
          · have hSzP := hPre.2.2.1
            have hEq := hFr tp.2 hEqP fun h => by
              rw [h, hChkSz] at hSzP
              exact absurd hSzP (by decide)
            have hA : (runInc c pid ms sg ix).acctOrEmpty tp.2 = c.acctOrEmpty tp.2 := by
              unfold Chain.acctOrEmpty
              rw [hEq]
            have hPEq : poolOf (runInc c pid ms sg ix) tp.2 = poolOf c tp.2 := by
              unfold poolOf
              rw [hA]
            exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
              hPEq ▸ hPre.2.2.2.1, hPEq ▸ hPre.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.1,
              hPEq ▸ hPre.2.2.2.2.2.2.1, congrArg EpochPool.epochMintCap hPEq,
              hPEq ▸ hPre.2.2.2.2.2.2.2.2⟩)
        (fun pk hO hSz hM hC hE => by
          by_cases hEqP : pk = pool.key
          · subst hEqP
            rw [hPTgt']
            exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pool.key hPoolOwn hPoolSz
              (hPMag'.symm.trans hM) (hPCfg'.symm.trans hC) (hPEp'.symm.trans hE)
          · have hEq := hFr pk hEqP fun h => by
              rw [h, hChkSz'] at hSz
              exact absurd hSz (by decide)
            have hA : (runInc c pid ms sg ix).acctOrEmpty pk = c.acctOrEmpty pk := by
              unfold Chain.acctOrEmpty
              rw [hEq]
            have hPEq : poolOf (runInc c pid ms sg ix) pk = poolOf c pk := by
              unfold poolOf
              rw [hA]
            rw [hPEq]
            exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hA ▸ hO) (hA ▸ hSz)
              (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hE)),
        fun _ h => h⟩
    | 3 =>
      have hTag : byteArrayRead ix 0 = 3 := UInt8.toNat_inj.mp hOp
      obtain ⟨_, pool, chk, _, mint, destTok, _, _, _, _, hPoolOwn, hPoolSz, _, hChkSz, hMintSz,
        hDestSz, hPSome', hPOwn', hPSz', hPMag', hPCfg', hPEp', hPTgt', hPCap', hPMintLe',
        hChkSz', hMintSz', hDestSz', hFr⟩ := op3_epoch_inv_spec S hLive hLen hTag hOk
      refine ⟨targets, pools, epochCapState_of_preserved hSt hSlot
        (by
          have hEq := hFr cfgKey
            (fun h => by
              rw [h, hPoolSz] at hCfgSzSt
              exact absurd hCfgSzSt (by decide))
            (fun h => by
              rw [h, hChkSz] at hCfgSzSt
              exact absurd hCfgSzSt (by decide))
            (fun h => by
              rw [h, hMintSz] at hCfgSzSt
              exact absurd hCfgSzSt (by decide))
            (fun h => by
              rw [h, hDestSz] at hCfgSzSt
              exact absurd hCfgSzSt (by decide))
          have hA : (runInc c pid ms sg ix).acctOrEmpty cfgKey = c.acctOrEmpty cfgKey := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hCEq : cfgOf (runInc c pid ms sg ix) cfgKey = cfgOf c cfgKey := by
            unfold cfgOf
            rw [hA]
          refine ⟨hEq ▸ hSt.2.1, hA ▸ hSt.2.2.1, hA ▸ hSt.2.2.2.1, ?_, by rw [hCEq]⟩
          rw [hCEq]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun tk htk => by
          have hPre := hSt.2.2.2.2.2.2.2.2.2.1 tk htk
          have hSzT := hPre.2.2.1
          have hEq := hFr tk
            (fun h => by
              rw [h, hPoolSz] at hSzT
              exact absurd hSzT (by decide))
            (fun h => by
              rw [h, hChkSz] at hSzT
              exact absurd hSzT (by decide))
            (fun h => by
              rw [h, hMintSz] at hSzT
              exact absurd hSzT (by decide))
            (fun h => by
              rw [h, hDestSz] at hSzT
              exact absurd hSzT (by decide))
          have hA : (runInc c pid ms sg ix).acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          refine ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1, ?_⟩
          unfold tgtOf
          rw [hA])
        (fun tk hO hSz hM hC => by
          have hEq := hFr tk
            (fun h => by
              rw [h, hPSz'] at hSz
              exact absurd hSz (by decide))
            (fun h => by
              rw [h, hChkSz'] at hSz
              exact absurd hSz (by decide))
            (fun h => by
              rw [h, hMintSz'] at hSz
              exact absurd hSz (by decide))
            (fun h => by
              rw [h, hDestSz'] at hSz
              exact absurd hSz (by decide))
          have hA : (runInc c pid ms sg ix).acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hTEq : tgtOf (runInc c pid ms sg ix) tk = tgtOf c tk := by
            unfold tgtOf
            rw [hA]
          exact hSt.2.2.2.2.2.2.2.2.2.2.1 tk (hA ▸ hO) (hA ▸ hSz) (hTEq ▸ hM) (hTEq ▸ hC))
        (fun tp htp => by
          have hPre := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp
          by_cases hEqP : tp.2 = pool.key
          · rw [hEqP]
            exact ⟨hPSome', hPOwn', hPSz', hPMag'.trans (hEqP ▸ hPre.2.2.2.1),
              hPCfg'.trans (hEqP ▸ hPre.2.2.2.2.1), hPEp'.trans (hEqP ▸ hPre.2.2.2.2.2.1),
              hPTgt'.trans (hEqP ▸ hPre.2.2.2.2.2.2.1), hPCap', hPMintLe'⟩
          · have hSzP := hPre.2.2.1
            have hEq := hFr tp.2 hEqP
              (fun h => by
                rw [h, hChkSz] at hSzP
                exact absurd hSzP (by decide))
              (fun h => by
                rw [h, hMintSz] at hSzP
                exact absurd hSzP (by decide))
              (fun h => by
                rw [h, hDestSz] at hSzP
                exact absurd hSzP (by decide))
            have hA : (runInc c pid ms sg ix).acctOrEmpty tp.2 = c.acctOrEmpty tp.2 := by
              unfold Chain.acctOrEmpty
              rw [hEq]
            have hPEq : poolOf (runInc c pid ms sg ix) tp.2 = poolOf c tp.2 := by
              unfold poolOf
              rw [hA]
            exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
              hPEq ▸ hPre.2.2.2.1, hPEq ▸ hPre.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.1,
              hPEq ▸ hPre.2.2.2.2.2.2.1, congrArg EpochPool.epochMintCap hPEq,
              hPEq ▸ hPre.2.2.2.2.2.2.2.2⟩)
        (fun pk hO hSz hM hC hE => by
          by_cases hEqP : pk = pool.key
          · subst hEqP
            rw [hPTgt']
            exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pool.key hPoolOwn hPoolSz
              (hPMag'.symm.trans hM) (hPCfg'.symm.trans hC) (hPEp'.symm.trans hE)
          · have hEq := hFr pk hEqP
              (fun h => by
                rw [h, hChkSz'] at hSz
                exact absurd hSz (by decide))
              (fun h => by
                rw [h, hMintSz'] at hSz
                exact absurd hSz (by decide))
              (fun h => by
                rw [h, hDestSz'] at hSz
                exact absurd hSz (by decide))
            have hA : (runInc c pid ms sg ix).acctOrEmpty pk = c.acctOrEmpty pk := by
              unfold Chain.acctOrEmpty
              rw [hEq]
            have hPEq : poolOf (runInc c pid ms sg ix) pk = poolOf c pk := by
              unfold poolOf
              rw [hA]
            rw [hPEq]
            exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hA ▸ hO) (hA ▸ hSz)
              (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hE)),
        fun _ h => h⟩
    | 4 => exact step_op4 hSt S hLive hLen (UInt8.toNat_inj.mp hOp) hOk
    | 5 =>
      have hTag : byteArrayRead ix 0 = 5 := UInt8.toNat_inj.mp hOp
      obtain ⟨payer, record, _, _, _, _, hPayPos, hPayZ, hRec0, hRecM0, hFr⟩ :=
        op5_epoch_inv_spec S hLive hLen hTag hOk
      have hPayEq : ∀ k, (c.acctOrEmpty k).data.size ≠ 0 → k ≠ record.key →
          (runInc c pid ms sg ix).accts k = c.accts k := fun k hSz hNeR => by
        by_cases hP : k = payer.key
        · subst hP
          by_cases hL : byteArrayReadU64 ix 2 = 0
          · exact hPayZ hL
          · exact absurd (hPayPos (Nat.pos_of_ne_zero fun h0 => hL (UInt64.toNat_inj.mp h0))).1 hSz
        · exact hFr k hP hNeR
      have hPayEqPost : ∀ k, ((runInc c pid ms sg ix).acctOrEmpty k).data.size ≠ 0 →
          k ≠ record.key → (runInc c pid ms sg ix).accts k = c.accts k := fun k hSz hNeR => by
        by_cases hP : k = payer.key
        · subst hP
          by_cases hL : byteArrayReadU64 ix 2 = 0
          · exact hPayZ hL
          · exact absurd (hPayPos (Nat.pos_of_ne_zero fun h0 => hL (UInt64.toNat_inj.mp h0))).2 hSz
        · exact hFr k hP hNeR
      refine ⟨targets, pools, epochCapState_of_unchanged hSt hSlot
        (hPayEq cfgKey (by
          rw [hCfgSzSt]
          decide) (fun h => by
          rw [h, hRec0] at hCfgSzSt
          exact absurd hCfgSzSt (by decide)))
        (fun tk htk => hPayEq tk (by
          rw [(hSt.2.2.2.2.2.2.2.2.2.1 tk htk).2.2.1]
          decide) (fun h => by
          have hS := (hSt.2.2.2.2.2.2.2.2.2.1 tk htk).2.2.1
          rw [h, hRec0] at hS
          exact absurd hS (by decide)))
        (fun tp htp => hPayEq tp.2 (by
          rw [(hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.1]
          decide) (fun h => by
          have hS := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.1
          rw [h, hRec0] at hS
          exact absurd hS (by decide)))
        (fun tk _ hSz hM _ => hPayEqPost tk (by
          rw [hSz]
          decide) (fun h => by
          subst h
          have hZ := (magic_of_byte0_zero hRecM0).2.1
          change (IncentiveTarget.readBytes _).magic = _ at hM
          rw [hZ] at hM
          exact absurd hM (by decide)))
        (fun pk _ hSz hM _ _ => hPayEqPost pk (by
          rw [hSz]
          decide) (fun h => by
          subst h
          have hZ := (magic_of_byte0_zero hRecM0).2.2
          change (EpochPool.readBytes _).magic = _ at hM
          rw [hZ] at hM
          exact absurd hM (by decide))),
        fun _ h => h⟩
    | 6 =>
      have hTag : byteArrayRead ix 0 = 6 := UInt8.toNat_inj.mp hOp
      obtain ⟨_, chk, _, dest, _, _, hChkSz, hChkNone, hDestSome, hDestOwn, hDestData, hFr⟩ :=
        op6_epoch_inv_spec S hLive hLen hTag hOk
      have hKeep : ∀ k, k ≠ chk.key →
          ((c.accts k).isSome → ((runInc c pid ms sg ix).accts k).isSome) ∧
          ((runInc c pid ms sg ix).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
          ((runInc c pid ms sg ix).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hNe => by
        by_cases hD : k = dest.key
        · subst hD
          exact ⟨hDestSome, hDestOwn, hDestData⟩
        · have hEq := hFr k hNe hD
          have hA : (runInc c pid ms sg ix).acctOrEmpty k = c.acctOrEmpty k := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          exact ⟨fun hs => hEq ▸ hs, congrArg ChainAcct.owner hA, congrArg ChainAcct.data hA⟩
      have hChkNe : ∀ k, ((runInc c pid ms sg ix).acctOrEmpty k).data.size ≠ 0 → k ≠ chk.key :=
        fun k hSz hEq => by
          subst hEq
          unfold Chain.acctOrEmpty at hSz
          rw [hChkNone] at hSz
          exact hSz rfl
      refine ⟨targets, pools, epochCapState_of_preserved hSt hSlot
        (by
          have hK := hKeep cfgKey fun h => by
            rw [h, hChkSz] at hCfgSzSt
            exact absurd hCfgSzSt (by decide)
          have hCEq : cfgOf (runInc c pid ms sg ix) cfgKey = cfgOf c cfgKey := by
            unfold cfgOf
            rw [hK.2.2]
          refine ⟨hK.1 hSt.2.1, hK.2.1.trans hSt.2.2.1,
            (congrArg ByteArray.size hK.2.2).trans hSt.2.2.2.1, ?_, by rw [hCEq]⟩
          rw [hCEq]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun tk htk => by
          have hPre := hSt.2.2.2.2.2.2.2.2.2.1 tk htk
          have hSzT := hPre.2.2.1
          have hK := hKeep tk fun h => by
            rw [h, hChkSz] at hSzT
            exact absurd hSzT (by decide)
          refine ⟨hK.1 hPre.1, hK.2.1.trans hPre.2.1,
            (congrArg ByteArray.size hK.2.2).trans hPre.2.2.1, ?_⟩
          unfold tgtOf
          rw [hK.2.2])
        (fun tk hO hSz hM hC => by
          have hK := hKeep tk (hChkNe tk (by
            rw [hSz]
            decide))
          have hTEq : tgtOf (runInc c pid ms sg ix) tk = tgtOf c tk := by
            unfold tgtOf
            rw [hK.2.2]
          exact hSt.2.2.2.2.2.2.2.2.2.2.1 tk (hK.2.1.symm.trans hO)
            ((congrArg ByteArray.size hK.2.2).symm.trans hSz) (hTEq ▸ hM) (hTEq ▸ hC))
        (fun tp htp => by
          have hPre := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp
          have hSzP := hPre.2.2.1
          have hK := hKeep tp.2 fun h => by
            rw [h, hChkSz] at hSzP
            exact absurd hSzP (by decide)
          have hPEq : poolOf (runInc c pid ms sg ix) tp.2 = poolOf c tp.2 := by
            unfold poolOf
            rw [hK.2.2]
          exact ⟨hK.1 hPre.1, hK.2.1.trans hPre.2.1, (congrArg ByteArray.size hK.2.2).trans hPre.2.2.1,
            hPEq ▸ hPre.2.2.2.1, hPEq ▸ hPre.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.1,
            hPEq ▸ hPre.2.2.2.2.2.2.1, congrArg EpochPool.epochMintCap hPEq,
            hPEq ▸ hPre.2.2.2.2.2.2.2.2⟩)
        (fun pk hO hSz hM hC hE => by
          have hK := hKeep pk (hChkNe pk (by
            rw [hSz]
            decide))
          have hPEq : poolOf (runInc c pid ms sg ix) pk = poolOf c pk := by
            unfold poolOf
            rw [hK.2.2]
          rw [hPEq]
          exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hK.2.1.symm.trans hO)
            ((congrArg ByteArray.size hK.2.2).symm.trans hSz)
            (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hE)),
        fun _ h => h⟩
    | 7 =>
      have hTag : byteArrayRead ix 0 = 7 := UInt8.toNat_inj.mp hOp
      obtain ⟨_, _, applied, dest, _, _, hAppSz, hAppNone, hDestSome, hDestOwn, hDestData, hFr⟩ :=
        op7_epoch_inv_spec S hLive hLen hTag hOk
      have hKeep : ∀ k, k ≠ applied.key →
          ((c.accts k).isSome → ((runInc c pid ms sg ix).accts k).isSome) ∧
          ((runInc c pid ms sg ix).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
          ((runInc c pid ms sg ix).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hNe => by
        by_cases hD : k = dest.key
        · subst hD
          exact ⟨hDestSome, hDestOwn, hDestData⟩
        · have hEq := hFr k hNe hD
          have hA : (runInc c pid ms sg ix).acctOrEmpty k = c.acctOrEmpty k := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          exact ⟨fun hs => hEq ▸ hs, congrArg ChainAcct.owner hA, congrArg ChainAcct.data hA⟩
      have hAppNe : ∀ k, ((runInc c pid ms sg ix).acctOrEmpty k).data.size ≠ 0 → k ≠ applied.key :=
        fun k hSz hEq => by
          subst hEq
          unfold Chain.acctOrEmpty at hSz
          rw [hAppNone] at hSz
          exact hSz rfl
      refine ⟨targets, pools, epochCapState_of_preserved hSt hSlot
        (by
          have hK := hKeep cfgKey fun h => by
            rw [h, hAppSz] at hCfgSzSt
            exact absurd hCfgSzSt (by decide)
          have hCEq : cfgOf (runInc c pid ms sg ix) cfgKey = cfgOf c cfgKey := by
            unfold cfgOf
            rw [hK.2.2]
          refine ⟨hK.1 hSt.2.1, hK.2.1.trans hSt.2.2.1,
            (congrArg ByteArray.size hK.2.2).trans hSt.2.2.2.1, ?_, by rw [hCEq]⟩
          rw [hCEq]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun tk htk => by
          have hPre := hSt.2.2.2.2.2.2.2.2.2.1 tk htk
          have hSzT := hPre.2.2.1
          have hK := hKeep tk fun h => by
            rw [h, hAppSz] at hSzT
            exact absurd hSzT (by decide)
          refine ⟨hK.1 hPre.1, hK.2.1.trans hPre.2.1,
            (congrArg ByteArray.size hK.2.2).trans hPre.2.2.1, ?_⟩
          unfold tgtOf
          rw [hK.2.2])
        (fun tk hO hSz hM hC => by
          have hK := hKeep tk (hAppNe tk (by
            rw [hSz]
            decide))
          have hTEq : tgtOf (runInc c pid ms sg ix) tk = tgtOf c tk := by
            unfold tgtOf
            rw [hK.2.2]
          exact hSt.2.2.2.2.2.2.2.2.2.2.1 tk (hK.2.1.symm.trans hO)
            ((congrArg ByteArray.size hK.2.2).symm.trans hSz) (hTEq ▸ hM) (hTEq ▸ hC))
        (fun tp htp => by
          have hPre := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp
          have hSzP := hPre.2.2.1
          have hK := hKeep tp.2 fun h => by
            rw [h, hAppSz] at hSzP
            exact absurd hSzP (by decide)
          have hPEq : poolOf (runInc c pid ms sg ix) tp.2 = poolOf c tp.2 := by
            unfold poolOf
            rw [hK.2.2]
          exact ⟨hK.1 hPre.1, hK.2.1.trans hPre.2.1, (congrArg ByteArray.size hK.2.2).trans hPre.2.2.1,
            hPEq ▸ hPre.2.2.2.1, hPEq ▸ hPre.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.1,
            hPEq ▸ hPre.2.2.2.2.2.2.1, congrArg EpochPool.epochMintCap hPEq,
            hPEq ▸ hPre.2.2.2.2.2.2.2.2⟩)
        (fun pk hO hSz hM hC hE => by
          have hK := hKeep pk (hAppNe pk (by
            rw [hSz]
            decide))
          have hPEq : poolOf (runInc c pid ms sg ix) pk = poolOf c pk := by
            unfold poolOf
            rw [hK.2.2]
          rw [hPEq]
          exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hK.2.1.symm.trans hO)
            ((congrArg ByteArray.size hK.2.2).symm.trans hSz)
            (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hE)),
        fun _ h => h⟩
    | 8 => exact step_op8 hSt S hLive hLen (UInt8.toNat_inj.mp hOp) hOk
    | n + 9 => omega

/-! ### Part 4: Soundness + Main Assembly (`EpochCapSumInv`) -/

theorem epochCapSumInv_proved : EpochCapSumInv := by
  refine ⟨epochCapSumInv_genesis, epochCapSumInv_slot, epochCapSumInv_step, ?_⟩
  intro c pid cfgKey epoch targets pools hSt
  have hCapLe := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hBaseLe : incBaseMint (cfgOf c cfgKey).initEpochMint.toNat (cfgOf c cfgKey).rampStep.toNat
      (cfgOf c cfgKey).terminalEpochMint.toNat epoch.toNat ≤
      (cfgOf c cfgKey).terminalEpochMint.toNat := incBaseMint_le_terminal ..
  have hMintLeCap : (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤
      (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum :=
    list_sum_map_le _ _ pools fun tp htp =>
      (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.2.2.2.2.2.2
  exact ⟨hCapLe, hBaseLe, Nat.le_trans hMintLeCap hCapLe,
    Nat.le_trans (Nat.le_trans hMintLeCap hCapLe) hBaseLe⟩

end Percolator.Incentives.Proofs
