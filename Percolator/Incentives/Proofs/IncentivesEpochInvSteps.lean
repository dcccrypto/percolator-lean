import Percolator.Incentives.Proofs.IncentivesEpochInvOps
import Percolator.Incentives.Proofs.IncentivesEpochInvStepOps
import Percolator.Incentives.Proofs.IncentivesEpochInvOp4

/-!
# Percolator.Incentives.Proofs.IncentivesEpochInvSteps

Shared preservation helpers (`epochCapState_of_preserved`, `epochCapState_of_unchanged`)
and the Op 1 (`InitEpochPool`) and Op 4 (`ApplyGovProposal`) step proofs for `EpochCapSumInv`.
-/

namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractIncentivesSpecs

theorem runInc_slot (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) :
    (runInc c pid ms sg ix).slot = c.slot := by
  unfold runInc executeChainTxn
  dsimp only
  cases Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ _ => rfl
  | err _ _ => rfl

theorem list_sum_map_le {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl 0
  | a :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := list_sum_map_le f g xs fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

theorem magic_of_byte0_zero {a : ChainAcct} (h0 : byteArrayReadU32 a.data 0 = 0) :
    (IncentiveConfig.readBytes a.data).magic = 0 ∧
    (IncentiveTarget.readBytes a.data).magic = 0 ∧
    (EpochPool.readBytes a.data).magic = 0 :=
  ⟨h0, h0, h0⟩

theorem epochCapState_of_preserved {c c' : Chain} {pid cfgKey : Pubkey} {epoch : UInt64}
    {targets : List Pubkey} {pools : List (Pubkey × Pubkey)}
    (hSt : EpochCapState c pid cfgKey epoch targets pools)
    (hSlot : c'.slot = c.slot)
    (hCfgKeep : (c'.accts cfgKey).isSome ∧ (c'.acctOrEmpty cfgKey).owner = pid ∧
      (c'.acctOrEmpty cfgKey).data.size = 208 ∧
      incFrozenEq (cfgOf c cfgKey) (cfgOf c' cfgKey) ∧
      (cfgOf c' cfgKey).weightReserve = (cfgOf c cfgKey).weightReserve)
    (hTgtKeep : ∀ tk ∈ targets, (c'.accts tk).isSome ∧ (c'.acctOrEmpty tk).owner = pid ∧
      (c'.acctOrEmpty tk).data.size = 144 ∧ tgtOf c' tk = tgtOf c tk)
    (hTgtClosed : ∀ tk, (c'.acctOrEmpty tk).owner = pid → (c'.acctOrEmpty tk).data.size = 144 →
      (tgtOf c' tk).magic = INC_TARGET_MAGIC → (tgtOf c' tk).cfg = cfgKey → tk ∈ targets)
    (hPoolKeep : ∀ tp ∈ pools, (c'.accts tp.2).isSome ∧ (c'.acctOrEmpty tp.2).owner = pid ∧
      (c'.acctOrEmpty tp.2).data.size = 104 ∧
      (poolOf c' tp.2).magic = INC_POOL_MAGIC ∧ (poolOf c' tp.2).cfg = cfgKey ∧
      (poolOf c' tp.2).epoch = epoch ∧ (poolOf c' tp.2).target = tp.1 ∧
      (poolOf c' tp.2).epochMintCap = (poolOf c tp.2).epochMintCap ∧
      (poolOf c' tp.2).totalMinted.toNat ≤ (poolOf c' tp.2).epochMintCap.toNat)
    (hPoolClosed : ∀ pk, (c'.acctOrEmpty pk).owner = pid → (c'.acctOrEmpty pk).data.size = 104 →
      (poolOf c' pk).magic = INC_POOL_MAGIC → (poolOf c' pk).cfg = cfgKey →
      (poolOf c' pk).epoch = epoch → ((poolOf c' pk).target, pk) ∈ pools) :
    EpochCapState c' pid cfgKey epoch targets pools := by
  obtain ⟨hNeSys, _, _, _, hMag, hEpPos, hInitLe, hResLe, hTNd, hTAll, _, hTSum,
    hPFNd, hPSNd, hPAll, _, hFuture, hCur, hCapSum⟩ := hSt
  obtain ⟨hCfgSome, hCfgOwn, hCfgSz, hFrz, hResEq⟩ := hCfgKeep
  obtain ⟨hMag', _, _, _, _, _, hInit', hRamp', hTerm', hEp', hGen', _, _⟩ := hFrz
  have hBaseEq : incBaseMint (cfgOf c' cfgKey).initEpochMint.toNat
      (cfgOf c' cfgKey).rampStep.toNat (cfgOf c' cfgKey).terminalEpochMint.toNat epoch.toNat =
      incBaseMint (cfgOf c cfgKey).initEpochMint.toNat
        (cfgOf c cfgKey).rampStep.toNat (cfgOf c cfgKey).terminalEpochMint.toNat epoch.toNat := by
    rw [hInit', hRamp', hTerm']
  refine ⟨hNeSys, hCfgSome, hCfgOwn, hCfgSz, hMag'.trans hMag, hEp'.symm ▸ hEpPos,
    ?_, ?_, hTNd, ?_, hTgtClosed, ?_, hPFNd, hPSNd, ?_, hPoolClosed, ?_, ?_, ?_⟩
  · rw [hInit', hTerm']
    exact hInitLe
  · rw [hResEq]
    exact hResLe
  · intro tk htk
    obtain ⟨hS, hO, hSz, hEq⟩ := hTgtKeep tk htk
    have hPre := hTAll tk htk
    exact ⟨hS, hO, hSz, hEq ▸ hPre.2.2.2.1, hEq ▸ hPre.2.2.2.2⟩
  · rw [hResEq]
    have hMap : targets.map (fun tk => tgtBound (tgtOf c' tk)) =
        targets.map (fun tk => tgtBound (tgtOf c tk)) :=
      List.map_congr_left fun tk htk => by rw [(hTgtKeep tk htk).2.2.2]
    rw [hMap]
    exact hTSum
  · intro tp htp
    obtain ⟨hS, hO, hSz, hM, hC, hE, hT, _, hML⟩ := hPoolKeep tp htp
    exact ⟨hS, hO, hSz, hM, hC, hE, hT, (hPAll tp htp).2.2.2.2.2.2.2.1, hML⟩
  · intro hF
    rw [hSlot, hGen', hEp'] at hF
    exact hFuture hF
  · intro hGe hEq tp htp
    rw [hSlot, hGen'] at hGe
    rw [hSlot, hGen', hEp'] at hEq
    have hPre := hCur hGe hEq tp htp
    have hCapEq := (hPoolKeep tp htp).2.2.2.2.2.2.2.1
    rw [hCapEq, hBaseEq]
    by_cases hPos : 0 < (poolOf c tp.2).epochMintCap.toNat
    · have hMem := hPre.1 hPos
      have hTEq := (hTgtKeep tp.1 hMem).2.2.2
      exact ⟨fun _ => hMem, hTEq ▸ hPre.2⟩
    · have hZ : (poolOf c tp.2).epochMintCap.toNat = 0 := by omega
      refine ⟨fun h => absurd h hPos, ?_⟩
      rw [hZ]
      exact Nat.zero_le _
  · rw [hBaseEq]
    have hMap : pools.map (fun tp => (poolOf c' tp.2).epochMintCap.toNat) =
        pools.map (fun tp => (poolOf c tp.2).epochMintCap.toNat) :=
      List.map_congr_left fun tp htp => congrArg UInt64.toNat (hPoolKeep tp htp).2.2.2.2.2.2.2.1
    rw [hMap]
    exact hCapSum

theorem epochCapState_of_unchanged {c c' : Chain} {pid cfgKey : Pubkey} {epoch : UInt64}
    {targets : List Pubkey} {pools : List (Pubkey × Pubkey)}
    (hSt : EpochCapState c pid cfgKey epoch targets pools)
    (hSlot : c'.slot = c.slot)
    (hCfg : c'.accts cfgKey = c.accts cfgKey)
    (hTgt : ∀ tk ∈ targets, c'.accts tk = c.accts tk)
    (hPool : ∀ tp ∈ pools, c'.accts tp.2 = c.accts tp.2)
    (hNoNewTgt : ∀ tk, (c'.acctOrEmpty tk).owner = pid → (c'.acctOrEmpty tk).data.size = 144 →
      (tgtOf c' tk).magic = INC_TARGET_MAGIC → (tgtOf c' tk).cfg = cfgKey →
      c'.accts tk = c.accts tk)
    (hNoNewPool : ∀ pk, (c'.acctOrEmpty pk).owner = pid → (c'.acctOrEmpty pk).data.size = 104 →
      (poolOf c' pk).magic = INC_POOL_MAGIC → (poolOf c' pk).cfg = cfgKey →
      (poolOf c' pk).epoch = epoch → c'.accts pk = c.accts pk) :
    EpochCapState c' pid cfgKey epoch targets pools := by
  have hAcctEq : ∀ k, c'.accts k = c.accts k → c'.acctOrEmpty k = c.acctOrEmpty k := fun k hk => by
    unfold Chain.acctOrEmpty
    rw [hk]
  have hCfgA := hAcctEq cfgKey hCfg
  have hCfgEq : cfgOf c' cfgKey = cfgOf c cfgKey := by
    unfold cfgOf
    rw [hCfgA]
  refine epochCapState_of_preserved hSt hSlot
    ⟨hCfg ▸ hSt.2.1, hCfgA ▸ hSt.2.2.1, hCfgA ▸ hSt.2.2.2.1, ?_, by rw [hCfgEq]⟩
    (fun tk htk => by
      have hA := hAcctEq tk (hTgt tk htk)
      have hPre := hSt.2.2.2.2.2.2.2.2.2.1 tk htk
      refine ⟨hTgt tk htk ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1, ?_⟩
      unfold tgtOf
      rw [hA])
    (fun tk hO hSz hM hC => by
      have hA := hAcctEq tk (hNoNewTgt tk hO hSz hM hC)
      have hTEq : tgtOf c' tk = tgtOf c tk := by
        unfold tgtOf
        rw [hA]
      exact hSt.2.2.2.2.2.2.2.2.2.2.1 tk (hA ▸ hO) (hA ▸ hSz) (hTEq ▸ hM) (hTEq ▸ hC))
    (fun tp htp => by
      have hA := hAcctEq tp.2 (hPool tp htp)
      have hPre := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp
      have hPEq : poolOf c' tp.2 = poolOf c tp.2 := by
        unfold poolOf
        rw [hA]
      exact ⟨hPool tp htp ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
        hPEq ▸ hPre.2.2.2.1, hPEq ▸ hPre.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.1,
        hPEq ▸ hPre.2.2.2.2.2.2.1, congrArg EpochPool.epochMintCap hPEq,
        hPEq ▸ hPre.2.2.2.2.2.2.2.2⟩)
    (fun pk hO hSz hM hC hE => by
      have hA := hAcctEq pk (hNoNewPool pk hO hSz hM hC hE)
      have hPEq : poolOf c' pk = poolOf c pk := by
        unfold poolOf
        rw [hA]
      rw [hPEq]
      exact hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pk (hA ▸ hO) (hA ▸ hSz)
        (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hE))
  rw [hCfgEq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Op 1 (`InitEpochPool`) Step -/

theorem step_op1 {c : Chain} {pid cfgKey : Pubkey} {epoch : UInt64}
    {targets : List Pubkey} {pools : List (Pubkey × Pubkey)}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSt : EpochCapState c pid cfgKey epoch targets pools)
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 1) (hOk : incOk c pid ms sg ix = true) :
    ∃ targets' pools',
      EpochCapState (runInc c pid ms sg ix) pid cfgKey epoch targets' pools' ∧
      (∀ tp ∈ pools, tp ∈ pools') := by
  obtain ⟨cfg, target, pool, rest, _, _, _, _, _, hTgtOwn, hTgtSz, hTgtMag, hTgtCfg,
    _, hPoolSz, hPoolMag0, hPSome, hPOwn, hPSz, hPMag, hPCfg, hPTgt, hPMint0,
    _, hGenLe, hEpEq, hPPda, hPCapLe, hFr⟩ := op1_epoch_inv_spec S hLive hLen hTag hOk
  let c' := runInc c pid ms sg ix
  have hSlot : c'.slot = c.slot := runInc_slot c pid ms sg ix
  have hPoolNeCfg : pool.key ≠ cfgKey := fun hEq => by
    have hCSz := hSt.2.2.2.1
    rw [← hEq, hPoolSz] at hCSz
    exact absurd hCSz (by decide)
  have hPoolNotTgt : ∀ tk ∈ targets, tk ≠ pool.key := fun tk htk hEq => by
    have hSz := (hSt.2.2.2.2.2.2.2.2.2.1 tk htk).2.2.1
    rw [hEq, hPoolSz] at hSz
    exact absurd hSz (by decide)
  have hPoolNotInPools : ∀ tp ∈ pools, tp.2 ≠ pool.key := fun tp htp hEq => by
    have hM := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.2.1
    rw [hEq, hPoolMag0] at hM
    exact absurd hM (by decide)
  by_cases hSame : cfg.key = cfgKey ∧ (poolOf c' pool.key).epoch = epoch
  · obtain ⟨hCfgKeyEq, hEpKeyEq⟩ := hSame
    subst hCfgKeyEq
    obtain ⟨hNeSys, hCS, hCO, hCSz, hCM, hEpPos, hILe, hRLe, hTNd, hTAll, hTCl, hTSum,
      hPFNd, hPSNd, hPAll, hPCl, _, hCur, _⟩ := hSt
    have hTgtIn : target.key ∈ targets := hTCl target.key hTgtOwn hTgtSz hTgtMag hTgtCfg
    have hTgtNotFst : target.key ∉ pools.map Prod.fst := by
      intro hMem
      obtain ⟨⟨tk2, pk2⟩, hIn, hEqF⟩ := List.mem_map.mp hMem
      dsimp only at hEqF
      have hPda2 := (hPAll (tk2, pk2) hIn).2.2.2.2.2.2.2.1
      have hPda1 : isCanonicalIncPda TAG_INC_POOL tk2 (u64ToLeBytes epoch) pid pool.key :=
        hEqF ▸ hEpKeyEq ▸ hPPda
      have hPkEq := pda_canonical_unique hPda2 hPda1
      exact hPoolNotInPools (tk2, pk2) hIn hPkEq
    have hPkNotSnd : pool.key ∉ pools.map Prod.snd := by
      intro hMem
      obtain ⟨tp, hIn, hEqS⟩ := List.mem_map.mp hMem
      exact hPoolNotInPools tp hIn hEqS
    have hCfgA : c'.acctOrEmpty cfg.key = c.acctOrEmpty cfg.key := by
      unfold Chain.acctOrEmpty
      rw [hFr cfg.key hPoolNeCfg.symm]
    have hCfgEq : cfgOf c' cfg.key = cfgOf c cfg.key := by
      unfold cfgOf
      rw [hCfgA]
    have hTgtEq : ∀ tk, (c.acctOrEmpty tk).data.size = 144 → tgtOf c' tk = tgtOf c tk := fun tk hSz => by
      have hNe : tk ≠ pool.key := fun hE => by
        rw [hE, hPoolSz] at hSz
        exact absurd hSz (by decide)
      unfold tgtOf Chain.acctOrEmpty
      rw [hFr tk hNe]
    have hTgtEqMem : ∀ tk ∈ targets, c'.accts tk = c.accts tk :=
      fun tk htk => hFr tk (hPoolNotTgt tk htk)
    have hPoolEqMem : ∀ tp ∈ pools, c'.accts tp.2 = c.accts tp.2 :=
      fun tp htp => hFr tp.2 (hPoolNotInPools tp htp)
    have hCapCur' : ∀ tp ∈ ((target.key, pool.key) :: pools),
        let base := incBaseMint (cfgOf c' cfg.key).initEpochMint.toNat
          (cfgOf c' cfg.key).rampStep.toNat (cfgOf c' cfg.key).terminalEpochMint.toNat epoch.toNat
        let t := tgtOf c' tp.1
        (0 < (poolOf c' tp.2).epochMintCap.toNat → tp.1 ∈ targets) ∧
        (poolOf c' tp.2).epochMintCap.toNat ≤
          base * (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat / 10_000 := by
      intro tp htp
      simp only [List.mem_cons] at htp
      rcases htp with rfl | hOld
      · dsimp only
        rw [hCfgEq, hTgtEq target.key hTgtSz]
        exact ⟨fun _ => hTgtIn, hEpKeyEq ▸ hPCapLe⟩
      · have hOldC := hCur hGenLe (by rw [← hEpEq, hEpKeyEq]) tp hOld
        have hPA : poolOf c' tp.2 = poolOf c tp.2 := by
          unfold poolOf Chain.acctOrEmpty
          rw [hPoolEqMem tp hOld]
        rw [hCfgEq, hPA]
        by_cases hPos : 0 < (poolOf c tp.2).epochMintCap.toNat
        · have hMem := hOldC.1 hPos
          have hTEq : tgtOf c' tp.1 = tgtOf c tp.1 := by
            unfold tgtOf Chain.acctOrEmpty
            rw [hTgtEqMem tp.1 hMem]
          exact ⟨fun _ => hMem, hTEq ▸ hOldC.2⟩
        · have hZ : (poolOf c tp.2).epochMintCap.toNat = 0 := by omega
          refine ⟨fun h => absurd h hPos, ?_⟩
          rw [hZ]
          exact Nat.zero_le _
    have hSumLe : (((target.key, pool.key) :: pools).map fun tp =>
        (poolOf c' tp.2).epochMintCap.toNat).sum ≤
        incBaseMint (cfgOf c' cfg.key).initEpochMint.toNat
          (cfgOf c' cfg.key).rampStep.toNat (cfgOf c' cfg.key).terminalEpochMint.toNat epoch.toNat := by
      let base := incBaseMint (cfgOf c' cfg.key).initEpochMint.toNat
        (cfgOf c' cfg.key).rampStep.toNat (cfgOf c' cfg.key).terminalEpochMint.toNat epoch.toNat
      have hStep1 := sum_map_le_of_nodup_subset
        (fun tp => (poolOf c' tp.2).epochMintCap.toNat)
        (fun tk => base * tgtBound (tgtOf c' tk) / 10_000)
        ((target.key, pool.key) :: pools) targets hTNd (List.nodup_cons.mpr ⟨hTgtNotFst, hPFNd⟩)
        (fun tp htp => by
          have hC := hCapCur' tp htp
          exact ⟨hC.1, Nat.le_trans hC.2 (Nat.div_le_div_right (Nat.mul_le_mul_left base
            (effValue_le_tgtBound (tgtOf c' tp.1) epoch)))⟩)
      have hStep2 : (targets.map fun tk => base * tgtBound (tgtOf c' tk) / 10_000).sum ≤ base := by
        have hMap : targets.map (fun tk => base * tgtBound (tgtOf c' tk) / 10_000) =
            (targets.map fun tk => tgtBound (tgtOf c' tk)).map fun w => base * w / 10_000 := by
          rw [List.map_map]
          rfl
        rw [hMap]
        apply sum_base_div_le base
        have hTEqL : targets.map (fun tk => tgtBound (tgtOf c' tk)) =
            targets.map (fun tk => tgtBound (tgtOf c tk)) :=
          List.map_congr_left fun tk htk => by
            rw [hTgtEq tk (hTAll tk htk).2.2.1]
        rw [hTEqL]
        exact Nat.le_trans hTSum hRLe
      exact Nat.le_trans hStep1 hStep2
    refine ⟨targets, (target.key, pool.key) :: pools,
      ⟨hNeSys, hFr cfg.key hPoolNeCfg.symm ▸ hCS, hCfgA ▸ hCO, hCfgA ▸ hCSz,
        hCfgEq ▸ hCM, hCfgEq ▸ hEpPos, hCfgEq ▸ hILe, hCfgEq ▸ hRLe,
        hTNd, ?_, ?_, ?_,
        List.nodup_cons.mpr ⟨hTgtNotFst, hPFNd⟩, List.nodup_cons.mpr ⟨hPkNotSnd, hPSNd⟩,
        ?_, ?_, ?_, fun _ _ tp htp => hCapCur' tp htp, hSumLe⟩,
      fun tp htp => List.mem_cons_of_mem _ htp⟩
    · intro tk htk
      have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
        unfold Chain.acctOrEmpty
        rw [hTgtEqMem tk htk]
      have hTEq : tgtOf c' tk = tgtOf c tk := by
        unfold tgtOf
        rw [hA]
      have hPre := hTAll tk htk
      exact ⟨hTgtEqMem tk htk ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
        hTEq ▸ hPre.2.2.2.1, hTEq ▸ hPre.2.2.2.2⟩
    · intro tk hO hSz hM hC
      have hNe : tk ≠ pool.key := fun hE => by
        rw [hE, hPSz] at hSz
        exact absurd hSz (by decide)
      have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
        unfold Chain.acctOrEmpty
        rw [hFr tk hNe]
      have hTEq : tgtOf c' tk = tgtOf c tk := by
        unfold tgtOf
        rw [hA]
      exact hTCl tk (hA ▸ hO) (hA ▸ hSz) (hTEq ▸ hM) (hTEq ▸ hC)
    · rw [hCfgEq]
      have hMap : targets.map (fun tk => tgtBound (tgtOf c' tk)) =
          targets.map (fun tk => tgtBound (tgtOf c tk)) :=
        List.map_congr_left fun tk htk => by rw [hTgtEq tk (hTAll tk htk).2.2.1]
      rw [hMap]
      exact hTSum
    · intro tp htp
      simp only [List.mem_cons] at htp
      rcases htp with rfl | hOld
      · refine ⟨hPSome, hPOwn, hPSz, hPMag, hPCfg, hEpKeyEq, hPTgt, hEpKeyEq ▸ hPPda, ?_⟩
        rw [hPMint0]
        exact Nat.zero_le _
      · have hA : c'.acctOrEmpty tp.2 = c.acctOrEmpty tp.2 := by
          unfold Chain.acctOrEmpty
          rw [hPoolEqMem tp hOld]
        have hPre := hPAll tp hOld
        have hPEq : poolOf c' tp.2 = poolOf c tp.2 := by
          unfold poolOf
          rw [hA]
        exact ⟨hPoolEqMem tp hOld ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
          hPEq ▸ hPre.2.2.2.1, hPEq ▸ hPre.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.1,
          hPEq ▸ hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPEq ▸ hPre.2.2.2.2.2.2.2.2⟩
    · intro pk hO hSz hM hC hE
      by_cases hEqP : pk = pool.key
      · subst hEqP
        rw [hPTgt]
        exact List.mem_cons_self ..
      · have hA : c'.acctOrEmpty pk = c.acctOrEmpty pk := by
          unfold Chain.acctOrEmpty
          rw [hFr pk hEqP]
        have hPEq : poolOf c' pk = poolOf c pk := by
          unfold poolOf
          rw [hA]
        rw [hPEq]
        exact List.mem_cons_of_mem _ (hPCl pk (hA ▸ hO) (hA ▸ hSz)
          (hPEq ▸ hM) (hPEq ▸ hC) (hPEq ▸ hE))
    · intro hF
      rw [hSlot, hCfgEq] at hF
      rcases hF with hLt | hDivLt
      · omega
      · rw [← hEpEq, hEpKeyEq] at hDivLt
        exact absurd hDivLt (Nat.lt_irrefl _)
  · refine ⟨targets, pools, epochCapState_of_unchanged hSt hSlot (hFr cfgKey hPoolNeCfg.symm)
      (fun tk htk => hFr tk (hPoolNotTgt tk htk))
      (fun tp htp => hFr tp.2 (hPoolNotInPools tp htp))
      (fun tk _ hSz _ _ => hFr tk fun hE => by
        rw [hE, hPSz] at hSz
        exact absurd hSz (by decide))
      (fun pk _ _ _ hC hE => hFr pk fun hE2 => by
        subst hE2
        rw [hPCfg] at hC
        exact hSame ⟨hC, hE⟩),
      fun _ h => h⟩

/-! ### Op 4 (`ApplyGovProposal`) Step -/

theorem step_op4 {c : Chain} {pid cfgKey : Pubkey} {epoch : UInt64}
    {targets : List Pubkey} {pools : List (Pubkey × Pubkey)}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSt : EpochCapState c pid cfgKey epoch targets pools)
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 4) (hOk : incOk c pid ms sg ix = true) :
    ∃ targets' pools',
      EpochCapState (runInc c pid ms sg ix) pid cfgKey epoch targets' pools' ∧
      (∀ tp ∈ pools, tp ∈ pools') := by
  obtain ⟨cfg, prop, applied, target, rest, _, _, hCfgSz, _, hAppSz, hEpPos, _, _,
    hCfgSome', hCfgOwn', hCfgSz', hFrz, hAppSz', hKinds, hK0, hK1, hK2, hFr⟩ :=
    op4_epoch_inv_spec S hLive hLen hTag hOk
  let c' := runInc c pid ms sg ix
  have hSlot : c'.slot = c.slot := runInc_slot c pid ms sg ix
  have hAppNeCfg : applied.key ≠ cfgKey := fun hE => by
    have hCSz := hSt.2.2.2.1
    rw [← hE, hAppSz] at hCSz
    exact absurd hCSz (by decide)
  have hAppNotTgt : ∀ tk ∈ targets, tk ≠ applied.key := fun tk htk hE => by
    have hSz := (hSt.2.2.2.2.2.2.2.2.2.1 tk htk).2.2.1
    rw [hE, hAppSz] at hSz
    exact absurd hSz (by decide)
  have hAppNotPool : ∀ tp ∈ pools, tp.2 ≠ applied.key := fun tp htp hE => by
    have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.1
    rw [hE, hAppSz] at hSz
    exact absurd hSz (by decide)
  have hCfgNotTgt : ∀ tk ∈ targets, tk ≠ cfg.key := fun tk htk hE => by
    have hSz := (hSt.2.2.2.2.2.2.2.2.2.1 tk htk).2.2.1
    rw [hE, hCfgSz] at hSz
    exact absurd hSz (by decide)
  have hCfgNotPool : ∀ tp ∈ pools, tp.2 ≠ cfg.key := fun tp htp hE => by
    have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.1
    rw [hE, hCfgSz] at hSz
    exact absurd hSz (by decide)
  rcases hKinds with hk0 | hk1 | hk2
  · obtain ⟨_, hTgtSz, hTgtMag0, hTgtSome', hTgtOwn', hTgtSz', hTgtMag', hTgtCfg',
      _, _, hResEq, hResLe'⟩ := hK0 hk0
    have hTgtNeCfg : target.key ≠ cfgKey := fun hE => by
      have hCSz := hSt.2.2.2.1
      rw [← hE, hTgtSz] at hCSz
      exact absurd hCSz (by decide)
    have hTgtNotPool : ∀ tp ∈ pools, tp.2 ≠ target.key := fun tp htp hE => by
      have hSz := (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tp htp).2.2.1
      rw [hE, hTgtSz] at hSz
      exact absurd hSz (by decide)
    have hTgtNotIn : target.key ∉ targets := fun hMem => by
      have hM := (hSt.2.2.2.2.2.2.2.2.2.1 target.key hMem).2.2.2.1
      rw [hTgtMag0] at hM
      exact absurd hM (by decide)
    by_cases hSame : cfg.key = cfgKey
    · subst hSame
      obtain ⟨hNeSys, _, _, _, hCM, _, hILe, _, hTNd, hTAll, hTCl, hTSum,
        hPFNd, hPSNd, hPAll, hPCl, hFut, hCur, hCapSum⟩ := hSt
      obtain ⟨hMag', _, _, _, _, _, hInit', hRamp', hTerm', hEp', hGen', _, _⟩ := hFrz
      have hBaseEq : incBaseMint (cfgOf c' cfg.key).initEpochMint.toNat
          (cfgOf c' cfg.key).rampStep.toNat (cfgOf c' cfg.key).terminalEpochMint.toNat epoch.toNat =
          incBaseMint (cfgOf c cfg.key).initEpochMint.toNat
            (cfgOf c cfg.key).rampStep.toNat (cfgOf c cfg.key).terminalEpochMint.toNat epoch.toNat := by
        rw [hInit', hRamp', hTerm']
      refine ⟨target.key :: targets, pools,
        ⟨hNeSys, hCfgSome', hCfgOwn', hCfgSz', hMag'.trans hCM, hEp'.symm ▸ hEpPos,
          ?_, hResLe', List.nodup_cons.mpr ⟨hTgtNotIn, hTNd⟩, ?_, ?_, ?_,
          hPFNd, hPSNd, ?_, ?_, ?_, ?_, hBaseEq.symm ▸ ?_⟩,
        fun _ h => h⟩
      · rw [hInit', hTerm']
        exact hILe
      · intro tk htk
        simp only [List.mem_cons] at htk
        rcases htk with rfl | hOld
        · exact ⟨hTgtSome', hTgtOwn', hTgtSz', hTgtMag', hTgtCfg'⟩
        · have hNeT : tk ≠ target.key := fun hE => hTgtNotIn (hE ▸ hOld)
          have hEq := hFr tk (hCfgNotTgt tk hOld) (hAppNotTgt tk hOld) hNeT
          have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hTEq : tgtOf c' tk = tgtOf c tk := by
            unfold tgtOf
            rw [hA]
          have hPre := hTAll tk hOld
          exact ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1,
            hTEq ▸ hPre.2.2.2.1, hTEq ▸ hPre.2.2.2.2⟩
      · intro tk hO hSz hM hC
        by_cases hEqT : tk = target.key
        · subst hEqT
          exact List.mem_cons_self ..
        · have hNeC : tk ≠ cfg.key := fun hE => by
            rw [hE, hCfgSz'] at hSz
            exact absurd hSz (by decide)
          have hNeA : tk ≠ applied.key := fun hE => by
            rw [hE, hAppSz'] at hSz
            exact absurd hSz (by decide)
          have hEq := hFr tk hNeC hNeA hEqT
          have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hTEq : tgtOf c' tk = tgtOf c tk := by
            unfold tgtOf
            rw [hA]
          exact List.mem_cons_of_mem _ (hTCl tk (hA ▸ hO) (hA ▸ hSz) (hTEq ▸ hM) (hTEq ▸ hC))
      · simp only [List.map_cons, List.sum_cons]
        have hMap : targets.map (fun tk => tgtBound (tgtOf c' tk)) =
            targets.map (fun tk => tgtBound (tgtOf c tk)) :=
          List.map_congr_left fun tk htk => by
            have hNeT : tk ≠ target.key := fun hE => hTgtNotIn (hE ▸ htk)
            have hEq := hFr tk (hCfgNotTgt tk htk) (hAppNotTgt tk htk) hNeT
            unfold tgtOf Chain.acctOrEmpty
            rw [hEq]
        rw [hMap, hResEq]
        omega
      · intro tp htp
        have hEq := hFr tp.2 (hCfgNotPool tp htp) (hAppNotPool tp htp) (hTgtNotPool tp htp)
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
        have hNeA : pk ≠ applied.key := fun h => by
          rw [h, hAppSz'] at hSz
          exact absurd hSz (by decide)
        have hNeT : pk ≠ target.key := fun h => by
          rw [h, hTgtSz'] at hSz
          exact absurd hSz (by decide)
        have hEq := hFr pk hNeC hNeA hNeT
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
          rw [hFr tp.2 (hCfgNotPool tp htp) (hAppNotPool tp htp) (hTgtNotPool tp htp)]
        rw [hPEq, hBaseEq]
        by_cases hPos : 0 < (poolOf c tp.2).epochMintCap.toNat
        · have hMem := hPre.1 hPos
          have hNeT : tp.1 ≠ target.key := fun hE => hTgtNotIn (hE ▸ hMem)
          have hTEq : tgtOf c' tp.1 = tgtOf c tp.1 := by
            unfold tgtOf Chain.acctOrEmpty
            rw [hFr tp.1 (hCfgNotTgt tp.1 hMem) (hAppNotTgt tp.1 hMem) hNeT]
          exact ⟨fun _ => List.mem_cons_of_mem _ hMem, hTEq ▸ hPre.2⟩
        · have hZ : (poolOf c tp.2).epochMintCap.toNat = 0 := by omega
          refine ⟨fun h => absurd h hPos, ?_⟩
          rw [hZ]
          exact Nat.zero_le _
      · have hMap : pools.map (fun tp => (poolOf c' tp.2).epochMintCap.toNat) =
            pools.map (fun tp => (poolOf c tp.2).epochMintCap.toNat) :=
          List.map_congr_left fun tp htp => by
            unfold poolOf Chain.acctOrEmpty
            rw [hFr tp.2 (hCfgNotPool tp htp) (hAppNotPool tp htp) (hTgtNotPool tp htp)]
        rw [hMap]
        exact hCapSum
    · refine ⟨targets, pools, epochCapState_of_unchanged hSt hSlot
        (hFr cfgKey (Ne.symm hSame) hAppNeCfg.symm hTgtNeCfg.symm)
        (fun tk htk => hFr tk (hCfgNotTgt tk htk) (hAppNotTgt tk htk) fun hE => hTgtNotIn (hE ▸ htk))
        (fun tp htp => hFr tp.2 (hCfgNotPool tp htp) (hAppNotPool tp htp) (hTgtNotPool tp htp))
        (fun tk _ hSz _ hC => hFr tk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun h => by
            rw [h, hAppSz'] at hSz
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
            rw [h, hAppSz'] at hSz
            exact absurd hSz (by decide))
          (fun h => by
            rw [h, hTgtSz'] at hSz
            exact absurd hSz (by decide))),
        fun _ h => h⟩
  · obtain ⟨hTgtOwn, hTgtSz, hTgtMag, hTgtCfg, hTgtSome', hTgtOwn', hTgtSz', hTgtMag', hTgtCfg',
      hActEq, hCurLt, _, hResCons, hResLe'⟩ := hK1 hk1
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
      obtain ⟨hNeSys, _, _, _, hCM, _, hILe, _, hTNd, hTAll, hTCl, hTSum,
        hPFNd, hPSNd, hPAll, hPCl, hFut, hCur, hCapSum⟩ := hSt
      obtain ⟨hMag', _, _, _, _, _, hInit', hRamp', hTerm', hEp', hGen', _, _⟩ := hFrz
      have hTgtIn : target.key ∈ targets := hTCl target.key hTgtOwn hTgtSz hTgtMag hTgtCfg
      have hBaseEq : incBaseMint (cfgOf c' cfg.key).initEpochMint.toNat
          (cfgOf c' cfg.key).rampStep.toNat (cfgOf c' cfg.key).terminalEpochMint.toNat epoch.toNat =
          incBaseMint (cfgOf c cfg.key).initEpochMint.toNat
            (cfgOf c cfg.key).rampStep.toNat (cfgOf c cfg.key).terminalEpochMint.toNat epoch.toNat := by
        rw [hInit', hRamp', hTerm']
      refine ⟨targets, pools,
        ⟨hNeSys, hCfgSome', hCfgOwn', hCfgSz', hMag'.trans hCM, hEp'.symm ▸ hEpPos,
          ?_, hResLe', hTNd, ?_, ?_, ?_, hPFNd, hPSNd, ?_, ?_, ?_, ?_, hBaseEq.symm ▸ ?_⟩,
        fun _ h => h⟩
      · rw [hInit', hTerm']
        exact hILe
      · intro tk htk
        by_cases hEqT : tk = target.key
        · subst hEqT
          exact ⟨hTgtSome', hTgtOwn', hTgtSz', hTgtMag', hTgtCfg'⟩
        · have hEq := hFr tk (hCfgNotTgt tk htk) (hAppNotTgt tk htk) hEqT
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
          have hNeA : tk ≠ applied.key := fun h => by
            rw [h, hAppSz'] at hSz
            exact absurd hSz (by decide)
          have hEq := hFr tk hNeC hNeA hEqT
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
            have hEq := hFr tk (hCfgNotTgt tk hInT) (hAppNotTgt tk hInT) hNeT
            unfold tgtOf Chain.acctOrEmpty
            rw [hEq]
        rw [hRestEq] at hErNew
        dsimp only [c'] at hErNew
        omega
      · intro tp htp
        have hEq := hFr tp.2 (hCfgNotPool tp htp) (hAppNotPool tp htp) (hTgtNotPool tp htp)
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
        have hNeA : pk ≠ applied.key := fun h => by
          rw [h, hAppSz'] at hSz
          exact absurd hSz (by decide)
        have hNeT : pk ≠ target.key := fun h => by
          rw [h, hTgtSz'] at hSz
          exact absurd hSz (by decide)
        have hEq := hFr pk hNeC hNeA hNeT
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
          rw [hFr tp.2 (hCfgNotPool tp htp) (hAppNotPool tp htp) (hTgtNotPool tp htp)]
        rw [hPEq, hBaseEq]
        by_cases hEqT : tp.1 = target.key
        · rw [hEqT]
          have hEpU : UInt64.ofNat ((c.slot.toNat - (cfgOf c cfg.key).genesisSlot.toNat) /
              (cfgOf c cfg.key).epochLenSlots.toNat) = epoch := by
            rw [hEq]
            exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt epoch.toNat_lt])
          have hEffEq : effValue (tgtOf c' target.key).activeWeight (tgtOf c' target.key).pendingWeight
              (tgtOf c' target.key).pendingActivateEpoch epoch =
              effValue (tgtOf c target.key).activeWeight (tgtOf c target.key).pendingWeight
                (tgtOf c target.key).pendingActivateEpoch epoch := by
            have hLt : epoch.toNat < (tgtOf c' target.key).pendingActivateEpoch.toNat := by
              dsimp only [c']
              omega
            rw [effValue_before_activate _ _ _ _ hLt, hActEq, hEpU]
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
              rw [hFr tp.1 (hCfgNotTgt tp.1 hMem) (hAppNotTgt tp.1 hMem) hEqT]
            exact ⟨fun _ => hMem, hTEq ▸ hPre.2⟩
          · have hZ : (poolOf c tp.2).epochMintCap.toNat = 0 := by omega
            refine ⟨fun h => absurd h hPos, ?_⟩
            rw [hZ]
            exact Nat.zero_le _
      · have hMap : pools.map (fun tp => (poolOf c' tp.2).epochMintCap.toNat) =
            pools.map (fun tp => (poolOf c tp.2).epochMintCap.toNat) :=
          List.map_congr_left fun tp htp => by
            unfold poolOf Chain.acctOrEmpty
            rw [hFr tp.2 (hCfgNotPool tp htp) (hAppNotPool tp htp) (hTgtNotPool tp htp)]
        rw [hMap]
        exact hCapSum
    · have hTgtNotIn : target.key ∉ targets := fun hMem =>
        hSame (hTgtCfg.symm.trans (hSt.2.2.2.2.2.2.2.2.2.1 target.key hMem).2.2.2.2)
      refine ⟨targets, pools, epochCapState_of_unchanged hSt hSlot
        (hFr cfgKey (Ne.symm hSame) hAppNeCfg.symm hTgtNeCfg.symm)
        (fun tk htk => hFr tk (hCfgNotTgt tk htk) (hAppNotTgt tk htk) fun hE => hTgtNotIn (hE ▸ htk))
        (fun tp htp => hFr tp.2 (hCfgNotPool tp htp) (hAppNotPool tp htp) (hTgtNotPool tp htp))
        (fun tk _ hSz _ hC => hFr tk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun h => by
            rw [h, hAppSz'] at hSz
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
            rw [h, hAppSz'] at hSz
            exact absurd hSz (by decide))
          (fun h => by
            rw [h, hTgtSz'] at hSz
            exact absurd hSz (by decide))),
        fun _ h => h⟩
  · obtain ⟨hResEq, hTgtFr⟩ := hK2 hk2
    have hFr2 : ∀ k, k ≠ cfg.key → k ≠ applied.key → c'.accts k = c.accts k := fun k hk1 hk2' => by
      by_cases hk3 : k = target.key
      · exact hk3 ▸ hTgtFr
      · exact hFr k hk1 hk2' hk3
    by_cases hSame : cfg.key = cfgKey
    · subst hSame
      refine ⟨targets, pools, epochCapState_of_preserved hSt hSlot
        ⟨hCfgSome', hCfgOwn', hCfgSz', hFrz, hResEq⟩
        (fun tk htk => by
          have hEq := hFr2 tk (hCfgNotTgt tk htk) (hAppNotTgt tk htk)
          have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hPre := hSt.2.2.2.2.2.2.2.2.2.1 tk htk
          refine ⟨hEq ▸ hPre.1, hA ▸ hPre.2.1, hA ▸ hPre.2.2.1, ?_⟩
          unfold tgtOf
          rw [hA])
        (fun tk hO hSz hM hC => by
          have hEq := hFr2 tk
            (fun h => by
              rw [h, hCfgSz'] at hSz
              exact absurd hSz (by decide))
            (fun h => by
              rw [h, hAppSz'] at hSz
              exact absurd hSz (by decide))
          have hA : c'.acctOrEmpty tk = c.acctOrEmpty tk := by
            unfold Chain.acctOrEmpty
            rw [hEq]
          have hTEq : tgtOf c' tk = tgtOf c tk := by
            unfold tgtOf
            rw [hA]
          exact hSt.2.2.2.2.2.2.2.2.2.2.1 tk (hA ▸ hO) (hA ▸ hSz) (hTEq ▸ hM) (hTEq ▸ hC))
        (fun tp htp => by
          have hEq := hFr2 tp.2 (hCfgNotPool tp htp) (hAppNotPool tp htp)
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
          have hEq := hFr2 pk
            (fun h => by
              rw [h, hCfgSz'] at hSz
              exact absurd hSz (by decide))
            (fun h => by
              rw [h, hAppSz'] at hSz
              exact absurd hSz (by decide))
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
        (hFr2 cfgKey (Ne.symm hSame) hAppNeCfg.symm)
        (fun tk htk => hFr2 tk (hCfgNotTgt tk htk) (hAppNotTgt tk htk))
        (fun tp htp => hFr2 tp.2 (hCfgNotPool tp htp) (hAppNotPool tp htp))
        (fun tk _ hSz _ _ => hFr2 tk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun h => by
            rw [h, hAppSz'] at hSz
            exact absurd hSz (by decide)))
        (fun pk _ hSz _ _ _ => hFr2 pk
          (fun h => by
            rw [h, hCfgSz'] at hSz
            exact absurd hSz (by decide))
          (fun h => by
            rw [h, hAppSz'] at hSz
            exact absurd hSz (by decide))),
        fun _ h => h⟩

end Percolator.Incentives.Proofs
